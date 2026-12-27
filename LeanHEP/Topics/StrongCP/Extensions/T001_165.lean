/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_164
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Window Observables with the Exterior Integrated Out in the 2D Compact U(1) Lattice Model

Extends the two-dimensional compact `U(1)` lattice gauge model of `T001_164` (`P = P1 + P2`
plaquettes split into a fixed finite window `W1` of `P1 ≥ 1` plaquettes and a growing exterior
`W2` of `P2 ≥ 1` plaquettes, with Wilson loops, local phase insertions, and finitely many source
parameters on `W1`) to answer the four checks of `T001-165` (with no claim about four-dimensional
Yang-Mills), linking to `Ai:2024cnp#EQ-01` (`cpconservation.tex` L154–160), `Ai:2024cnp#EQ-02`
(`cpconservation.tex` L173–182), `Ai:2024cnp#EQ-13` (`cpconservation.tex` L634–638),
`Ai:2020ptm#EQ-14` (`CPlimits.tex` L1944–1955), `Ai:2020ptm#EQ-15` (`CPlimits.tex` L1976–1979),
and `Ai:2020ptm#EQ-17` (`CPlimits.tex` L2050–2079):

1. **Fixed-charge window expectation and large-exterior limit (`P2 → ∞`, fixed `P1 ≥ 1, q : ℤ, β > 0`):**
   - Evaluates the `P1`-dimensional window integral with the `P2`-plaquette Gaussian exterior
     integrated out at fixed total charge `q`, `windowSectorInt P1 P2 β q (expObs c)`, in exact
     closed form for any exponential observable `expObs c x = exp(∑ p, c p * x p)` (`c : Fin P1 → ℂ`)
     via Fubini and Gaussian Fourier inversion (`windowSectorInt_expObs`), recovering
     `windowSectorInt P1 P2 β q (fun _ => 1) = gVillainPer (P1 + P2) β q > 0`
     (`windowSectorInt_one`, `windowSectorInt_one_ne_zero`).
   - Proves the exact finite-volume fixed-charge expectation `E_fixedQ_expObs` and its `P2 → ∞`
     limit `exp(cSqSum c / (2 β)) = windowOpenExp P1 β 0 (expObs c)` (`tendsto_E_fixedQ_expObs`),
     independent of `q`, with explicit specializations to Wilson loops (`tendsto_E_fixedQ_wilsonLoop`,
     `tendsto_E_fixedQ_cosLoop`), local phase insertions (`tendsto_E_fixedQ_localPhase`), and
     finite-dimensional multi-source observables (`tendsto_E_fixedQ_multiSource`).
   - Proves that an exterior phase tilt `exp(i α Q2)` shifts the `P2 → ∞` limit to the tilted
     open-window expectation `windowOpenExp P1 β (-α) (expObs c)` with never-vanishing denominator
     (`tendsto_E_fixedQ_tilted_expObs`).
   - Classifies vanishing denominators: positive Model-A Gaussian denominators never vanish for
     `P1, P2 ≥ 1, β > 0` (`windowSectorInt_one_ne_zero`); oscillatory window weights `cos(α Q1)`
     vanish iff `cos((P1 / (P1 + P2)) * α * q) = 0` (`windowSectorInt_cosPhase_eq_zero_iff`,
     witnessed at `P1 = P2 = 1, q = 1, α = π`); and in Model B (`PlaquetteWeight` / Wilson),
     `sectorIntegral W (P1 + P2) q = 0` iff `2 * |q| ≥ P1 + P2` for `P1 + P2 ≥ 1`
     (`modelB_fixedQ_denom_vanishes_iff`).

2. **Sum-first (Order 1) vs. volume-first with symmetric sector cutoff (Order 2), for `P1 ≥ 1, β > 0`:**
   - **Order 1 (`N → ∞` first at fixed `P1, P2 ≥ 1`, then `P2 → ∞`):** proves the exact dual-mode
     Poisson-summation representation `ZWindowFull_expObs_eq_dual`, proves convergence of the
     truncated ratio `EWindowTrunc P1 P2 N β γ (expObs c) → EWindowFull P1 P2 β γ (expObs c)` as
     `N → ∞` (`tendsto_EWindowTrunc_atTop_N_expObs`, with `ZVillainPer (P1 + P2) β γ > 0`), and
     proves `2π`-periodicity in `γ` (`EWindowFull_periodic_gamma`). As `P2 → ∞`:
     - For `γ ∈ (-π, π)`: `EWindowFull P1 P2 β γ (expObs c) → exp(cSqSum c / (2 β) + I (γ / (2 π β)) cSum c)`
       (`tendsto_EWindowFull_atTop_P2_expObs`), retaining full `γ`-dependence for Wilson loops
       (`tendsto_EWindowFull_wilsonLoop`, `tendsto_EWindowFull_cosLoop`) and local phase insertions
       (`tendsto_EWindowFull_localPhase`).
     - At degenerate `γ = π`: `EWindowFull P1 P2 β π (expObs c) → exp(cSqSum c / (2 β)) * cos(cSum c / (2 β))`
       (`tendsto_EWindowFull_atTop_P2_expObs_pi`), the symmetric average of the `γ = ±π` modes
       (giving `(1 + exp(-A / β)) / 2` for a unit Wilson loop of area `A ≤ P1`,
       `tendsto_EWindowFull_wilsonLoop_pi`).
   - **Order 2 (`P2 → ∞` first at fixed `P1 ≥ 1, N : ℕ`, then `N → ∞`):**
     - Away from Dirichlet zeros (`dirichletKernel N γ ≠ 0`): `EWindowTrunc P1 P2 N β γ (expObs c) → exp(cSqSum c / (2 β))`
       (`tendsto_EWindowTrunc_atTop_P2_of_dirichlet_ne_zero`), wiping out all `γ`-dependence
       (explicit non-commutativity witness at `γ = π / 2` for both Wilson loops and local phases:
       `window_order_of_limits_noncommute_pi_div_two`).
     - At every Dirichlet zero in `(0, 2 π)`, `γ = 2 π k / (2 N + 1)` (`N ≥ 1, 1 ≤ k ≤ 2 N`):
       `EWindowTrunc P1 P2 N β γ (expObs c) → exp(cSqSum c / (2 β)) * (1 + I * cSum c / (π * β) * tan(γ / 2))`
       (`tendsto_EWindowTrunc_at_root_expObs`). Specializes to Wilson loops
       (`tendsto_EWindowTrunc_at_root_wilsonLoop`), even cosine loops (no anomaly:
       `tendsto_EWindowTrunc_at_root_cosLoop`), and local phase insertions
       (`tendsto_EWindowTrunc_at_root_localPhase`).
     - At `γ = 2 π / 3`: whenever `cSum c ≠ 0` (which holds for `wilsonLoopCoupling P1 A m` when
       `1 ≤ A ≤ P1` and `m ≠ 0`, and for `localPhaseCoupling P1 lam` when `lam ≠ 0`), the inner
       `P2 → ∞` limit oscillates between `exp(cSqSum c / (2 β))` (`N = 3 m`) and
       `exp(cSqSum c / (2 β)) * (1 + I cSum c √3 / (π β))` (`N = 3 m + 1`), so the outer `N → ∞`
       limit fails to converge (`window_outer_limit_oscillates_at_two_pi_div_three`).

3. **Source derivatives (`HasDerivAt` / `deriv`) and commutativity with each limit (`P1 ≥ 1, β > 0`):**
   - **Fixed-`q` limit:** directional derivatives of finite-dimensional linear window sources
     `J ↦ E_fixedQ P1 P2 β q (expObs (fun p => c0 p + J * a p))` commute with `P2 → ∞` for every
     real `J` (`tendsto_deriv_E_fixedQ_multiSource`), and the second derivative of
     `chargeSourceObs P1 J` at `J = 0` converges to `P1 / (4 π² β)`
     (`tendsto_secondDeriv_E_fixedQ_chargeSource`).
   - **Order 1 — Window source (`chargeSourceObs P1 J`):** exact first and second `J`-derivatives
     at `J = 0` (`hasDerivAt_EWindowFull_chargeSource`, `hasSecondDerivAt_EWindowFull_chargeSource`)
     commute with `P2 → ∞` BOTH for `γ ∈ (-π, π)` (`tendsto_deriv_EWindowFull_chargeSource`,
     `tendsto_secondDeriv_EWindowFull_chargeSource`) AND at degenerate `γ = π`
     (`tendsto_deriv_and_secondDeriv_EWindowFull_chargeSource_pi`, where the first derivative is
     `0` for all `P2 ≥ 1` and the second derivative converges to
     `P1 / (4 π² β) - P1² / (16 π² β²)`). At nonzero real `J_r = 2 π² β / P1 * (2 r + 1)`
     (`r : ℤ`) and `γ = π`, both finite-volume `ZWindowFull` (for all `P2 ≥ 1`) and the limiting
     expectation `exp(P1 J_r² / (8 π² β)) * cos(P1 J_r / (4 π β))` vanish identically
     (`ZWindowFull_pi_chargeSource_eq_zero_at_odd_pole`).
   - **Order 1 — Total-charge source (`∂ / ∂ γ`):** on `γ ∈ (-π, π)`, `deriv` of the finite-volume
     free energy `-(1/P) log(ZVillainPer P β γ)` commutes with `P → ∞`
     (`tendsto_deriv_freeEnergy_order1`); at `γ = π`, commutativity **fails**: the finite-volume
     derivative vanishes identically (`hasDerivAt_freeEnergy_pi_eq_zero`), whereas the limiting
     free energy has distinct left/right derivatives `±1 / (4 π β)` at `π` and is not differentiable
     there (`freeEnergy_limit_not_differentiableAt_pi`), and the `A = 1, k = 1` Wilson-loop limit
     has a jump discontinuity at `γ = π` (`wilsonLoop_order1_jump_at_pi`).
   - **Order 2 — Window source (`chargeSourceObs P1 J`) and total-charge source (`∂ / ∂ γ`):**
     - Away from Dirichlet zeros (`dirichletKernel N γ ≠ 0`), first and second `J`-derivatives at
       `J = 0` commute with `P2 → ∞` (`tendsto_deriv_and_secondDeriv_EWindowTrunc_away`).
     - At every Dirichlet zero in `(0, 2 π)`, `γ = 2 π k / (2 N + 1)` (`N ≥ 1, 1 ≤ k ≤ 2 N`):
       `tendsto_deriv_and_secondDeriv_EWindowTrunc_at_root` proves that the first `J`-derivative at
       `J = 0` converges to `I P1 / (2 π² β) * tan(γ / 2)`, the raw second derivative converges to
       `P1 / (4 π² β)`, and the connected second derivative `E''(0) - (E'(0))²` converges to
       `P1 / (4 π² β) + P1² / (4 π⁴ β²) * tan(γ / 2)²`. For the phase source `exp(i λ Q1)`
       at a Dirichlet zero, the limiting expectation vanishes at the real value
       `λ_* = 2 π² β / (P1 * tan(γ / 2))` (`order2_phaseSource_limit_zero_at_root`).
     - At `γ = 2 π / 3`, the raw second derivative of `EWindowTrunc` at `J = 0` converges to
       `P1 / (4 π² β)` for every `N : ℕ`, yet `L_N(J)` oscillates without converging for every
       real `J ≠ 0` (`order2_outer_second_deriv_exists_while_limit_diverges`).
     - For the total-charge source (`∂ / ∂ γ`) at a Dirichlet zero `γ_{N,k}` in `(0, 2 π)`
       (`N ≥ 1, 1 ≤ k ≤ 2 N`),
       `(deriv (fun γ => ZTrunc P N β γ) γ_{N,k} / ZTrunc P N β γ_{N,k}) / P → -(1 / (2 π² β)) * tan(γ_{N,k} / 2)`
       (`tendsto_totalCharge_logDeriv_order2_at_root_div_P`).

4. **Comparison with the exact unrestricted lattice integral and role of 2D abelian factorization:**
   - **Model A open-boundary unrestricted integral (`openFullExpA`):** exterior plaquettes cancel
     identically for all `P2 : ℕ` (`openFullExpA_independent_of_P2`), matching Order 1 on
     `γ ∈ (-π, π)` while disagreeing with Order 1 at `γ = π` and `γ = 2 π` (open BC is not
     `2π`-periodic) (`openFull_vs_order1_vs_order2`; Order 1 vs. Order 2 non-commutativity is
     witnessed at `γ = π / 2` in `window_order_of_limits_noncommute_pi_div_two`).
   - **Model B (Wilson weight `exp(β cos φ)`) open-boundary unrestricted integral:** evaluates
     exact Wilson-loop (`A ≤ P1`) and local-phase expectations independent of `P2` whenever
     `modeCoeff (wilsonWeight β) (γ / (2 π)) ≠ 0` (`wilsonOpenExpLoop_eq`,
     `wilsonOpenExpLocalPhase_eq`), proves `modeCoeff (wilsonWeight β) ν > 0` on `[-1/2, 1/2]` for
     every `β : ℝ` (`wilson_modeCoeff_pos_on_half`), and proves via double integration by parts and
     IVT that for every `β ≥ 0` there exists a real `ν > 1/2` where
     `modeCoeff (wilsonWeight β) ν = 0` (`wilson_modeCoeff_has_real_zero`), exposing real
     denominator zeros in open-boundary Model B absent in Gaussian Model A.
   - **Dependence on 2D abelian factorization:** introduces a linear interface-coupling deformation
     `coupledSectorInt P1 P2 β κ q F` replacing `gExt P2 β (q - Q1)` by
     `gExt P2 β (q - (1 + κ) Q1)` (`κ : ℝ`). Proves (`coupled_interface_factorization_comparison`,
     for `1 ≤ P1, β > 0, κ : ℝ, c : Fin P1 → ℂ` and `expObs c`, writing `T(c) = cSqSum c` and
     `S(c) = cSum c`) that fixed-`q` collapse and away-from-Dirichlet-zero Order-2 collapse survive
     for all `κ : ℝ`, whereas at every Dirichlet zero `γ = 2 π k / (2 N + 1)` in `(0, 2 π)`
     (`N ≥ 1, 1 ≤ k ≤ 2 N`), where both the numerator and denominator sector sums (after dividing
     out the common `q = 0` Gaussian factor) vanish at leading `O(1)` order and are `O(1/P2)` (with
     the denominator surviving at nonzero `1/Pη` order, `Pη = P2 + (1 + κ)² P1`, while the
     numerator's `1/Pη` coefficient vanishes iff `1 + (1 + κ) * I * S(c) / (π β) * tan(γ / 2) = 0`),
     their normalized ratio `ECoupledTrunc` converges to a finite `O(1)` limit whose Dirichlet-zero
     shift `exp(T(c)/(2β)) * ((1 + κ) * I * S(c) / (π β) * tan(γ / 2))` scales linearly with
     `(1 + κ)` (nonzero whenever `(1 + κ) * S(c) ≠ 0`, and vanishing at the decoupled value
     `κ = -1`), showing that the bare-`Q1` (`κ = 0`) Dirichlet-zero shift depends on 2D abelian
     plaquette independence.

Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_165

noncomputable section

open Complex Real MeasureTheory Filter Topology Set Finset
open LeanHEP.Topics.StrongCP.Extensions.T001_164

/-! ## Section 0: Core Definitions & Exact Gaussian Integral Formulas -/

/-- Normalized topological charge of the `P1`-plaquette window: `Q_1(x) = (∑ p, x p) / (2 π)`. -/
def windowCharge {P1 : ℕ} (x : Fin P1 → ℝ) : ℝ :=
  (∑ p : Fin P1, x p) / (2 * Real.pi)

/-- Continuous Gaussian exterior hyperplane kernel matching `gVillainPer M β q` at integers:
`gExt M β u = (2 π β)^(-(M - 1)/2) / √M · exp(-(2 π² β / M) u²)`. -/
def gExt (M : ℕ) (β u : ℝ) : ℝ :=
  (2 * Real.pi * β) ^ (-(((M : ℝ) - 1) / 2)) / Real.sqrt (M : ℝ) *
    Real.exp (-(2 * Real.pi ^ 2 * β / (M : ℝ)) * u ^ 2)

theorem gExt_int (M : ℕ) (β : ℝ) (q : ℤ) : gExt M β (q : ℝ) = gVillainPer M β q := rfl

theorem gExt_pos {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) (u : ℝ) : 0 < gExt M β u := by
  unfold gExt
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  exact mul_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hMpos))
    (Real.exp_pos _)

/-- Exponential window observable `expObs c x = exp(∑ p, c p * x p)` for `c : Fin P1 → ℂ`. -/
def expObs {P1 : ℕ} (c : Fin P1 → ℂ) (x : Fin P1 → ℝ) : ℂ :=
  Complex.exp (∑ p : Fin P1, c p * (x p : ℂ))

/-- Sum of linear couplings `S(c) = ∑ p, c p`. -/
def cSum {P1 : ℕ} (c : Fin P1 → ℂ) : ℂ :=
  ∑ p : Fin P1, c p

/-- Sum of squared couplings `T(c) = ∑ p, (c p)²`. -/
def cSqSum {P1 : ℕ} (c : Fin P1 → ℂ) : ℂ :=
  ∑ p : Fin P1, (c p) ^ 2

/-- Coupling vector for a Wilson loop of integer charge `k` enclosing `A` plaquettes in `Fin P1`. -/
def wilsonLoopCoupling (P1 A : ℕ) (k : ℤ) : Fin P1 → ℂ :=
  fun p => if p.val < A then Complex.I * (k : ℂ) else 0

/-- Wilson loop observable `exp(i k ∑_{p < A} x_p)` on the window `Fin P1`. -/
def wilsonLoopObs (P1 A : ℕ) (k : ℤ) : (Fin P1 → ℝ) → ℂ :=
  expObs (wilsonLoopCoupling P1 A k)

/-- Real cosine Wilson loop observable `(exp(i k ∑_{p < A} x_p) + exp(-i k ∑_{p < A} x_p)) / 2`. -/
def cosLoopObs (P1 A : ℕ) (k : ℤ) (x : Fin P1 → ℝ) : ℂ :=
  (wilsonLoopObs P1 A k x + wilsonLoopObs P1 A (-k) x) / 2

/-- Coupling vector for a uniform local phase insertion `exp(i λ Q_1(x))`. -/
def localPhaseCoupling (P1 : ℕ) (lam : ℝ) : Fin P1 → ℂ :=
  fun _ => Complex.I * ((lam : ℂ) / (2 * (Real.pi : ℂ)))

/-- Uniform local phase insertion `exp(i λ Q_1(x))` on the window `Fin P1`. -/
def localPhaseObs (P1 : ℕ) (lam : ℝ) : (Fin P1 → ℝ) → ℂ :=
  expObs (localPhaseCoupling P1 lam)

/-- Coupling vector for a linear source coupled to the window charge `exp(J Q_1(x))`. -/
def chargeSourceCoupling (P1 : ℕ) (J : ℂ) : Fin P1 → ℂ :=
  fun _ => J / (2 * (Real.pi : ℂ))

/-- Linear window-charge source observable `exp(J Q_1(x))`. -/
def chargeSourceObs (P1 : ℕ) (J : ℂ) : (Fin P1 → ℝ) → ℂ :=
  expObs (chargeSourceCoupling P1 J)

/-- Finite-dimensional multi-source coupling `c0 + ∑_{j : Fin d} J_j a_j` on `Fin P1`. -/
def multiSourceCoupling {P1 d : ℕ} (c0 : Fin P1 → ℂ) (a : Fin d → Fin P1 → ℂ)
    (J : Fin d → ℂ) : Fin P1 → ℂ :=
  fun p => c0 p + ∑ j : Fin d, J j * a j p

/-- Finite-dimensional multi-source observable `exp(∑_p (c0 p + ∑_j J_j a_j p) x_p)`. -/
def multiSourceObs {P1 d : ℕ} (c0 : Fin P1 → ℂ) (a : Fin d → Fin P1 → ℂ)
    (J : Fin d → ℂ) : (Fin P1 → ℝ) → ℂ :=
  expObs (multiSourceCoupling c0 a J)

lemma cSum_wilsonLoop {P1 A : ℕ} (hA : A ≤ P1) (k : ℤ) :
    cSum (wilsonLoopCoupling P1 A k) = Complex.I * (A : ℂ) * (k : ℂ) := by
  unfold cSum wilsonLoopCoupling
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hcard : (Finset.univ.filter (fun p : Fin P1 => p.val < A)).card = A := by
    have hbij : (Finset.univ.filter (fun p : Fin P1 => p.val < A)).card = (Finset.range A).card := by
      refine Finset.card_bij (fun p _ => p.val) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_range.mpr hp
      · intro p1 _ p2 _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < A := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hm' hA⟩, by simp [hm'], rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard, nsmul_eq_mul]; ring

lemma cSqSum_wilsonLoop {P1 A : ℕ} (hA : A ≤ P1) (k : ℤ) :
    cSqSum (wilsonLoopCoupling P1 A k) = -((A : ℂ) * (k : ℂ) ^ 2) := by
  unfold cSqSum wilsonLoopCoupling
  have hrew : ∀ p : Fin P1, (if p.val < A then Complex.I * (k : ℂ) else 0) ^ 2 =
      if p.val < A then -((k : ℂ) ^ 2) else 0 := by
    intro p; split_ifs
    · rw [mul_pow, Complex.I_sq]; ring
    · simp
  simp_rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hcard : (Finset.univ.filter (fun p : Fin P1 => p.val < A)).card = A := by
    have hbij : (Finset.univ.filter (fun p : Fin P1 => p.val < A)).card = (Finset.range A).card := by
      refine Finset.card_bij (fun p _ => p.val) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_range.mpr hp
      · intro p1 _ p2 _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < A := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hm' hA⟩, by simp [hm'], rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard, nsmul_eq_mul]; ring

lemma cSum_localPhase (P1 : ℕ) (lam : ℝ) :
    cSum (localPhaseCoupling P1 lam) = Complex.I * (P1 : ℂ) * ((lam : ℂ) / (2 * (Real.pi : ℂ))) := by
  unfold cSum localPhaseCoupling
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma cSqSum_localPhase (P1 : ℕ) (lam : ℝ) :
    cSqSum (localPhaseCoupling P1 lam) = -((P1 : ℂ) * ((lam : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) := by
  unfold cSqSum localPhaseCoupling
  simp only [mul_pow, Complex.I_sq, neg_one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

lemma cSum_chargeSource (P1 : ℕ) (J : ℂ) :
    cSum (chargeSourceCoupling P1 J) = (P1 : ℂ) * J / (2 * (Real.pi : ℂ)) := by
  unfold cSum chargeSourceCoupling
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma cSqSum_chargeSource (P1 : ℕ) (J : ℂ) :
    cSqSum (chargeSourceCoupling P1 J) = (P1 : ℂ) * J ^ 2 / (4 * (Real.pi : ℂ) ^ 2) := by
  unfold cSqSum chargeSourceCoupling
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]; ring

/-- Open-window Gaussian integral with phase `exp(i γ Q_1(x))` on `Fin P1 → ℝ`. -/
def windowOpenInt (P1 : ℕ) (β γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  ∫ x : Fin P1 → ℝ,
    F x * (∏ p : Fin P1, (((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ))) * (x p : ℂ))))

/-- Normalized open-window Gaussian expectation with angle `γ`. -/
def windowOpenExp (P1 : ℕ) (β γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  windowOpenInt P1 β γ F / windowOpenInt P1 β γ (fun _ => 1)

/-- Window integral with the `P2`-plaquette exterior integrated out at fixed total charge `q : ℤ`. -/
def windowSectorInt (P1 P2 : ℕ) (β : ℝ) (q : ℤ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  ∫ x : Fin P1 → ℝ,
    F x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
      (gExt P2 β ((q : ℝ) - windowCharge x) : ℂ)

/-- Exact Fourier-integral representation of the exterior Gaussian kernel `gExt M β u` (`M ≥ 1, β > 0`). -/
lemma gExt_eq_fourier_integral {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    (gExt M β u : ℂ) =
      ∫ s : ℝ, (((2 * Real.pi * β : ℝ) ^ (-((M : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (-(((M : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
        Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) * (s : ℂ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h2piβ : 0 < 2 * Real.pi * β := by positivity
  have hb : 0 < (((M : ℝ) / (2 * β) : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]; positivity
  have hrew : ∀ s : ℝ,
      (((2 * Real.pi * β : ℝ) ^ (-((M : ℝ) / 2)) : ℝ) : ℂ) *
          Complex.exp (-(((M : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
          Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) * (s : ℂ)) =
        (((2 * Real.pi * β : ℝ) ^ (-((M : ℝ) / 2)) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) * (s : ℂ)) *
            Complex.exp (-(((M : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2)) := by
    intro s; ring
  simp_rw [hrew, MeasureTheory.integral_const_mul]
  rw [fourierIntegral_gaussian hb ((2 * Real.pi * u : ℝ) : ℂ)]
  unfold gExt
  have hcpow : ((Real.pi : ℂ) / (((M : ℝ) / (2 * β) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      (((2 * Real.pi * β : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (M : ℝ) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (((M : ℝ) / (2 * β) : ℝ) : ℂ) =
        (((2 * Real.pi * β / (M : ℝ) : ℝ) : ℂ)) := by
      push_cast; field_simp [hβ.ne', hMpos.ne']
    rw [hdiv, show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [Real.div_rpow h2piβ.le hMpos.le, Real.sqrt_eq_rpow]
  rw [hcpow]
  have hexp : Complex.exp (-((2 * Real.pi * u : ℝ) : ℂ) ^ 2 /
        (4 * (((M : ℝ) / (2 * β) : ℝ) : ℂ))) =
      ((Real.exp (-(2 * Real.pi ^ 2 * β / (M : ℝ)) * u ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
    field_simp [hβC, hMC]; ring
  rw [hexp]
  have hpow_mul : (2 * Real.pi * β) ^ (-((M : ℝ) / 2)) * (2 * Real.pi * β) ^ ((1 : ℝ) / 2) =
      (2 * Real.pi * β) ^ (-(((M : ℝ) - 1) / 2)) := by
    rw [← Real.rpow_add h2piβ]; congr 1; ring
  have h1 : (((2 * Real.pi * β) ^ (-((M : ℝ) / 2)) : ℝ) : ℂ) *
      (((2 * Real.pi * β) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi * β) ^ (-(((M : ℝ) - 1) / 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hpow_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div, ← h1]; ring

/-- Exact closed form of the `P1`-dimensional Gaussian integral `∫ exp(∑ c_p x_p) ∏ exp(-(β/2) x_p²)/(2π)`. -/
lemma windowGaussianInt_expObs (P1 : ℕ) {β : ℝ} (hβ : 0 < β) (c : Fin P1 → ℂ) :
    (∫ x : Fin P1 → ℝ,
      expObs c x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ))) =
      (((2 * Real.pi * β : ℝ) ^ (-((P1 : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ))) := by
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hβpos : 0 < (((β / 2 : ℝ) : ℂ)).re := by simp only [Complex.ofReal_re]; positivity
  have hrew : ∀ x : Fin P1 → ℝ,
      expObs c x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) ^ P1 *
          Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P1, (x p : ℂ) ^ 2 +
            ∑ p : Fin P1, c p * (x p : ℂ)) := by
    intro x
    unfold expObs
    have hprod : (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) ^ P1 *
          Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P1, (x p : ℂ) ^ 2) := by
      have hterm : ∀ p : Fin P1,
          ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ) =
            ((1 / (2 * Real.pi) : ℝ) : ℂ) *
              Complex.exp (-(((β / 2 : ℝ) : ℂ)) * (x p : ℂ) ^ 2) := by
        intro p; push_cast [Complex.ofReal_exp]; ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Complex.exp_sum, ← Finset.mul_sum]
    rw [hprod]
    have hadd : Complex.exp (∑ p : Fin P1, c p * (x p : ℂ)) *
          Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P1, (x p : ℂ) ^ 2) =
        Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P1, (x p : ℂ) ^ 2 +
          ∑ p : Fin P1, c p * (x p : ℂ)) := by
      rw [← Complex.exp_add, add_comm]
    calc Complex.exp (∑ p : Fin P1, c p * (x p : ℂ)) *
          (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ P1 *
            Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P1, (x p : ℂ) ^ 2))
        = ((1 / (2 * Real.pi) : ℝ) : ℂ) ^ P1 *
            (Complex.exp (∑ p : Fin P1, c p * (x p : ℂ)) *
              Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P1, (x p : ℂ) ^ 2)) := by ring
      _ = _ := by rw [hadd]
  simp_rw [hrew, MeasureTheory.integral_const_mul]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hβpos c]
  have hcard : (Fintype.card (Fin P1) : ℂ) = (P1 : ℂ) := by simp
  rw [hcard]
  have hpre : ((1 / (2 * Real.pi) : ℝ) : ℂ) ^ P1 *
      ((Real.pi : ℂ) / ((β / 2 : ℝ) : ℂ)) ^ ((P1 : ℂ) / 2) =
      (((2 * Real.pi * β : ℝ) ^ (-((P1 : ℝ) / 2)) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ((β / 2 : ℝ) : ℂ) = (((2 * Real.pi / β : ℝ) : ℂ)) := by
      push_cast; field_simp [hβ.ne']
    rw [hdiv, show (P1 : ℂ) / 2 = (((P1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rw [← Real.rpow_natCast (1 / (2 * Real.pi)) P1,
      show (1 / (2 * Real.pi) : ℝ) = (2 * Real.pi) ^ (-1 : ℝ) by
        rw [Real.rpow_neg_one, one_div],
      ← Real.rpow_mul (by positivity), Real.div_rpow (by positivity) hβ.le]
    have h1 : (2 * Real.pi) ^ (-1 * (P1 : ℝ)) * (2 * Real.pi) ^ ((P1 : ℝ) / 2) =
        (2 * Real.pi) ^ (-((P1 : ℝ) / 2)) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have h2 : (2 * Real.pi * β) ^ (-((P1 : ℝ) / 2)) =
        (2 * Real.pi) ^ (-((P1 : ℝ) / 2)) * β ^ (-((P1 : ℝ) / 2)) :=
      Real.mul_rpow (by positivity) hβ.le
    rw [h2, ← h1, Real.rpow_neg hβ.le, div_eq_mul_inv]; ring
  rw [← mul_assoc, hpre]
  congr 2
  unfold cSqSum
  push_cast
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  field_simp [hβC]; ring

/-- Exact closed form of the open-window integral `windowOpenInt P1 β γ (expObs c)` (`β > 0`). -/
theorem windowOpenInt_expObs (P1 : ℕ) {β : ℝ} (hβ : 0 < β) (γ : ℝ) (c : Fin P1 → ℂ) :
    windowOpenInt P1 β γ (expObs c) =
      (((2 * Real.pi * β : ℝ) ^ (-((P1 : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ)) +
          Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) * cSum c -
          (P1 : ℂ) * (γ : ℂ) ^ 2 / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) := by
  unfold windowOpenInt
  let c' : Fin P1 → ℂ := fun p => c p + Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ)))
  have hrew : ∀ x : Fin P1 → ℝ,
      expObs c x *
          (∏ p : Fin P1,
            (((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ))) * (x p : ℂ)))) =
        expObs c' x *
          (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) := by
    intro x
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    unfold expObs
    have hmul : Complex.exp (∑ p : Fin P1, c p * (x p : ℂ)) *
        Complex.exp (∑ p : Fin P1, Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ))) * (x p : ℂ)) =
        Complex.exp (∑ p : Fin P1, c' p * (x p : ℂ)) := by
      rw [← Complex.exp_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun p _ => ?_; dsimp only [c']; ring
    calc Complex.exp (∑ p : Fin P1, c p * (x p : ℂ)) *
          ((∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
            Complex.exp (∑ p : Fin P1, Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ))) * (x p : ℂ)))
        = (Complex.exp (∑ p : Fin P1, c p * (x p : ℂ)) *
            Complex.exp (∑ p : Fin P1, Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ))) * (x p : ℂ))) *
            (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hmul]
  simp_rw [hrew]
  rw [windowGaussianInt_expObs P1 hβ c']
  congr 2
  have hsq : cSqSum c' = cSqSum c +
      2 * Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ))) * cSum c -
      (P1 : ℂ) * ((γ : ℂ) / (2 * (Real.pi : ℂ))) ^ 2 := by
    unfold cSqSum cSum
    have hexp : ∀ p : Fin P1, (c' p) ^ 2 = (c p) ^ 2 +
        2 * Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ))) * c p -
        ((γ : ℂ) / (2 * (Real.pi : ℂ))) ^ 2 := by
      intro p; dsimp only [c']
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination ((γ : ℂ) / (2 * (Real.pi : ℂ))) ^ 2 * hI2
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsq]
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hβC, hpiC]; ring

/-- Exact closed form of the normalized open-window expectation `windowOpenExp P1 β γ (expObs c)` (`β > 0`). -/
theorem windowOpenExp_expObs (P1 : ℕ) {β : ℝ} (hβ : 0 < β) (γ : ℝ) (c : Fin P1 → ℂ) :
    windowOpenExp P1 β γ (expObs c) =
      Complex.exp (cSqSum c / (2 * (β : ℂ)) +
        Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) * cSum c) := by
  unfold windowOpenExp
  have h1 : (fun _ : Fin P1 → ℝ => (1 : ℂ)) = expObs (fun _ : Fin P1 => (0 : ℂ)) := by
    ext x; unfold expObs; simp
  rw [h1, windowOpenInt_expObs P1 hβ γ c, windowOpenInt_expObs P1 hβ γ (fun _ => 0)]
  have hc0 : cSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSum; simp
  have hc0sq : cSqSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSqSum; simp
  rw [hc0, hc0sq]
  have hpre_ne : (((2 * Real.pi * β : ℝ) ^ (-((P1 : ℝ) / 2)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [mul_div_mul_left _ _ hpre_ne, ← Complex.exp_sub]
  congr 1; ring

/-- **Master exact `P1`-dimensional fixed-charge window integral (`P1 ≥ 1, P2 ≥ 1, β > 0`):**
integrating out the `P2` exterior plaquettes at fixed total charge `q : ℤ` yields
`gVillainPer (P1 + P2) β q * exp(T(c)/(2β) + (2π q / (P1 + P2)) S(c) - S(c)² / (2β (P1 + P2)))`. -/
theorem windowSectorInt_expObs {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2) {β : ℝ} (hβ : 0 < β)
    (q : ℤ) (c : Fin P1 → ℂ) :
    windowSectorInt P1 P2 β q (expObs c) =
      (gVillainPer (P1 + P2) β q : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ)) +
          ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
          (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) := by
  have hP1pos : (0 : ℝ) < P1 := by exact_mod_cast (by omega : 0 < P1)
  have hP2pos : (0 : ℝ) < P2 := by exact_mod_cast (by omega : 0 < P2)
  have hPpos : (0 : ℝ) < (P1 + P2 : ℕ) := by exact_mod_cast (by omega : 0 < P1 + P2)
  have h2piβ : 0 < 2 * Real.pi * β := by positivity
  unfold windowSectorInt
  -- Substitute Fourier representation of `gExt P2 β (q - windowCharge x)`
  let K : (Fin P1 → ℝ) → ℝ → ℂ := fun x s =>
    expObs c x *
      (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
      (((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
      Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
      Complex.exp (Complex.I * ((2 * Real.pi * ((q : ℝ) - windowCharge x) : ℝ) : ℂ) * (s : ℂ))
  have hK_eq : ∀ x : Fin P1 → ℝ,
      expObs c x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
          (gExt P2 β ((q : ℝ) - windowCharge x) : ℂ) =
        ∫ s : ℝ, K x s := by
    intro x
    rw [gExt_eq_fourier_integral hP2 hβ ((q : ℝ) - windowCharge x), ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only [K]; ring
  simp_rw [hK_eq]
  -- Product integrability for Fubini (`‖K x s‖` factorizes cleanly into `gx x * hs s`)
  have hInt : Integrable (Function.uncurry K) (volume.prod volume) := by
    let gx : (Fin P1 → ℝ) → ℝ := fun x =>
      (1 / (2 * Real.pi)) ^ P1 *
        Real.exp (-(β / 2) * (∑ p : Fin P1, (x p) ^ 2) + ∑ p : Fin P1, (c p).re * x p)
    let hs : ℝ → ℝ := fun s =>
      (2 * Real.pi * β) ^ (-((P2 : ℝ) / 2)) * Real.exp (-((P2 : ℝ) / (2 * β)) * s ^ 2)
    have hgx_int : Integrable gx volume := by
      have hC := GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := Fin P1)
        (b := ((β / 2 : ℝ) : ℂ)) (by simp only [Complex.ofReal_re]; positivity) (fun p => ((c p).re : ℂ))
      have hre : Integrable (fun x : Fin P1 → ℝ =>
          Real.exp (-(β / 2) * (∑ p : Fin P1, (x p) ^ 2) + ∑ p : Fin P1, (c p).re * x p)) volume := by
        refine hC.norm.congr (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        have harg : -(((β / 2 : ℝ) : ℂ)) * ∑ i : Fin P1, (x i : ℂ) ^ 2 +
            ∑ i : Fin P1, ((c i).re : ℂ) * (x i : ℂ) =
            (((-(β / 2) * ∑ p : Fin P1, (x p) ^ 2 + ∑ p : Fin P1, (c p).re * x p : ℝ) : ℂ)) := by
          push_cast; rfl
        rw [harg, Complex.norm_exp_ofReal]
      exact hre.const_mul _
    have hhs_int : Integrable hs volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < (P2 : ℝ) / (2 * β))).const_mul _
    have hprod_int : Integrable (fun p : (Fin P1 → ℝ) × ℝ => gx p.1 * hs p.2) (volume.prod volume) :=
      hgx_int.mul_prod hhs_int
    have hmeas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) := by
      refine Continuous.aestronglyMeasurable ?_
      unfold Function.uncurry K expObs windowCharge
      fun_prop
    refine hprod_int.mono' hmeas (Filter.Eventually.of_forall fun ⟨x, s⟩ => ?_)
    dsimp only [Function.uncurry, K, gx, hs]
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have hnorm_phase : ‖Complex.exp (Complex.I * ((2 * Real.pi * ((q : ℝ) - windowCharge x) : ℝ) : ℂ) * (s : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hnorm_exp_s : ‖Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2)‖ =
        Real.exp (-((P2 : ℝ) / (2 * β)) * s ^ 2) := by
      have harg : -(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2 =
          (((-((P2 : ℝ) / (2 * β)) * s ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
      rw [harg, Complex.norm_exp_ofReal]
    have hnorm_pre : ‖(((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ)‖ =
        (2 * Real.pi * β) ^ (-((P2 : ℝ) / 2)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos h2piβ _).le]
    have hnorm_obs : ‖expObs c x‖ = Real.exp (∑ p : Fin P1, (c p).re * x p) := by
      unfold expObs; rw [Complex.norm_exp]; congr 1
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_; simp [Complex.mul_re]
    have hnorm_prod : ‖∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)‖ =
        (1 / (2 * Real.pi)) ^ P1 * Real.exp (-(β / 2) * (∑ p : Fin P1, (x p) ^ 2)) := by
      rw [norm_prod]
      have hterm : ∀ p : Fin P1,
          ‖((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)‖ =
            (1 / (2 * Real.pi)) * Real.exp (-(β / 2) * (x p) ^ 2) := by
        intro p
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, div_eq_inv_mul]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum]
    rw [hnorm_phase, hnorm_exp_s, hnorm_pre, hnorm_obs, hnorm_prod, mul_one]
    have hexp_add : Real.exp (∑ p : Fin P1, (c p).re * x p) *
        Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2) =
        Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2 + ∑ p : Fin P1, (c p).re * x p) := by
      rw [← Real.exp_add, add_comm]
    calc Real.exp (∑ p : Fin P1, (c p).re * x p) *
          ((1 / (2 * Real.pi)) ^ P1 * Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2)) *
          (2 * Real.pi * β) ^ (-((P2 : ℝ) / 2)) * Real.exp (-((P2 : ℝ) / (2 * β)) * s ^ 2)
        = (1 / (2 * Real.pi)) ^ P1 *
            (Real.exp (∑ p : Fin P1, (c p).re * x p) *
              Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2)) *
            ((2 * Real.pi * β) ^ (-((P2 : ℝ) / 2)) * Real.exp (-((P2 : ℝ) / (2 * β)) * s ^ 2)) := by ring
      _ = _ := by rw [hexp_add]
      _ ≤ _ := le_rfl
  rw [MeasureTheory.integral_integral_swap hInt]
  -- Evaluate the inner `x`-integral for each `s : ℝ` via `windowGaussianInt_expObs`
  have hinner : ∀ s : ℝ, (∫ x : Fin P1 → ℝ, K x s) =
      (((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        Complex.exp (-((((P1 + P2 : ℕ) : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2 +
          Complex.I * (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) - cSum c / (β : ℂ)) * (s : ℂ) + 0) := by
    intro s
    let cs : Fin P1 → ℂ := fun p => c p - Complex.I * (s : ℂ)
    have hK_split : ∀ x : Fin P1 → ℝ,
        K x s = ((((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
            Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ))) *
          (expObs cs x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ))) := by
      intro x
      dsimp only [K]
      unfold expObs windowCharge
      have hphase : Complex.exp (Complex.I * ((2 * Real.pi * ((q : ℝ) - (∑ p : Fin P1, x p) / (2 * Real.pi)) : ℝ) : ℂ) * (s : ℂ)) =
          Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
            Complex.exp (-(Complex.I * (s : ℂ)) * (∑ p : Fin P1, (x p : ℂ))) := by
        rw [← Complex.exp_add]; congr 1
        have hmul : 2 * Real.pi * ((q : ℝ) - (∑ p : Fin P1, x p) / (2 * Real.pi)) =
            2 * Real.pi * (q : ℝ) - ∑ p : Fin P1, x p := by
          field_simp [Real.pi_ne_zero]
        rw [hmul]; push_cast; ring
      rw [hphase]
      have hcomb : Complex.exp (∑ p : Fin P1, c p * (x p : ℂ)) *
            Complex.exp (-(Complex.I * (s : ℂ)) * ∑ p : Fin P1, (x p : ℂ)) =
          Complex.exp (∑ p : Fin P1, cs p * (x p : ℂ)) := by
        rw [← Complex.exp_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun p _ => ?_; dsimp only [cs]; ring
      calc Complex.exp (∑ p : Fin P1, c p * (x p : ℂ)) *
            (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
            (((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
            (Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
              Complex.exp (-(Complex.I * (s : ℂ)) * ∑ p : Fin P1, (x p : ℂ)))
          = ((((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
              Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
              Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ))) *
            ((Complex.exp (∑ p : Fin P1, c p * (x p : ℂ)) *
              Complex.exp (-(Complex.I * (s : ℂ)) * ∑ p : Fin P1, (x p : ℂ))) *
              (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hcomb]
    simp_rw [hK_split, MeasureTheory.integral_const_mul]
    rw [windowGaussianInt_expObs P1 hβ cs]
    have hpow : (((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
        (((2 * Real.pi * β : ℝ) ^ (-((P1 : ℝ) / 2)) : ℝ) : ℂ) =
        (((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add h2piβ]
      congr 2; push_cast; ring
    have hsq : cSqSum cs = cSqSum c - 2 * Complex.I * (s : ℂ) * cSum c - (P1 : ℂ) * (s : ℂ) ^ 2 := by
      unfold cSqSum cSum
      have hexp : ∀ p : Fin P1, (cs p) ^ 2 = (c p) ^ 2 - 2 * Complex.I * (s : ℂ) * c p - (s : ℂ) ^ 2 := by
        intro p; dsimp only [cs]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (s : ℂ) ^ 2 * hI2
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsq]
    have hexps : Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
          Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
          Complex.exp ((cSqSum c - 2 * Complex.I * (s : ℂ) * cSum c - (P1 : ℂ) * (s : ℂ) ^ 2) / (2 * (β : ℂ))) =
        Complex.exp (cSqSum c / (2 * (β : ℂ))) *
          Complex.exp (-((((P1 + P2 : ℕ) : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2 +
            Complex.I * (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) - cSum c / (β : ℂ)) * (s : ℂ) + 0) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      field_simp [hβC]; ring
    calc (((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
          Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
          Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
          ((((2 * Real.pi * β : ℝ) ^ (-((P1 : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp ((cSqSum c - 2 * Complex.I * (s : ℂ) * cSum c - (P1 : ℂ) * (s : ℂ) ^ 2) / (2 * (β : ℂ))))
        = ((((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
            (((2 * Real.pi * β : ℝ) ^ (-((P1 : ℝ) / 2)) : ℝ) : ℂ)) *
          (Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
            Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
            Complex.exp ((cSqSum c - 2 * Complex.I * (s : ℂ) * cSum c - (P1 : ℂ) * (s : ℂ) ^ 2) / (2 * (β : ℂ)))) := by ring
      _ = _ := by rw [hpow, hexps]; ring
  simp_rw [hinner, MeasureTheory.integral_const_mul]
  -- Evaluate the outer `s`-integral via `integral_cexp_quadratic`
  have hb_neg : (-((((P1 + P2 : ℕ) : ℝ) / (2 * β) : ℝ) : ℂ)).re < 0 := by
    simp only [Complex.neg_re, Complex.ofReal_re]; linarith [div_pos hPpos (mul_pos two_pos hβ)]
  rw [integral_cexp_quadratic hb_neg]
  rw [neg_neg]
  have hcpow : ((Real.pi : ℂ) / ((((P1 + P2 : ℕ) : ℝ) / (2 * β) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      (((2 * Real.pi * β : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ((((P1 + P2 : ℕ) : ℝ) / (2 * β) : ℝ) : ℂ) =
        (((2 * Real.pi * β / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)) := by
      push_cast; field_simp [hβ.ne', hPpos.ne']
    rw [hdiv, show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
    congr 1; rw [Real.div_rpow h2piβ.le hPpos.le, Real.sqrt_eq_rpow]
  rw [hcpow]
  have hpow_g : (((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
      (((2 * Real.pi * β : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) =
      ((((2 * Real.pi * β : ℝ) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) /
        Real.sqrt ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [mul_div_assoc', ← Real.rpow_add h2piβ]; congr 2; ring
  unfold gVillainPer
  have hexp_comb : Complex.exp (cSqSum c / (2 * (β : ℂ))) *
      Complex.exp (0 - (Complex.I * (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) - cSum c / (β : ℂ))) ^ 2 /
        (4 * -((((P1 + P2 : ℕ) : ℝ) / (2 * β) : ℝ) : ℂ))) =
      ((Real.exp (-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) * (q : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ)) +
          ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
          (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hPC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [mul_pow, hI2]
    push_cast
    field_simp [hβC, hPC]; ring
  calc (((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        ((((2 * Real.pi * β : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.exp (0 - (Complex.I * (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) - cSum c / (β : ℂ))) ^ 2 /
            (4 * -((((P1 + P2 : ℕ) : ℝ) / (2 * β) : ℝ) : ℂ))))
      = ((((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
          (((2 * Real.pi * β : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)) *
        (Complex.exp (cSqSum c / (2 * (β : ℂ))) *
          Complex.exp (0 - (Complex.I * (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) - cSum c / (β : ℂ))) ^ 2 /
            (4 * -((((P1 + P2 : ℕ) : ℝ) / (2 * β) : ℝ) : ℂ)))) := by ring
    _ = _ := by rw [hpow_g, hexp_comb]; push_cast; ring

/-- Exact normalization of the fixed-charge denominator (`P1 ≥ 1, P2 ≥ 1, β > 0`):
`windowSectorInt P1 P2 β q (fun _ => 1) = gVillainPer (P1 + P2) β q`. -/
theorem windowSectorInt_one {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2) {β : ℝ} (hβ : 0 < β)
    (q : ℤ) :
    windowSectorInt P1 P2 β q (fun _ => 1) = (gVillainPer (P1 + P2) β q : ℂ) := by
  have h1 : (fun _ : Fin P1 → ℝ => (1 : ℂ)) = expObs (fun _ : Fin P1 => (0 : ℂ)) := by
    ext x; unfold expObs; simp
  rw [h1, windowSectorInt_expObs hP1 hP2 hβ q (fun _ => 0)]
  have hc0 : cSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSum; simp
  have hc0sq : cSqSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSqSum; simp
  simp [hc0, hc0sq]

/-- In Model A with Gaussian weight (`P1 ≥ 1, P2 ≥ 1, β > 0`), the fixed-charge denominator never vanishes. -/
theorem windowSectorInt_one_ne_zero {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2) {β : ℝ}
    (hβ : 0 < β) (q : ℤ) :
    windowSectorInt P1 P2 β q (fun _ => 1) ≠ 0 := by
  rw [windowSectorInt_one hP1 hP2 hβ q]
  exact_mod_cast (gVillainPer_pos (by omega : 1 ≤ P1 + P2) hβ q).ne'

/-- Linearity of `windowSectorInt` on sums of exponential observables (used for `cosLoopObs` and `cosPhase`). -/
lemma windowSectorInt_expObs_add_div_two {P1 P2 : ℕ} (_hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (q : ℤ) (c1 c2 : Fin P1 → ℂ) :
    windowSectorInt P1 P2 β q (fun x => (expObs c1 x + expObs c2 x) / 2) =
      (windowSectorInt P1 P2 β q (expObs c1) + windowSectorInt P1 P2 β q (expObs c2)) / 2 := by
  have hint : ∀ c : Fin P1 → ℂ,
      Integrable (fun x : Fin P1 → ℝ =>
        expObs c x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
          (gExt P2 β ((q : ℝ) - windowCharge x) : ℂ)) volume := by
    intro c
    have hM : 0 ≤ (2 * Real.pi * β) ^ (-(((P2 : ℝ) - 1) / 2)) / Real.sqrt (P2 : ℝ) := by
      have hP2pos : (0 : ℝ) < P2 := by exact_mod_cast (by omega : 0 < P2)
      positivity
    have hC := GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := Fin P1)
      (b := ((β / 2 : ℝ) : ℂ)) (by simp; positivity) (fun p => ((c p).re : ℂ))
    have hdom : Integrable (fun x : Fin P1 → ℝ =>
        ((1 / (2 * Real.pi)) ^ P1 * ((2 * Real.pi * β) ^ (-(((P2 : ℝ) - 1) / 2)) / Real.sqrt (P2 : ℝ))) *
          ‖Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P1, (x p : ℂ) ^ 2 +
            ∑ p : Fin P1, ((c p).re : ℂ) * (x p : ℂ))‖) volume := hC.norm.const_mul _
    have hmeas : AEStronglyMeasurable (fun x : Fin P1 → ℝ =>
        expObs c x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
          (gExt P2 β ((q : ℝ) - windowCharge x) : ℂ)) volume := by
      refine Continuous.aestronglyMeasurable ?_
      unfold expObs gExt windowCharge; fun_prop
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul]
    have hnorm_g : ‖(gExt P2 β ((q : ℝ) - windowCharge x) : ℂ)‖ ≤
        (2 * Real.pi * β) ^ (-(((P2 : ℝ) - 1) / 2)) / Real.sqrt (P2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (gExt_pos hP2 hβ _).le]
      unfold gExt
      have hexp1 : Real.exp (-(2 * Real.pi ^ 2 * β / (P2 : ℝ)) * ((q : ℝ) - windowCharge x) ^ 2) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have hP2pos : (0 : ℝ) < P2 := by exact_mod_cast (by omega : 0 < P2)
        have h1 : 0 ≤ (2 * Real.pi ^ 2 * β / (P2 : ℝ)) * ((q : ℝ) - windowCharge x) ^ 2 := by positivity
        linarith
      calc ((2 * Real.pi * β) ^ (-(((P2 : ℝ) - 1) / 2)) / Real.sqrt (P2 : ℝ)) *
            Real.exp (-(2 * Real.pi ^ 2 * β / (P2 : ℝ)) * ((q : ℝ) - windowCharge x) ^ 2)
          ≤ ((2 * Real.pi * β) ^ (-(((P2 : ℝ) - 1) / 2)) / Real.sqrt (P2 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hexp1 hM
        _ = _ := mul_one _
    have hnorm_obs : ‖expObs c x‖ = Real.exp (∑ p : Fin P1, (c p).re * x p) := by
      unfold expObs; rw [Complex.norm_exp]; congr 1
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_; simp [Complex.mul_re]
    have hnorm_prod : ‖∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)‖ =
        (1 / (2 * Real.pi)) ^ P1 * Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2) := by
      rw [norm_prod]
      have hterm : ∀ p : Fin P1,
          ‖((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)‖ =
            (1 / (2 * Real.pi)) * Real.exp (-(β / 2) * (x p) ^ 2) := by
        intro p; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, div_eq_inv_mul]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum]
    have hnorm_C : ‖Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P1, (x p : ℂ) ^ 2 +
        ∑ p : Fin P1, ((c p).re : ℂ) * (x p : ℂ))‖ =
        Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2) * Real.exp (∑ p : Fin P1, (c p).re * x p) := by
      have harg : -(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P1, (x p : ℂ) ^ 2 +
          ∑ p : Fin P1, ((c p).re : ℂ) * (x p : ℂ) =
          (((-(β / 2) * ∑ p : Fin P1, (x p) ^ 2 + ∑ p : Fin P1, (c p).re * x p : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [harg, Complex.norm_exp_ofReal, Real.exp_add]
    rw [hnorm_obs, hnorm_prod, hnorm_C]
    have hnonneg : 0 ≤ Real.exp (∑ p : Fin P1, (c p).re * x p) *
        ((1 / (2 * Real.pi)) ^ P1 * Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2)) := by positivity
    calc Real.exp (∑ p : Fin P1, (c p).re * x p) *
          ((1 / (2 * Real.pi)) ^ P1 * Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2)) *
          ‖(gExt P2 β ((q : ℝ) - windowCharge x) : ℂ)‖
        ≤ Real.exp (∑ p : Fin P1, (c p).re * x p) *
            ((1 / (2 * Real.pi)) ^ P1 * Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2)) *
            ((2 * Real.pi * β) ^ (-(((P2 : ℝ) - 1) / 2)) / Real.sqrt (P2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorm_g hnonneg
      _ = _ := by ring
  unfold windowSectorInt
  have hrew : ∀ x : Fin P1 → ℝ,
      ((expObs c1 x + expObs c2 x) / 2) *
          (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
          (gExt P2 β ((q : ℝ) - windowCharge x) : ℂ) =
        (1 / 2 : ℂ) *
          (expObs c1 x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
              (gExt P2 β ((q : ℝ) - windowCharge x) : ℂ) +
           expObs c2 x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
              (gExt P2 β ((q : ℝ) - windowCharge x) : ℂ)) := by
    intro x; ring
  simp_rw [hrew, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_add (hint c1) (hint c2)]; ring

/-! ## Section 1: Fixed-Charge Window Expectation & Large-Exterior Limit (Item 1) -/

/-- Normalized fixed-charge window expectation `E_fixedQ P1 P2 β q F`. -/
def E_fixedQ (P1 P2 : ℕ) (β : ℝ) (q : ℤ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  windowSectorInt P1 P2 β q F / windowSectorInt P1 P2 β q (fun _ => 1)

/-- **Exact finite-volume fixed-charge expectation (`P1 ≥ 1, P2 ≥ 1, β > 0`):**
`E_fixedQ P1 P2 β q (expObs c) = exp(T(c)/(2β) + (2π q / (P1 + P2)) S(c) - S(c)² / (2β (P1 + P2)))`. -/
theorem E_fixedQ_expObs {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2) {β : ℝ} (hβ : 0 < β)
    (q : ℤ) (c : Fin P1 → ℂ) :
    E_fixedQ P1 P2 β q (expObs c) =
      Complex.exp (cSqSum c / (2 * (β : ℂ)) +
        ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
        (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) := by
  unfold E_fixedQ
  rw [windowSectorInt_expObs hP1 hP2 hβ q c, windowSectorInt_one hP1 hP2 hβ q]
  have hg_ne : (gVillainPer (P1 + P2) β q : ℂ) ≠ 0 := by
    exact_mod_cast (gVillainPer_pos (by omega : 1 ≤ P1 + P2) hβ q).ne'
  exact mul_div_cancel_left₀ _ hg_ne

/-- **Large-exterior fixed-charge limit (`P1 ≥ 1, β > 0`, fixed `q : ℤ`):**
as `P2 → ∞`, `E_fixedQ P1 P2 β q (expObs c) → exp(T(c) / (2 β)) = windowOpenExp P1 β 0 (expObs c)`,
completely independent of `q`. -/
theorem tendsto_E_fixedQ_expObs {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β) (q : ℤ)
    (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => E_fixedQ P1 P2 β q (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) := by
  have hrew : ∀ᶠ P2 : ℕ in atTop,
      E_fixedQ P1 P2 β q (expObs c) =
        Complex.exp (cSqSum c / (2 * (β : ℂ)) +
          ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
          (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    exact E_fixedQ_expObs hP1 hP2 hβ q c
  rw [tendsto_congr' hrew, windowOpenExp_expObs P1 hβ 0 c]
  have hP_top : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_left atTop (P1 : ℝ) tendsto_natCast_atTop_atTop).congr fun P2 => by
      push_cast; rfl
  have hinvR : Tendsto (fun P2 : ℕ => (1 : ℝ) / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hP_top
  have hinvC : Tendsto (fun P2 : ℕ => (1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hinvR
    refine h.congr fun P2 => ?_
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Function.comp_apply]
  have ht1 : Tendsto (fun P2 : ℕ => ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c)
      atTop (𝓝 0) := by
    have h := (hinvC.const_mul (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ))).mul_const (cSum c)
    rw [mul_zero, zero_mul] at h
    refine h.congr fun P2 => ?_; push_cast; ring
  have ht2 : Tendsto (fun P2 : ℕ => (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))
      atTop (𝓝 0) := by
    have h := hinvC.const_mul ((cSum c) ^ 2 / (2 * (β : ℂ)))
    rw [mul_zero] at h
    refine h.congr fun P2 => ?_; ring
  have harg : Tendsto (fun P2 : ℕ => cSqSum c / (2 * (β : ℂ)) +
      ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
      (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))
      atTop (𝓝 (cSqSum c / (2 * (β : ℂ)) + Complex.I * ((0 : ℝ) / (2 * (Real.pi : ℂ) * (β : ℂ))) * cSum c)) := by
    simpa using ((tendsto_const_nhds.add ht1).sub ht2)
  exact Complex.continuous_exp.continuousAt.tendsto.comp harg

/-- Fixed-charge large-exterior limit for a Wilson loop `wilsonLoopObs P1 A k` (`A ≤ P1, 1 ≤ P1, β > 0`):
`E_fixedQ P1 P2 β q (wilsonLoopObs P1 A k) → exp(-A k² / (2 β))`, independent of `q`. -/
theorem tendsto_E_fixedQ_wilsonLoop {P1 A : ℕ} (hP1 : 1 ≤ P1) (hA : A ≤ P1) {β : ℝ} (hβ : 0 < β)
    (q k : ℤ) :
    Tendsto (fun P2 : ℕ => E_fixedQ P1 P2 β q (wilsonLoopObs P1 A k)) atTop
      (𝓝 (Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ))))) := by
  have h := tendsto_E_fixedQ_expObs hP1 hβ q (wilsonLoopCoupling P1 A k)
  rw [windowOpenExp_expObs P1 hβ 0, cSqSum_wilsonLoop hA k] at h
  simpa [wilsonLoopObs] using h

/-- Fixed-charge large-exterior limit for a real cosine Wilson loop `cosLoopObs P1 A k`
(`A ≤ P1, 1 ≤ P1, β > 0`): converges to `exp(-A k² / (2 β))`, independent of `q`. -/
theorem tendsto_E_fixedQ_cosLoop {P1 A : ℕ} (hP1 : 1 ≤ P1) (hA : A ≤ P1) {β : ℝ} (hβ : 0 < β)
    (q k : ℤ) :
    Tendsto (fun P2 : ℕ => E_fixedQ P1 P2 β q (cosLoopObs P1 A k)) atTop
      (𝓝 (Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ))))) := by
  have hrew : ∀ᶠ P2 : ℕ in atTop,
      E_fixedQ P1 P2 β q (cosLoopObs P1 A k) =
        (E_fixedQ P1 P2 β q (wilsonLoopObs P1 A k) + E_fixedQ P1 P2 β q (wilsonLoopObs P1 A (-k))) / 2 := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    unfold E_fixedQ cosLoopObs wilsonLoopObs
    rw [windowSectorInt_expObs_add_div_two hP1 hP2 hβ q]
    ring
  rw [tendsto_congr' hrew]
  have h1 := tendsto_E_fixedQ_wilsonLoop hP1 hA hβ q k
  have h2 := tendsto_E_fixedQ_wilsonLoop hP1 hA hβ q (-k)
  have h2' : Tendsto (fun P2 : ℕ => E_fixedQ P1 P2 β q (wilsonLoopObs P1 A (-k))) atTop
      (𝓝 (Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ))))) := by
    have hlim : Complex.exp (-((A : ℂ) * ((-k : ℤ) : ℂ) ^ 2) / (2 * (β : ℂ))) =
        Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ))) := by
      congr 1; push_cast; ring
    rwa [hlim] at h2
  have havg := (h1.add h2').div_const 2
  have havg_eq : (Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ))) +
      Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ)))) / 2 =
      Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ))) := by ring
  rwa [havg_eq] at havg

/-- Fixed-charge large-exterior limit for a local phase insertion `localPhaseObs P1 lam`
(`1 ≤ P1, β > 0`): converges to `exp(-P1 lam² / (8 π² β))`, independent of `q`. -/
theorem tendsto_E_fixedQ_localPhase {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β) (q : ℤ)
    (lam : ℝ) :
    Tendsto (fun P2 : ℕ => E_fixedQ P1 P2 β q (localPhaseObs P1 lam)) atTop
      (𝓝 (Complex.exp (-((P1 : ℂ) * (lam : ℂ) ^ 2) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))))) := by
  have h := tendsto_E_fixedQ_expObs hP1 hβ q (localPhaseCoupling P1 lam)
  rw [windowOpenExp_expObs P1 hβ 0, cSqSum_localPhase P1 lam] at h
  have hlim : Complex.exp (-((P1 : ℂ) * ((lam : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) / (2 * (β : ℂ)) +
      Complex.I * (((0 : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) * cSum (localPhaseCoupling P1 lam)) =
      Complex.exp (-((P1 : ℂ) * (lam : ℂ) ^ 2) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) := by
    congr 1
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [Complex.ofReal_zero, zero_div, mul_zero, zero_mul, add_zero]
    field_simp [hβC, hpiC]; ring
  rwa [hlim] at h

/-- Fixed-charge large-exterior limit for a finite-dimensional multi-source observable
`multiSourceObs c0 a J` (`1 ≤ P1, β > 0`): converges to `windowOpenExp P1 β 0 (multiSourceObs c0 a J)`. -/
theorem tendsto_E_fixedQ_multiSource {P1 d : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β) (q : ℤ)
    (c0 : Fin P1 → ℂ) (a : Fin d → Fin P1 → ℂ) (J : Fin d → ℂ) :
    Tendsto (fun P2 : ℕ => E_fixedQ P1 P2 β q (multiSourceObs c0 a J)) atTop
      (𝓝 (windowOpenExp P1 β 0 (multiSourceObs c0 a J))) :=
  tendsto_E_fixedQ_expObs hP1 hβ q (multiSourceCoupling c0 a J)

/-- Exterior-phase-tilted fixed-charge integral with exterior weight `exp(i α (q - Q_1(x)))`. -/
def windowSectorIntTilted (P1 P2 : ℕ) (β α : ℝ) (q : ℤ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  Complex.exp (Complex.I * (α : ℂ) * (q : ℂ)) *
    windowSectorInt P1 P2 β q (fun x => F x * localPhaseObs P1 (-α) x)

/-- Normalized exterior-phase-tilted fixed-charge expectation. -/
def E_fixedQTilted (P1 P2 : ℕ) (β α : ℝ) (q : ℤ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  windowSectorIntTilted P1 P2 β α q F / windowSectorIntTilted P1 P2 β α q (fun _ => 1)

/-- **Exterior phase tilt `exp(i α Q_2)` shifts the fixed-charge `P2 → ∞` limit to `γ = -α`**
(`1 ≤ P1, β > 0`), with never-vanishing denominator for all `P2 ≥ 1` and all `q : ℤ`. -/
theorem tendsto_E_fixedQ_tilted_expObs {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (q : ℤ) (c : Fin P1 → ℂ) :
    (∀ P2 : ℕ, 1 ≤ P2 → windowSectorIntTilted P1 P2 β α q (fun _ => 1) ≠ 0) ∧
    Tendsto (fun P2 : ℕ => E_fixedQTilted P1 P2 β α q (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β (-α) (expObs c))) := by
  let c' : Fin P1 → ℂ := fun p => c p + localPhaseCoupling P1 (-α) p
  have hprod : (fun x => expObs c x * localPhaseObs P1 (-α) x) = expObs c' := by
    ext x; unfold localPhaseObs expObs
    rw [← Complex.exp_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_; dsimp only [c']; ring
  have h1 : (fun x => (1 : ℂ) * localPhaseObs P1 (-α) x) = expObs (localPhaseCoupling P1 (-α)) := by
    ext x; simp [localPhaseObs]
  refine ⟨?_, ?_⟩
  · intro P2 hP2
    unfold windowSectorIntTilted
    rw [h1, windowSectorInt_expObs hP1 hP2 hβ q (localPhaseCoupling P1 (-α))]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (by exact_mod_cast (gVillainPer_pos (by omega : 1 ≤ P1 + P2) hβ q).ne')
        (Complex.exp_ne_zero _))
  · have hrew : ∀ᶠ P2 : ℕ in atTop,
        E_fixedQTilted P1 P2 β α q (expObs c) =
          E_fixedQ P1 P2 β q (expObs c') / E_fixedQ P1 P2 β q (expObs (localPhaseCoupling P1 (-α))) := by
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      unfold E_fixedQTilted windowSectorIntTilted E_fixedQ
      rw [hprod, h1, mul_div_mul_left _ _ (Complex.exp_ne_zero _),
        div_div_div_cancel_right₀ (windowSectorInt_one_ne_zero hP1 hP2 hβ q)]
    rw [tendsto_congr' hrew]
    have hnum := tendsto_E_fixedQ_expObs hP1 hβ q c'
    have hden := tendsto_E_fixedQ_expObs hP1 hβ q (localPhaseCoupling P1 (-α))
    have hden_ne : windowOpenExp P1 β 0 (expObs (localPhaseCoupling P1 (-α))) ≠ 0 := by
      rw [windowOpenExp_expObs P1 hβ 0]; exact Complex.exp_ne_zero _
    have hdiv := hnum.div hden hden_ne
    have hlim_eq : windowOpenExp P1 β 0 (expObs c') /
        windowOpenExp P1 β 0 (expObs (localPhaseCoupling P1 (-α))) =
        windowOpenExp P1 β (-α) (expObs c) := by
      rw [windowOpenExp_expObs P1 hβ (-α), windowOpenExp_expObs P1 hβ 0,
        windowOpenExp_expObs P1 hβ 0, ← Complex.exp_sub]
      congr 1
      have hsq : cSqSum c' = cSqSum c +
          2 * Complex.I * (((-α : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * cSum c +
          cSqSum (localPhaseCoupling P1 (-α)) := by
        unfold cSqSum cSum localPhaseCoupling
        have hexp : ∀ p : Fin P1, (c' p) ^ 2 = (c p) ^ 2 +
            2 * Complex.I * (((-α : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * c p +
            (Complex.I * (((-α : ℝ) : ℂ) / (2 * (Real.pi : ℂ)))) ^ 2 := by
          intro p; dsimp only [c', localPhaseCoupling]; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsq]
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp only [Complex.ofReal_zero, zero_div, mul_zero, zero_mul, add_zero, Complex.ofReal_neg]
      field_simp [hβC, hpiC]; ring
    rwa [hlim_eq] at hdiv

/-- **Vanishing-denominator classification (oscillatory window weight `cos(α Q_1)` in Model A):**
for `P1, P2 ≥ 1, β > 0`, `windowSectorInt P1 P2 β q (fun x => (localPhaseObs P1 α x + localPhaseObs P1 (-α) x) / 2) = 0`
iff `Real.cos ((P1 : ℝ) / ((P1 + P2 : ℕ) : ℝ) * α * (q : ℝ)) = 0`, witnessed at `P1 = P2 = 1, q = 1, α = π`. -/
theorem windowSectorInt_cosPhase_eq_zero_iff {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (q : ℤ) (α : ℝ) :
    windowSectorInt P1 P2 β q (fun x => (localPhaseObs P1 α x + localPhaseObs P1 (-α) x) / 2) = 0 ↔
      Real.cos (((P1 : ℝ) / ((P1 + P2 : ℕ) : ℝ)) * α * (q : ℝ)) = 0 := by
  unfold localPhaseObs
  rw [windowSectorInt_expObs_add_div_two hP1 hP2 hβ q,
    windowSectorInt_expObs hP1 hP2 hβ q (localPhaseCoupling P1 α),
    windowSectorInt_expObs hP1 hP2 hβ q (localPhaseCoupling P1 (-α))]
  rw [cSum_localPhase, cSqSum_localPhase, cSum_localPhase, cSqSum_localPhase]
  set r : ℝ := ((P1 : ℝ) / ((P1 + P2 : ℕ) : ℝ)) * α * (q : ℝ)
  set A : ℂ := -((P1 : ℂ) * ((α : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) / (2 * (β : ℂ)) -
      (Complex.I * (P1 : ℂ) * ((α : ℂ) / (2 * (Real.pi : ℂ)))) ^ 2 /
        (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))
  have hP_ne : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : P1 + P2 ≠ 0)
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpos_arg : -((P1 : ℂ) * ((α : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) / (2 * (β : ℂ)) +
      ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) *
        (Complex.I * (P1 : ℂ) * ((α : ℂ) / (2 * (Real.pi : ℂ)))) -
      (Complex.I * (P1 : ℂ) * ((α : ℂ) / (2 * (Real.pi : ℂ)))) ^ 2 /
        (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)) =
      A + (r : ℂ) * Complex.I := by
    dsimp only [A, r]; push_cast; field_simp [hP_ne, hpiC, hβC]; ring
  have hneg_arg : -((P1 : ℂ) * (((-α : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) / (2 * (β : ℂ)) +
      ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) *
        (Complex.I * (P1 : ℂ) * (((-α : ℝ) : ℂ) / (2 * (Real.pi : ℂ)))) -
      (Complex.I * (P1 : ℂ) * (((-α : ℝ) : ℂ) / (2 * (Real.pi : ℂ)))) ^ 2 /
        (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)) =
      A + (-(r : ℂ) * Complex.I) := by
    dsimp only [A, r]; push_cast; field_simp [hP_ne, hpiC, hβC]; ring
  rw [hpos_arg, hneg_arg, Complex.exp_add, Complex.exp_add]
  have hfac : ((gVillainPer (P1 + P2) β q : ℂ) * (Complex.exp A * Complex.exp ((r : ℂ) * Complex.I)) +
      (gVillainPer (P1 + P2) β q : ℂ) * (Complex.exp A * Complex.exp (-(r : ℂ) * Complex.I))) / 2 =
      (gVillainPer (P1 + P2) β q : ℂ) * Complex.exp A * (Real.cos r : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; ring
  rw [hfac]
  have hnz : (gVillainPer (P1 + P2) β q : ℂ) * Complex.exp A ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (gVillainPer_pos (by omega : 1 ≤ P1 + P2) hβ q).ne')
      (Complex.exp_ne_zero _)
  rw [mul_eq_zero, or_iff_right hnz, Complex.ofReal_eq_zero]

theorem windowSectorInt_cosPhase_vanishes_witness {β : ℝ} (hβ : 0 < β) :
    windowSectorInt 1 1 β 1 (fun x => (localPhaseObs 1 Real.pi x + localPhaseObs 1 (-Real.pi) x) / 2) = 0 := by
  rw [windowSectorInt_cosPhase_eq_zero_iff (le_refl 1) (le_refl 1) hβ 1 Real.pi]
  have h : ((1 : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ) * Real.pi * ((1 : ℤ) : ℝ) = Real.pi / 2 := by
    push_cast; ring
  rw [h, Real.cos_pi_div_two]

/-- **Vanishing-denominator classification in Model B (`PlaquetteWeight` / Wilson):**
for any positive even `2π`-periodic continuous weight `W` and `1 ≤ P1 + P2`, the fixed-charge
sector integral `sectorIntegral W (P1 + P2) q` vanishes iff `P1 + P2 ≤ 2 * |q|`. -/
theorem modelB_fixedQ_denom_vanishes_iff (W : PlaquetteWeight) {P1 P2 : ℕ} (hP : 1 ≤ P1 + P2)
    (q : ℤ) :
    sectorIntegral W (P1 + P2) q = 0 ↔ ((P1 + P2 : ℕ) : ℤ) ≤ 2 * |q| := by
  constructor
  · intro h0
    by_contra hlt
    push Not at hlt
    exact (sectorIntegral_pos_of_two_mul_abs_lt W hP hlt).ne' h0
  · intro hge
    exact sectorIntegral_eq_zero_of_two_mul_abs_ge W hP hge

/-! ## Section 2: Sum-First (Order 1) vs. Volume-First with Cutoff (Order 2) (Item 2) -/

/-- Symmetrically truncated sector-summed window numerator (`|q| ≤ N`). -/
def ZWindowTrunc (P1 P2 N : ℕ) (β γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * windowSectorInt P1 P2 β q F

/-- Symmetrically truncated window expectation ratio (`|q| ≤ N`). -/
def EWindowTrunc (P1 P2 N : ℕ) (β γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  ZWindowTrunc P1 P2 N β γ F / ZWindowTrunc P1 P2 N β γ (fun _ => 1)

/-- Full (sum-first) sector-summed window numerator over all `q : ℤ`. -/
def ZWindowFull (P1 P2 : ℕ) (β γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  ∑' q : ℤ, Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * windowSectorInt P1 P2 β q F

/-- Full (sum-first) window expectation ratio. -/
def EWindowFull (P1 P2 : ℕ) (β γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  ZWindowFull P1 P2 β γ F / ZWindowFull P1 P2 β γ (fun _ => 1)

/-- Summability of the fixed-charge sector series for `expObs c` (`P1 ≥ 1, P2 ≥ 1, β > 0`). -/
lemma summable_ZWindowSector_expObs {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) (c : Fin P1 → ℂ) :
    Summable (fun q : ℤ => Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
      windowSectorInt P1 P2 β q (expObs c)) := by
  have hPpos : (0 : ℝ) < (P1 + P2 : ℕ) := by exact_mod_cast (by omega : 0 < P1 + P2)
  have hα : 0 < 2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ) := by positivity
  set a : ℝ := 2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)
  set b : ℝ := |2 * Real.pi / ((P1 + P2 : ℕ) : ℝ) * (cSum c).re|
  set C0 : ℝ := ((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) /
      Real.sqrt ((P1 + P2 : ℕ) : ℝ)) *
    ‖Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))‖ *
    Real.exp (b ^ 2 / (2 * a))
  have hdom : Summable (fun q : ℤ => C0 * Real.exp (-(a / 2) * (q : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_int_sq (by positivity : 0 < a / 2)).mul_left C0
  refine Summable.of_norm_bounded hdom fun q => ?_
  rw [windowSectorInt_expObs hP1 hP2 hβ q c, norm_mul, norm_mul]
  have hph : ‖Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  rw [hph, one_mul, Complex.norm_real, Real.norm_of_nonneg (gVillainPer_pos (by omega) hβ q).le]
  have hsplit : Complex.exp (cSqSum c / (2 * (β : ℂ)) +
      ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
      (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) =
      Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) *
      Complex.exp (((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hsplit, norm_mul,
    Complex.norm_exp (((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c)]
  have hre_le : (((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c).re ≤
      b * |(q : ℝ)| := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have heq : 2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) * (cSum c).re =
        (2 * Real.pi / ((P1 + P2 : ℕ) : ℝ) * (cSum c).re) * (q : ℝ) := by ring
    rw [heq]
    calc (2 * Real.pi / ((P1 + P2 : ℕ) : ℝ) * (cSum c).re) * (q : ℝ)
        ≤ |(2 * Real.pi / ((P1 + P2 : ℕ) : ℝ) * (cSum c).re) * (q : ℝ)| := le_abs_self _
      _ = b * |(q : ℝ)| := abs_mul _ _
  have hquad : -a * (q : ℝ) ^ 2 + b * |(q : ℝ)| ≤ b ^ 2 / (2 * a) - (a / 2) * (q : ℝ) ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (a / 2) * |(q : ℝ)| - b / (2 * Real.sqrt (a / 2))) ^ 2 := sq_nonneg _
    have ha2 : 0 < a / 2 := by positivity
    have hsq2 : (Real.sqrt (a / 2)) ^ 2 = a / 2 := Real.sq_sqrt ha2.le
    have hne : Real.sqrt (a / 2) ≠ 0 := (Real.sqrt_pos.mpr ha2).ne'
    have hexp : (Real.sqrt (a / 2) * |(q : ℝ)| - b / (2 * Real.sqrt (a / 2))) ^ 2 =
        (a / 2) * (q : ℝ) ^ 2 - b * |(q : ℝ)| + b ^ 2 / (2 * a) := by
      have hq2 : |(q : ℝ)| ^ 2 = (q : ℝ) ^ 2 := sq_abs _
      field_simp [hne, hα.ne']
      rw [hsq2]; ring_nf; rw [hq2]
    linarith
  unfold gVillainPer
  dsimp only [C0]
  have h1 : Real.exp (-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) * (q : ℝ) ^ 2) *
      Real.exp (((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c).re ≤
      Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * (q : ℝ) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [a]; linarith
  have hpre_nn : 0 ≤ ((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) /
      Real.sqrt ((P1 + P2 : ℕ) : ℝ)) *
      ‖Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))‖ :=
    mul_nonneg (by positivity) (norm_nonneg _)
  calc ((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt ((P1 + P2 : ℕ) : ℝ) *
        Real.exp (-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) * (q : ℝ) ^ 2)) *
        (‖Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))‖ *
          Real.exp (((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c).re)
      = (((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt ((P1 + P2 : ℕ) : ℝ)) *
          ‖Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))‖) *
        (Real.exp (-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) * (q : ℝ) ^ 2) *
          Real.exp (((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c).re) := by ring
    _ ≤ (((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt ((P1 + P2 : ℕ) : ℝ)) *
          ‖Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))‖) *
        (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * (q : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hpre_nn
    _ = _ := by ring

/-- Exact dual-mode Poisson summation formula for `ZWindowFull P1 P2 β γ (expObs c)`
(`P1 ≥ 1, P2 ≥ 1, β > 0`). -/
theorem ZWindowFull_expObs_eq_dual {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) (c : Fin P1 → ℂ) :
    ZWindowFull P1 P2 β γ (expObs c) =
      ∑' n : ℤ, ((villainMode β n γ) ^ (P1 + P2) : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ)) -
          Complex.I * (cSum c / (β : ℂ)) * (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ)) := by
  have hPpos : (0 : ℝ) < (P1 + P2 : ℕ) := by exact_mod_cast (by omega : 0 < P1 + P2)
  have h2piβ : 0 < 2 * Real.pi * β := by positivity
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hPC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
  let bC : ℂ := (((2 * Real.pi * β / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ))
  let aC : ℂ := Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ))) + cSum c / ((P1 + P2 : ℕ) : ℂ)
  have hb_re : 0 < bC.re := by dsimp only [bC]; simp only [Complex.ofReal_re]; positivity
  have hpois := Complex.tsum_exp_neg_quadratic hb_re aC
  have hcpow : (1 / bC ^ (1 / 2 : ℂ)) =
      ((Real.sqrt ((P1 + P2 : ℕ) : ℝ) / (2 * Real.pi * β) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
    have hb_eq : bC = (((2 * Real.pi * β / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)) := rfl
    rw [hb_eq, show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), one_div, ← Complex.ofReal_inv]
    congr 1
    rw [Real.div_rpow h2piβ.le hPpos.le, inv_div, Real.sqrt_eq_rpow]
  have hLHS_eq : ZWindowFull P1 P2 β γ (expObs c) =
      ((((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) /
          Real.sqrt ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)) *
        Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) *
        (∑' q : ℤ, Complex.exp (-(Real.pi : ℂ) * bC * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * aC * (q : ℂ))) := by
    unfold ZWindowFull
    rw [← tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [windowSectorInt_expObs hP1 hP2 hβ q c]
    unfold gVillainPer
    have hexp : Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
        ((Real.exp (-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) * (q : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ)) +
          ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
          (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) =
        Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) *
          Complex.exp (-(Real.pi : ℂ) * bC * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * aC * (q : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [bC, aC]; push_cast; field_simp [hβC, hpiC, hPC]; ring
    rw [Complex.ofReal_mul]
    calc Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          (((((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) /
              Real.sqrt ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) *
            ((Real.exp (-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) * (q : ℝ) ^ 2) : ℝ) : ℂ)) *
          Complex.exp (cSqSum c / (2 * (β : ℂ)) +
            ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
            (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))))
        = ((((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) /
              Real.sqrt ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            ((Real.exp (-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) * (q : ℝ) ^ 2) : ℝ) : ℂ) *
            Complex.exp (cSqSum c / (2 * (β : ℂ)) +
              ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
              (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) := by ring
      _ = _ := by rw [hexp]; ring
  rw [hLHS_eq, hpois, hcpow]
  have hpow : ((((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) /
        Real.sqrt ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)) *
      ((Real.sqrt ((P1 + P2 : ℕ) : ℝ) / (2 * Real.pi * β) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    have hsqrt_ne : Real.sqrt ((P1 + P2 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
    have h1 : (2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) /
        Real.sqrt ((P1 + P2 : ℕ) : ℝ) *
        (Real.sqrt ((P1 + P2 : ℕ) : ℝ) / (2 * Real.pi * β) ^ ((1 : ℝ) / 2)) =
        (2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / (2 * Real.pi * β) ^ ((1 : ℝ) / 2) := by
      field_simp [hsqrt_ne]
    rw [h1, ← Real.rpow_sub h2piβ]; congr 1; ring
  have hpull : ((((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) /
        Real.sqrt ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)) *
      Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) *
      (((Real.sqrt ((P1 + P2 : ℕ) : ℝ) / (2 * Real.pi * β) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / bC * ((n : ℂ) + Complex.I * aC) ^ 2)) =
      ∑' n : ℤ, (((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
        (Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) *
          Complex.exp (-(Real.pi : ℂ) / bC * ((n : ℂ) + Complex.I * aC) ^ 2)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← hpow]; ring
  rw [hpull]
  refine tsum_congr fun n => ?_
  unfold villainMode
  have hpre : ((1 / Real.sqrt (2 * Real.pi * β) : ℝ) : ℂ) ^ (P1 + P2) =
      (((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]; congr 1
    rw [one_div, inv_pow, ← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul h2piβ.le,
      ← Real.rpow_neg h2piβ.le]
    congr 1; ring
  have hIa : (n : ℂ) + Complex.I * aC =
      (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ) + Complex.I * cSum c / ((P1 + P2 : ℕ) : ℂ) := by
    dsimp only [aC]; push_cast
    field_simp [hpiC, hPC]
    ring_nf; rw [Complex.I_sq]; ring
  have hexp : Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) *
      Complex.exp (-(Real.pi : ℂ) / bC * ((n : ℂ) + Complex.I * aC) ^ 2) =
      ((Real.exp (-(1 / (2 * β)) * ((n : ℝ) - γ / (2 * Real.pi)) ^ 2) : ℝ) : ℂ) ^ (P1 + P2) *
        Complex.exp (cSqSum c / (2 * (β : ℂ)) -
          Complex.I * (cSum c / (β : ℂ)) * (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ)) := by
    rw [hIa, Complex.ofReal_exp, ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp only [bC]
    have hPC' : (P1 : ℂ) + (P2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : P1 + P2 ≠ 0)
    push_cast; field_simp [hβC, hpiC, hPC']
    ring_nf; rw [Complex.I_sq]; ring
  rw [Complex.ofReal_mul, mul_pow, hpre, hexp]; ring

lemma ZWindowFull_one_eq_ZVillainPer {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    ZWindowFull P1 P2 β γ (fun _ => 1) = (ZVillainPer (P1 + P2) β γ : ℂ) := by
  have h1 : (fun _ : Fin P1 → ℝ => (1 : ℂ)) = expObs (fun _ : Fin P1 => (0 : ℂ)) := by
    ext x; unfold expObs; simp
  rw [h1, ZWindowFull_expObs_eq_dual hP1 hP2 hβ γ (fun _ => 0)]
  have hc0 : cSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSum; simp
  have hc0sq : cSqSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSqSum; simp
  unfold ZVillainPer
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  simp [hc0, hc0sq]

/-- **Order 1, Step 1 (`N → ∞` at fixed `P1 ≥ 1, P2 ≥ 1, β > 0`):**
the symmetrically truncated expectation converges to `EWindowFull P1 P2 β γ (expObs c)`. -/
theorem tendsto_EWindowTrunc_atTop_N_expObs {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) (c : Fin P1 → ℂ) :
    Tendsto (fun N : ℕ => EWindowTrunc P1 P2 N β γ (expObs c)) atTop
      (𝓝 (EWindowFull P1 P2 β γ (expObs c))) := by
  unfold EWindowTrunc EWindowFull ZWindowTrunc ZWindowFull
  have hnum := tendsto_sum_Icc_of_summable (summable_ZWindowSector_expObs hP1 hP2 hβ γ c)
  have h1 : (fun _ : Fin P1 → ℝ => (1 : ℂ)) = expObs (fun _ : Fin P1 => (0 : ℂ)) := by
    ext x; unfold expObs; simp
  have hden := tendsto_sum_Icc_of_summable (h1 ▸ summable_ZWindowSector_expObs hP1 hP2 hβ γ (fun _ => 0))
  have hden_ne : (∑' q : ℤ, Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
      windowSectorInt P1 P2 β q (fun _ => 1)) ≠ 0 := by
    change ZWindowFull P1 P2 β γ (fun _ => 1) ≠ 0
    rw [ZWindowFull_one_eq_ZVillainPer hP1 hP2 hβ γ]
    exact_mod_cast (ZVillainPer_pos (by omega : 1 ≤ P1 + P2) hβ γ).ne'
  exact hnum.div hden hden_ne

/-- `EWindowFull` is strictly `2π`-periodic in `γ` for any observable `F`. -/
theorem EWindowFull_periodic_gamma (P1 P2 : ℕ) (β γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) :
    EWindowFull P1 P2 β (γ + 2 * Real.pi) F = EWindowFull P1 P2 β γ F := by
  have hZ : ∀ G : (Fin P1 → ℝ) → ℂ, ZWindowFull P1 P2 β (γ + 2 * Real.pi) G = ZWindowFull P1 P2 β γ G := by
    intro G; unfold ZWindowFull
    refine tsum_congr fun q => ?_
    have hph : Complex.exp (Complex.I * ((γ + 2 * Real.pi : ℝ) : ℂ) * (q : ℂ)) =
        Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) := by
      have harg : Complex.I * ((γ + 2 * Real.pi : ℝ) : ℂ) * (q : ℂ) =
          Complex.I * (γ : ℂ) * (q : ℂ) + (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hph]
  unfold EWindowFull; rw [hZ F, hZ (fun _ => 1)]

/-- Generic mode-ratio tail decay for dual sums weighted by `exp(a * |n - n0|)` under a linear gap bound outside finite `s` (`β > 0, gap > 0`). -/
lemma tendsto_dual_tail_zero {β : ℝ} (hβ : 0 < β) (γ : ℝ) (n0 : ℤ) (s : Finset ℤ)
    (a : ℝ) {gap : ℝ} (hgap : 0 < gap)
    (hbound : ∀ n : ℤ, n ∉ s →
      1 ≤ (n - n0).natAbs ∧
      ((n - n0).natAbs : ℝ) * gap ≤
        (((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2) / (2 * β)) :
    Tendsto (fun P : ℕ => ∑' n : ℤ, if n ∈ s then (0 : ℝ) else
      Real.exp (a * ((n - n0).natAbs : ℝ)) * (villainMode β n γ / villainMode β n0 γ) ^ P)
      atTop (𝓝 0) := by
  have hratio_eq : ∀ P : ℕ, ∀ n : ℤ,
      (villainMode β n γ / villainMode β n0 γ) ^ P =
        Real.exp (-((P : ℝ) / (2 * β)) *
          (((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2)) := by
    intro P n; unfold villainMode
    have hpre : (1 / Real.sqrt (2 * Real.pi * β)) ≠ 0 :=
      (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).ne'
    rw [mul_div_mul_left _ _ hpre, ← Real.exp_sub, ← Real.exp_natCast_mul]
    congr 1; ring
  obtain ⟨P0, hP0⟩ := exists_nat_gt ((|a| + gap) / gap)
  have hP0_mul : |a| + gap < (P0 : ℝ) * gap := (div_lt_iff₀ hgap).mp hP0
  have hgeom_lt : Real.exp (-gap) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdom : ∀ P : ℕ, P0 ≤ P →
      0 ≤ (∑' n : ℤ, if n ∈ s then (0 : ℝ) else
        Real.exp (a * ((n - n0).natAbs : ℝ)) * (villainMode β n γ / villainMode β n0 γ) ^ P) ∧
      (∑' n : ℤ, if n ∈ s then (0 : ℝ) else
        Real.exp (a * ((n - n0).natAbs : ℝ)) * (villainMode β n γ / villainMode β n0 γ) ^ P) ≤
        2 * (Real.exp (-(((P : ℝ) - (P0 : ℝ) + 1) * gap)) / (1 - Real.exp (-gap))) := by
    intro P hP
    have hP_le : (P0 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have hPpos : (0 : ℝ) < P := by
      have : (0 : ℝ) < (P0 : ℝ) * gap := by
        have : 0 ≤ |a| := abs_nonneg a; linarith
      have hP0_pos : (0 : ℝ) < P0 := pos_of_mul_pos_left this hgap.le
      linarith
    let r : ℝ := ((P : ℝ) - (P0 : ℝ) + 1) * gap
    let g : ℤ → ℝ := fun n =>
      if n = n0 then 0 else Real.exp (-r) * (Real.exp (-gap)) ^ ((n - n0).natAbs - 1)
    have hle : ∀ n : ℤ,
        (if n ∈ s then (0 : ℝ) else
          Real.exp (a * ((n - n0).natAbs : ℝ)) * (villainMode β n γ / villainMode β n0 γ) ^ P) ≤ g n := by
      intro n; dsimp only [g]
      by_cases hns : n ∈ s
      · rw [ite_eq_left_iff.mpr (fun h => absurd hns h)]; split_ifs <;> positivity
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hns)]
        obtain ⟨hn1, hbd⟩ := hbound n hns
        have hne : n ≠ n0 := by intro heq; subst heq; simp at hn1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hratio_eq,
          ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : (P : ℝ) * (((n - n0).natAbs : ℝ) * gap) ≤
            (P : ℝ) * ((((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2) / (2 * β)) :=
          mul_le_mul_of_nonneg_left hbd hPpos.le
        have hna1 : (1 : ℝ) ≤ ((n - n0).natAbs : ℝ) := by exact_mod_cast hn1
        have ha_le : a * ((n - n0).natAbs : ℝ) ≤ |a| * ((n - n0).natAbs : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)
        have h2 : a * ((n - n0).natAbs : ℝ) - (P : ℝ) * (((n - n0).natAbs : ℝ) * gap) ≤
            -r + (((n - n0).natAbs - 1 : ℕ) : ℝ) * (-gap) := by
          rw [Nat.cast_sub hn1, Nat.cast_one]
          dsimp only [r]
          have hgap_coeff : ((P : ℝ) - (P0 : ℝ) + 1) * gap ≤ (P : ℝ) * gap - |a| := by linarith
          have hnonneg : 0 ≤ (((n - n0).natAbs : ℝ) - 1) * ((P : ℝ) - (P0 : ℝ)) * gap :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) hgap.le
          nlinarith
        have h3 : -((P : ℝ) / (2 * β)) *
            (((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2) =
            -((P : ℝ) * ((((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2) / (2 * β))) := by
          ring
        linarith
    let g0 : ℤ → ℝ := fun k =>
      if k = 0 then 0 else Real.exp (-r) * (Real.exp (-gap)) ^ (k.natAbs - 1)
    have hsum_g0 : Summable g0 := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hpos : Summable (fun k : ℕ => g0 (k : ℤ)) := by
        rw [← summable_nat_add_iff 1]
        refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt).mul_left
          (Real.exp (-r))).congr fun k => ?_
        dsimp only [g0]
        have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]; rfl
      refine ⟨hpos, hpos.congr fun k => ?_⟩; dsimp only [g0]; simp
    have hsum_g : Summable g := by
      have hcomp := (Equiv.addRight (-n0)).summable_iff.mpr hsum_g0
      refine hcomp.congr fun n => ?_
      dsimp only [g, g0, Function.comp_def, Equiv.coe_addRight]
      have hsub : n + -n0 = n - n0 := by ring
      rw [hsub]
      by_cases h : n = n0
      · subst h; simp
      · have h' : n - n0 ≠ 0 := sub_ne_zero.mpr h
        rw [ite_eq_right_iff.mpr (fun x => absurd x h'), ite_eq_right_iff.mpr (fun x => absurd x h)]
    have htsum_g : (∑' n : ℤ, g n) = 2 * (Real.exp (-r) / (1 - Real.exp (-gap))) := by
      have hshift : (∑' n : ℤ, g n) = ∑' k : ℤ, g0 k := by
        rw [← Equiv.tsum_eq (Equiv.addRight n0)]
        refine tsum_congr fun k => ?_
        dsimp only [g, g0, Equiv.coe_addRight]
        have h1 : k + n0 - n0 = k := by ring
        rw [h1]
        by_cases hk : k = 0
        · subst hk; simp
        · have hk' : k + n0 ≠ n0 := by omega
          rw [ite_eq_right_iff.mpr (fun x => absurd x hk'), ite_eq_right_iff.mpr (fun x => absurd x hk)]
      rw [hshift, tsum_int_split hsum_g0]
      have h0 : g0 0 = 0 := by dsimp only [g0]; simp
      have h1 : (∑' k : ℕ, g0 ((k + 1 : ℕ) : ℤ)) = Real.exp (-r) / (1 - Real.exp (-gap)) := by
        have hrew : ∀ k : ℕ, g0 ((k + 1 : ℕ) : ℤ) = Real.exp (-r) * (Real.exp (-gap)) ^ k := by
          intro k; dsimp only [g0]
          have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]; rfl
        simp_rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt]; ring
      have h2 : (∑' k : ℕ, g0 (-((k + 1 : ℕ) : ℤ))) = Real.exp (-r) / (1 - Real.exp (-gap)) := by
        have hrew : ∀ k : ℕ, g0 (-((k + 1 : ℕ) : ℤ)) = Real.exp (-r) * (Real.exp (-gap)) ^ k := by
          intro k; dsimp only [g0]
          have hk : -((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]; rfl
        simp_rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt]; ring
      rw [h0, h1, h2]; ring
    have hnonneg : ∀ n : ℤ, 0 ≤ (if n ∈ s then (0 : ℝ) else
        Real.exp (a * ((n - n0).natAbs : ℝ)) * (villainMode β n γ / villainMode β n0 γ) ^ P) := by
      intro n; split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (div_nonneg (villainMode_pos hβ n γ).le (villainMode_pos hβ n0 γ).le) P)
    have hsum_lhs : Summable (fun n : ℤ => if n ∈ s then (0 : ℝ) else
        Real.exp (a * ((n - n0).natAbs : ℝ)) * (villainMode β n γ / villainMode β n0 γ) ^ P) :=
      Summable.of_nonneg_of_le hnonneg hle hsum_g
    refine ⟨tsum_nonneg hnonneg, ?_⟩
    rw [← htsum_g]; exact hsum_lhs.tsum_le_tsum hle hsum_g
  refine squeeze_zero' (eventually_atTop.mpr ⟨P0, fun P hP => (hdom P hP).1⟩)
    (eventually_atTop.mpr ⟨P0, fun P hP => (hdom P hP).2⟩) ?_
  have hexp : Tendsto (fun P : ℕ => Real.exp (-(((P : ℝ) - (P0 : ℝ) + 1) * gap))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun P : ℕ => ((P : ℝ) - (P0 : ℝ) + 1) * gap) atTop atTop :=
      Tendsto.atTop_mul_const hgap
        ((tendsto_atTop_add_const_right atTop (1 : ℝ)
          (tendsto_atTop_add_const_right atTop (-(P0 : ℝ)) tendsto_natCast_atTop_atTop)).congr
          fun P => by ring)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  simpa using (hexp.div_const (1 - Real.exp (-gap))).const_mul 2

lemma tendsto_add_const_left_nat (P1 : ℕ) :
    Tendsto (fun P2 : ℕ => P1 + P2) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩

/-- Unified dominant-mode extraction for dual sums `∑' n, w n * (villainMode β n γ)^P / (villainMode β n0 γ)^P`
(`β > 0`): given a linear-in-`|n - n0|` gap outside finite `s` and exponential growth bound
`‖w n‖ ≤ M * exp(a * |n - n0|)`, the normalized dual sum minus its finite `s`-part tends to `0`. -/
lemma tendsto_dual_weighted_sum_div_of_gap {β : ℝ} (hβ : 0 < β) (γ : ℝ) (n0 : ℤ) (s : Finset ℤ)
    {w : ℤ → ℂ} {M a gap : ℝ} (_hM : 0 ≤ M) (hgap : 0 < gap)
    (hw : ∀ n : ℤ, ‖w n‖ ≤ M * Real.exp (a * ((n - n0).natAbs : ℝ)))
    (hbound : ∀ n : ℤ, n ∉ s →
      1 ≤ (n - n0).natAbs ∧
      ((n - n0).natAbs : ℝ) * gap ≤
        (((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2) / (2 * β)) :
    Tendsto (fun P : ℕ =>
      (∑' n : ℤ, w n * ((villainMode β n γ) ^ P : ℂ)) / ((villainMode β n0 γ) ^ P : ℂ) -
        ∑ n ∈ s, w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have htail := tendsto_dual_tail_zero hβ γ n0 s a hgap hbound
  have hratio_eq : ∀ P : ℕ, ∀ n : ℤ,
      (villainMode β n γ / villainMode β n0 γ) ^ P =
        Real.exp (-((P : ℝ) / (2 * β)) *
          (((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2)) := by
    intro P n; unfold villainMode
    have hpre : (1 / Real.sqrt (2 * Real.pi * β)) ≠ 0 :=
      (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).ne'
    rw [mul_div_mul_left _ _ hpre, ← Real.exp_sub, ← Real.exp_natCast_mul]
    congr 1; ring
  obtain ⟨P0, hP0⟩ := exists_nat_gt ((|a| + gap) / gap)
  have hP0_mul : |a| + gap < (P0 : ℝ) * gap := (div_lt_iff₀ hgap).mp hP0
  have hgeom_lt : Real.exp (-gap) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hts_all : ∀ P : ℕ, max P0 1 ≤ P →
      Summable (fun n : ℤ => if n ∈ s then (0 : ℝ) else
        Real.exp (a * ((n - n0).natAbs : ℝ)) * (villainMode β n γ / villainMode β n0 γ) ^ P) := by
    intro P hP
    have hP0_le : (P0 : ℝ) ≤ (P : ℝ) := by exact_mod_cast le_trans (le_max_left P0 1) hP
    have hPpos : (0 : ℝ) < P := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right P0 1) hP)
    let r : ℝ := ((P : ℝ) - (P0 : ℝ) + 1) * gap
    let g : ℤ → ℝ := fun n =>
      if n = n0 then 0 else Real.exp (-r) * (Real.exp (-gap)) ^ ((n - n0).natAbs - 1)
    let g0 : ℤ → ℝ := fun k =>
      if k = 0 then 0 else Real.exp (-r) * (Real.exp (-gap)) ^ (k.natAbs - 1)
    have hsum_g0 : Summable g0 := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hpos : Summable (fun k : ℕ => g0 (k : ℤ)) := by
        rw [← summable_nat_add_iff 1]
        refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt).mul_left
          (Real.exp (-r))).congr fun k => ?_
        dsimp only [g0]
        have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]; rfl
      refine ⟨hpos, hpos.congr fun k => ?_⟩; dsimp only [g0]; simp
    have hsum_g : Summable g := by
      have hcomp := (Equiv.addRight (-n0)).summable_iff.mpr hsum_g0
      refine hcomp.congr fun n => ?_
      dsimp only [g, g0, Function.comp_def, Equiv.coe_addRight]
      have hsub : n + -n0 = n - n0 := by ring
      rw [hsub]
      by_cases h : n = n0
      · subst h; simp
      · have h' : n - n0 ≠ 0 := sub_ne_zero.mpr h
        rw [ite_eq_right_iff.mpr (fun x => absurd x h'), ite_eq_right_iff.mpr (fun x => absurd x h)]
    refine Summable.of_nonneg_of_le (fun n => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (div_nonneg (villainMode_pos hβ n γ).le (villainMode_pos hβ n0 γ).le) P))
      (fun n => ?_) hsum_g
    dsimp only [g]
    by_cases hns : n ∈ s
    · rw [ite_eq_left_iff.mpr (fun h => absurd hns h)]; split_ifs <;> positivity
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hns)]
      obtain ⟨hn1, hbd⟩ := hbound n hns
      have hne : n ≠ n0 := by intro heq; subst heq; simp at hn1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hratio_eq,
        ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : (P : ℝ) * (((n - n0).natAbs : ℝ) * gap) ≤
          (P : ℝ) * ((((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2) / (2 * β)) :=
        mul_le_mul_of_nonneg_left hbd hPpos.le
      have hna1 : (1 : ℝ) ≤ ((n - n0).natAbs : ℝ) := by exact_mod_cast hn1
      have ha_le : a * ((n - n0).natAbs : ℝ) ≤ |a| * ((n - n0).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)
      have h2 : a * ((n - n0).natAbs : ℝ) - (P : ℝ) * (((n - n0).natAbs : ℝ) * gap) ≤
          -r + (((n - n0).natAbs - 1 : ℕ) : ℝ) * (-gap) := by
        rw [Nat.cast_sub hn1, Nat.cast_one]
        dsimp only [r]
        have hgap_coeff : ((P : ℝ) - (P0 : ℝ) + 1) * gap ≤ (P : ℝ) * gap - |a| := by linarith
        have hnonneg : 0 ≤ (((n - n0).natAbs : ℝ) - 1) * ((P : ℝ) - (P0 : ℝ)) * gap :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) hgap.le
        nlinarith
      have h3 : -((P : ℝ) / (2 * β)) *
          (((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2) =
          -((P : ℝ) * ((((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2) / (2 * β))) := by
        ring
      linarith
  have hnorm : ∀ᶠ P : ℕ in atTop,
      ‖(∑' n : ℤ, w n * ((villainMode β n γ) ^ P : ℂ)) / ((villainMode β n0 γ) ^ P : ℂ) -
        ∑ n ∈ s, w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ)‖ ≤
      M * (∑' n : ℤ, if n ∈ s then (0 : ℝ) else
        Real.exp (a * ((n - n0).natAbs : ℝ)) * (villainMode β n γ / villainMode β n0 γ) ^ P) := by
    filter_upwards [eventually_ge_atTop (max P0 1)] with P hP
    have hts := hts_all P hP
    have hbound_n : ∀ n : ℤ,
        ‖if n ∈ s then (0 : ℂ) else w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ)‖ ≤
          M * (if n ∈ s then (0 : ℝ) else
            Real.exp (a * ((n - n0).natAbs : ℝ)) * (villainMode β n γ / villainMode β n0 γ) ^ P) := by
      intro n; split_ifs
      · simp
      · rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (div_nonneg (villainMode_pos hβ n γ).le (villainMode_pos hβ n0 γ).le) P)]
        calc ‖w n‖ * (villainMode β n γ / villainMode β n0 γ) ^ P
            ≤ (M * Real.exp (a * ((n - n0).natAbs : ℝ))) * (villainMode β n γ / villainMode β n0 γ) ^ P :=
              mul_le_mul_of_nonneg_right (hw n) (pow_nonneg (div_nonneg (villainMode_pos hβ n γ).le (villainMode_pos hβ n0 γ).le) P)
          _ = _ := by ring
    have hsum_tail_norm : Summable (fun n : ℤ => ‖if n ∈ s then (0 : ℂ) else
        w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound_n (hts.mul_left M)
    have hsum_tail_C : Summable (fun n : ℤ => if n ∈ s then (0 : ℂ) else
        w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ)) :=
      hsum_tail_norm.of_norm
    have hsum_fin : Summable (fun n : ℤ =>
        if n ∈ s then w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ) else 0) :=
      summable_of_ne_finset_zero (s := s) (fun n hn => by simp [hn])
    have hsum_norm : Summable (fun n : ℤ =>
        w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ)) := by
      refine (hsum_fin.add hsum_tail_C).congr fun n => ?_; split_ifs <;> simp
    have hdiv_sum : (∑' n : ℤ, w n * ((villainMode β n γ) ^ P : ℂ)) / ((villainMode β n0 γ) ^ P : ℂ) =
        ∑' n : ℤ, w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ) := by
      rw [← tsum_div_const]
      refine tsum_congr fun n => ?_; push_cast [div_pow]; ring
    rw [hdiv_sum]
    have hsplit : (∑' n : ℤ, w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ)) -
        (∑ n ∈ s, w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ)) =
        ∑' n : ℤ, if n ∈ s then (0 : ℂ) else
          w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ) := by
      have hfin_eq : (∑ n ∈ s, w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ)) =
          ∑' n : ℤ, if n ∈ s then w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ) else 0 := by
        rw [tsum_eq_sum (s := s) (fun n hn => by simp [hn])]
        refine Finset.sum_congr rfl fun n hn => by simp [hn]
      rw [hfin_eq, ← hsum_norm.tsum_sub hsum_fin]
      refine tsum_congr fun n => ?_; split_ifs <;> simp
    rw [hsplit]
    calc ‖∑' n : ℤ, if n ∈ s then (0 : ℂ) else
            w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ)‖
        ≤ ∑' n : ℤ, ‖if n ∈ s then (0 : ℂ) else
            w n * (((villainMode β n γ / villainMode β n0 γ) ^ P : ℝ) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hsum_tail_norm
      _ ≤ ∑' n : ℤ, M * (if n ∈ s then (0 : ℝ) else
            Real.exp (a * ((n - n0).natAbs : ℝ)) * (villainMode β n γ / villainMode β n0 γ) ^ P) :=
          hsum_tail_norm.tsum_le_tsum hbound_n (hts.mul_left M)
      _ = M * ∑' n : ℤ, if n ∈ s then (0 : ℝ) else
            Real.exp (a * ((n - n0).natAbs : ℝ)) * (villainMode β n γ / villainMode β n0 γ) ^ P :=
          tsum_mul_left
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hnorm ?_
  simpa [mul_zero] using htail.const_mul M

/-- Linear gap bound for `γ ∈ (-π, π)` around unique ground mode `n0 = 0` (`β > 0`). -/
lemma mode_gap_of_mem_Ioo {β γ : ℝ} (hβ : 0 < β) (_hlo : -Real.pi < γ) (_hhi : γ < Real.pi) :
    ∀ n : ℤ, n ∉ ({0} : Finset ℤ) →
      1 ≤ (n - 0).natAbs ∧
      ((n - 0).natAbs : ℝ) * ((1 - |γ| / Real.pi) / (2 * β)) ≤
        (((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((0 : ℝ) - γ / (2 * Real.pi)) ^ 2) / (2 * β) := by
  intro n hn
  have hne : n ≠ 0 := by simpa using hn
  have hna1 : 1 ≤ (n - 0).natAbs := by simp; omega
  refine ⟨hna1, ?_⟩
  have hna_eq : ((n - 0).natAbs : ℝ) = |(n : ℝ)| := by simp
  rw [hna_eq]
  have habs_ge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  have h2β : 0 < 2 * β := by positivity
  rw [mul_div_assoc', div_le_div_iff_of_pos_right h2β]
  have hdiff : ((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((0 : ℝ) - γ / (2 * Real.pi)) ^ 2 =
      (n : ℝ) ^ 2 - (n : ℝ) * (γ / Real.pi) := by ring
  rw [hdiff]
  have hsq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
  have hprod : (n : ℝ) * (γ / Real.pi) ≤ |(n : ℝ)| * (|γ| / Real.pi) := by
    calc (n : ℝ) * (γ / Real.pi) ≤ |(n : ℝ) * (γ / Real.pi)| := le_abs_self _
      _ = |(n : ℝ)| * |γ / Real.pi| := abs_mul _ _
      _ = |(n : ℝ)| * (|γ| / Real.pi) := by rw [abs_div, abs_of_pos Real.pi_pos]
  nlinarith

/-- Linear gap bound at degenerate `γ = π` outside `{0, 1}` (`β > 0`). -/
lemma mode_gap_at_pi {β : ℝ} (hβ : 0 < β) :
    ∀ n : ℤ, n ∉ ({0, 1} : Finset ℤ) →
      1 ≤ (n - 0).natAbs ∧
      ((n - 0).natAbs : ℝ) * (1 / (2 * β)) ≤
        (((n : ℝ) - Real.pi / (2 * Real.pi)) ^ 2 - ((0 : ℝ) - Real.pi / (2 * Real.pi)) ^ 2) / (2 * β) := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨hn0, hn1⟩ := hn
  have hna1 : 1 ≤ (n - 0).natAbs := by simp; omega
  refine ⟨hna1, ?_⟩
  have hna_eq : ((n - 0).natAbs : ℝ) = |(n : ℝ)| := by simp
  rw [hna_eq]
  have h2β : 0 < 2 * β := by positivity
  rw [mul_div_assoc', div_le_div_iff_of_pos_right h2β]
  have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  rw [hhalf]
  have hdiff : ((n : ℝ) - 1 / 2) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := by ring
  rw [hdiff]
  rcases lt_or_gt_of_ne hn0 with hlt | hgt
  · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    rw [abs_of_neg (by linarith)]; nlinarith
  · have hge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    rw [abs_of_pos (by linarith)]; nlinarith

/-- **Order 1, Step 2 (`P2 → ∞`, non-degenerate `γ ∈ (-π, π)`, `1 ≤ P1, β > 0`):**
`EWindowFull P1 P2 β γ (expObs c) → exp(T(c)/(2β) + I (γ/(2πβ)) S(c)) = windowOpenExp P1 β γ (expObs c)`,
retaining full `γ`-dependence. -/
theorem tendsto_EWindowFull_atTop_P2_expObs {P1 : ℕ} (hP1 : 1 ≤ P1) {β γ : ℝ} (hβ : 0 < β)
    (hlo : -Real.pi < γ) (hhi : γ < Real.pi) (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => EWindowFull P1 P2 β γ (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β γ (expObs c))) := by
  have hgap : 0 < (1 - |γ| / Real.pi) / (2 * β) := by
    have habs : |γ| < Real.pi := abs_lt.mpr ⟨hlo, hhi⟩
    have h1 : |γ| / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr habs
    exact div_pos (by linarith) (by positivity)
  let w : ℤ → ℂ := fun n =>
    Complex.exp (cSqSum c / (2 * (β : ℂ)) -
      Complex.I * (cSum c / (β : ℂ)) * (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ))
  let M : ℝ := ‖Complex.exp (cSqSum c / (2 * (β : ℂ)) +
      Complex.I * (cSum c / (β : ℂ)) * ((γ / (2 * Real.pi) : ℝ) : ℂ))‖
  let a : ℝ := |(Complex.I * (cSum c / (β : ℂ))).re|
  have hw : ∀ n : ℤ, ‖w n‖ ≤ M * Real.exp (a * ((n - 0).natAbs : ℝ)) := by
    intro n; dsimp only [w, M, a]
    have hsplit : cSqSum c / (2 * (β : ℂ)) -
        Complex.I * (cSum c / (β : ℂ)) * (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ) =
        (cSqSum c / (2 * (β : ℂ)) + Complex.I * (cSum c / (β : ℂ)) * ((γ / (2 * Real.pi) : ℝ) : ℂ)) +
        (-(Complex.I * (cSum c / (β : ℂ))) * (n : ℂ)) := by push_cast; ring
    rw [hsplit, Complex.exp_add, norm_mul,
      Complex.norm_exp (-(Complex.I * (cSum c / (β : ℂ))) * (n : ℂ))]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hna : ((n - 0).natAbs : ℝ) = |(n : ℝ)| := by simp
    rw [hna]
    have hre_eq : (-(Complex.I * (cSum c / (β : ℂ))) * (n : ℂ)).re =
        -(Complex.I * (cSum c / (β : ℂ))).re * (n : ℝ) := by
      simp [Complex.mul_re]
    rw [hre_eq]
    calc -(Complex.I * (cSum c / (β : ℂ))).re * (n : ℝ)
        ≤ |-(Complex.I * (cSum c / (β : ℂ))).re * (n : ℝ)| := le_abs_self _
      _ = |(Complex.I * (cSum c / (β : ℂ))).re| * |(n : ℝ)| := by rw [abs_mul, abs_neg]
  have hnum_P := tendsto_dual_weighted_sum_div_of_gap hβ γ 0 {0} (norm_nonneg _) hgap hw
    (mode_gap_of_mem_Ioo hβ hlo hhi)
  have hnum_shift : Tendsto (fun P2 : ℕ =>
      (∑' n : ℤ, w n * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ))
      atTop (𝓝 (w 0)) := by
    have hcomp := hnum_P.comp (tendsto_add_const_left_nat P1)
    have hrew : ∀ P2 : ℕ,
        ((∑' n : ℤ, w n * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ) -
          ∑ n ∈ ({0} : Finset ℤ), w n * (((villainMode β n γ / villainMode β 0 γ) ^ (P1 + P2) : ℝ) : ℂ)) =
        (∑' n : ℤ, w n * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ) - w 0 := by
      intro P2
      rw [Finset.sum_singleton, div_self (villainMode_pos hβ 0 γ).ne', one_pow, Complex.ofReal_one, mul_one]
    have hsub : Tendsto (fun P2 : ℕ =>
        (∑' n : ℤ, w n * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ) - w 0)
        atTop (𝓝 0) := hcomp.congr hrew
    simpa using hsub.add_const (w 0)
  have hden_P := tendsto_dual_weighted_sum_div_of_gap hβ γ 0 {0} (w := fun _ => (1 : ℂ))
    (M := 1) (a := 0) zero_le_one hgap (fun _ => by simp) (mode_gap_of_mem_Ioo hβ hlo hhi)
  have hden_shift : Tendsto (fun P2 : ℕ =>
      (∑' n : ℤ, (1 : ℂ) * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ))
      atTop (𝓝 1) := by
    have hcomp := hden_P.comp (tendsto_add_const_left_nat P1)
    have hsub : Tendsto (fun P2 : ℕ =>
        (∑' n : ℤ, (1 : ℂ) * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ) - 1)
        atTop (𝓝 0) :=
      hcomp.congr fun P2 => by
        dsimp only [Function.comp_def]
        rw [Finset.sum_singleton, div_self (villainMode_pos hβ 0 γ).ne', one_pow, Complex.ofReal_one, mul_one]
    simpa using hsub.add_const 1
  have hrew_E : ∀ᶠ P2 : ℕ in atTop,
      EWindowFull P1 P2 β γ (expObs c) =
        ((∑' n : ℤ, w n * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ)) /
        ((∑' n : ℤ, (1 : ℂ) * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ)) := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    unfold EWindowFull
    rw [ZWindowFull_expObs_eq_dual hP1 hP2 hβ γ c, ZWindowFull_one_eq_ZVillainPer hP1 hP2 hβ γ]
    have hlam_ne : ((villainMode β 0 γ) ^ (P1 + P2) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (villainMode_pos hβ 0 γ) (P1 + P2)).ne'
    rw [div_div_div_cancel_right₀ hlam_ne]
    congr 1
    · refine tsum_congr fun n => ?_; dsimp only [w]; ring
    · unfold ZVillainPer; rw [Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_; simp
  rw [tendsto_congr' hrew_E]
  have hdiv := hnum_shift.div hden_shift one_ne_zero
  have hlim : w 0 / 1 = windowOpenExp P1 β γ (expObs c) := by
    rw [div_one, windowOpenExp_expObs P1 hβ γ c]
    dsimp only [w]; congr 1; push_cast; ring
  rwa [hlim] at hdiv

/-- **Order 1, Step 2 at degenerate `γ = π` (`1 ≤ P1, β > 0`):**
`EWindowFull P1 P2 β π (expObs c) → exp(T(c)/(2β)) * cos(S(c)/(2β))` (symmetric average of `γ = ±π`). -/
theorem tendsto_EWindowFull_atTop_P2_expObs_pi {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => EWindowFull P1 P2 β Real.pi (expObs c)) atTop
      (𝓝 (Complex.exp (cSqSum c / (2 * (β : ℂ))) * Complex.cos (cSum c / (2 * (β : ℂ))))) := by
  have hgap : 0 < 1 / (2 * β) := by positivity
  have hmode01 : villainMode β 1 Real.pi = villainMode β 0 Real.pi := by
    unfold villainMode
    congr 2; congr 1
    have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    rw [hhalf]; norm_num
  let w : ℤ → ℂ := fun n =>
    Complex.exp (cSqSum c / (2 * (β : ℂ)) -
      Complex.I * (cSum c / (β : ℂ)) * (((n : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ))
  let M : ℝ := ‖Complex.exp (cSqSum c / (2 * (β : ℂ)) +
      Complex.I * (cSum c / (β : ℂ)) * ((Real.pi / (2 * Real.pi) : ℝ) : ℂ))‖
  let a : ℝ := |(Complex.I * (cSum c / (β : ℂ))).re|
  have hw : ∀ n : ℤ, ‖w n‖ ≤ M * Real.exp (a * ((n - 0).natAbs : ℝ)) := by
    intro n; dsimp only [w, M, a]
    have hsplit : cSqSum c / (2 * (β : ℂ)) -
        Complex.I * (cSum c / (β : ℂ)) * (((n : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ) =
        (cSqSum c / (2 * (β : ℂ)) + Complex.I * (cSum c / (β : ℂ)) * ((Real.pi / (2 * Real.pi) : ℝ) : ℂ)) +
        (-(Complex.I * (cSum c / (β : ℂ))) * (n : ℂ)) := by push_cast; ring
    rw [hsplit, Complex.exp_add, norm_mul,
      Complex.norm_exp (-(Complex.I * (cSum c / (β : ℂ))) * (n : ℂ))]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hna : ((n - 0).natAbs : ℝ) = |(n : ℝ)| := by simp
    rw [hna]
    have hre_eq : (-(Complex.I * (cSum c / (β : ℂ))) * (n : ℂ)).re =
        -(Complex.I * (cSum c / (β : ℂ))).re * (n : ℝ) := by
      simp [Complex.mul_re]
    rw [hre_eq]
    calc -(Complex.I * (cSum c / (β : ℂ))).re * (n : ℝ)
        ≤ |-(Complex.I * (cSum c / (β : ℂ))).re * (n : ℝ)| := le_abs_self _
      _ = |(Complex.I * (cSum c / (β : ℂ))).re| * |(n : ℝ)| := by rw [abs_mul, abs_neg]
  have hnum_P := tendsto_dual_weighted_sum_div_of_gap hβ Real.pi 0 {0, 1} (norm_nonneg _) hgap hw
    (mode_gap_at_pi hβ)
  have hnum_shift : Tendsto (fun P2 : ℕ =>
      (∑' n : ℤ, w n * ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ)) /
        ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ))
      atTop (𝓝 (w 0 + w 1)) := by
    have hcomp := hnum_P.comp (tendsto_add_const_left_nat P1)
    have hsub : Tendsto (fun P2 : ℕ =>
        (∑' n : ℤ, w n * ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ)) /
          ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ) - (w 0 + w 1))
        atTop (𝓝 0) :=
      hcomp.congr fun P2 => by
        dsimp only [Function.comp_def]
        rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), hmode01,
          div_self (villainMode_pos hβ 0 Real.pi).ne', one_pow, Complex.ofReal_one, mul_one, mul_one]
    simpa using hsub.add_const (w 0 + w 1)
  have hden_P := tendsto_dual_weighted_sum_div_of_gap hβ Real.pi 0 {0, 1} (w := fun _ => (1 : ℂ))
    (M := 1) (a := 0) zero_le_one hgap (fun _ => by simp) (mode_gap_at_pi hβ)
  have hden_shift : Tendsto (fun P2 : ℕ =>
      (∑' n : ℤ, (1 : ℂ) * ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ)) /
        ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ))
      atTop (𝓝 2) := by
    have hcomp := hden_P.comp (tendsto_add_const_left_nat P1)
    have hsub : Tendsto (fun P2 : ℕ =>
        (∑' n : ℤ, (1 : ℂ) * ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ)) /
          ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ) - 2)
        atTop (𝓝 0) :=
      hcomp.congr fun P2 => by
        dsimp only [Function.comp_def]
        rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), hmode01,
          div_self (villainMode_pos hβ 0 Real.pi).ne', one_pow, Complex.ofReal_one, mul_one,
          show (1 : ℂ) + 1 = 2 by norm_num]
    simpa using hsub.add_const 2
  have hrew_E : ∀ᶠ P2 : ℕ in atTop,
      EWindowFull P1 P2 β Real.pi (expObs c) =
        ((∑' n : ℤ, w n * ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ)) /
          ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ)) /
        ((∑' n : ℤ, (1 : ℂ) * ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ)) /
          ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ)) := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    unfold EWindowFull
    rw [ZWindowFull_expObs_eq_dual hP1 hP2 hβ Real.pi c, ZWindowFull_one_eq_ZVillainPer hP1 hP2 hβ Real.pi]
    have hlam_ne : ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (villainMode_pos hβ 0 Real.pi) (P1 + P2)).ne'
    rw [div_div_div_cancel_right₀ hlam_ne]
    congr 1
    · refine tsum_congr fun n => ?_; dsimp only [w]; ring
    · unfold ZVillainPer; rw [Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_; simp
  rw [tendsto_congr' hrew_E]
  have hdiv := hnum_shift.div hden_shift (by norm_num : (2 : ℂ) ≠ 0)
  have hlim : (w 0 + w 1) / 2 =
      Complex.exp (cSqSum c / (2 * (β : ℂ))) * Complex.cos (cSum c / (2 * (β : ℂ))) := by
    dsimp only [w]
    have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    rw [hhalf]
    have hw0 : Complex.exp (cSqSum c / (2 * (β : ℂ)) -
        Complex.I * (cSum c / (β : ℂ)) * (((((0 : ℤ) : ℝ) - 1 / 2 : ℝ) : ℂ))) =
        Complex.exp (cSqSum c / (2 * (β : ℂ))) * Complex.exp ((cSum c / (2 * (β : ℂ))) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hw1 : Complex.exp (cSqSum c / (2 * (β : ℂ)) -
        Complex.I * (cSum c / (β : ℂ)) * (((((1 : ℤ) : ℝ) - 1 / 2 : ℝ) : ℂ))) =
        Complex.exp (cSqSum c / (2 * (β : ℂ))) * Complex.exp (-(cSum c / (2 * (β : ℂ))) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hw0, hw1, Complex.cos]; ring
  rwa [hlim] at hdiv

/-- Order-1 large-exterior limit for a Wilson loop (`1 ≤ P1, A ≤ P1, β > 0, γ ∈ (-π, π)`):
`EWindowFull P1 P2 β γ (wilsonLoopObs P1 A k) → exp(-A k² / (2 β) - A k γ / (2 π β))`. -/
theorem tendsto_EWindowFull_wilsonLoop {P1 A : ℕ} (hP1 : 1 ≤ P1) (hA : A ≤ P1)
    {β γ : ℝ} (hβ : 0 < β) (hlo : -Real.pi < γ) (hhi : γ < Real.pi) (k : ℤ) :
    Tendsto (fun P2 : ℕ => EWindowFull P1 P2 β γ (wilsonLoopObs P1 A k)) atTop
      (𝓝 (Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ)) -
        ((A : ℂ) * (k : ℂ) * (γ : ℂ)) / (2 * (Real.pi : ℂ) * (β : ℂ))))) := by
  have h := tendsto_EWindowFull_atTop_P2_expObs hP1 hβ hlo hhi (wilsonLoopCoupling P1 A k)
  rw [windowOpenExp_expObs P1 hβ γ, cSqSum_wilsonLoop hA k, cSum_wilsonLoop hA k] at h
  have hlim : Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ)) +
      Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) * (Complex.I * (A : ℂ) * (k : ℂ))) =
      Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ)) -
        ((A : ℂ) * (k : ℂ) * (γ : ℂ)) / (2 * (Real.pi : ℂ) * (β : ℂ))) := by
    congr 1
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hβC, hpiC]
    linear_combination (A : ℂ) * (k : ℂ) * (γ : ℂ) * hI2
  rwa [hlim] at h

/-- Order-1 large-exterior limit for a real cosine Wilson loop (`1 ≤ P1, A ≤ P1, β > 0, γ ∈ (-π, π)`):
`EWindowFull P1 P2 β γ (cosLoopObs P1 A k) → exp(-A k² / (2 β)) * cosh(A k γ / (2 π β))`. -/
theorem tendsto_EWindowFull_cosLoop {P1 A : ℕ} (hP1 : 1 ≤ P1) (hA : A ≤ P1)
    {β γ : ℝ} (hβ : 0 < β) (hlo : -Real.pi < γ) (hhi : γ < Real.pi) (k : ℤ) :
    Tendsto (fun P2 : ℕ => EWindowFull P1 P2 β γ (cosLoopObs P1 A k)) atTop
      (𝓝 (Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ))) *
        Complex.cosh (((A : ℂ) * (k : ℂ) * (γ : ℂ)) / (2 * (Real.pi : ℂ) * (β : ℂ))))) := by
  have hrew : ∀ᶠ P2 : ℕ in atTop,
      EWindowFull P1 P2 β γ (cosLoopObs P1 A k) =
        (EWindowFull P1 P2 β γ (wilsonLoopObs P1 A k) + EWindowFull P1 P2 β γ (wilsonLoopObs P1 A (-k))) / 2 := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    unfold EWindowFull ZWindowFull cosLoopObs wilsonLoopObs
    have hsum1 := summable_ZWindowSector_expObs hP1 hP2 hβ γ (wilsonLoopCoupling P1 A k)
    have hsum2 := summable_ZWindowSector_expObs hP1 hP2 hβ γ (wilsonLoopCoupling P1 A (-k))
    have hnum : (∑' q : ℤ, Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
        windowSectorInt P1 P2 β q (fun x => (expObs (wilsonLoopCoupling P1 A k) x +
          expObs (wilsonLoopCoupling P1 A (-k)) x) / 2)) =
        ((∑' q : ℤ, Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            windowSectorInt P1 P2 β q (expObs (wilsonLoopCoupling P1 A k))) +
         (∑' q : ℤ, Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            windowSectorInt P1 P2 β q (expObs (wilsonLoopCoupling P1 A (-k))))) / 2 := by
      rw [← hsum1.tsum_add hsum2, ← tsum_div_const]
      refine tsum_congr fun q => ?_
      rw [windowSectorInt_expObs_add_div_two hP1 hP2 hβ q]; ring
    rw [hnum]; ring
  rw [tendsto_congr' hrew]
  have h1 := tendsto_EWindowFull_wilsonLoop hP1 hA hβ hlo hhi k
  have h2 := tendsto_EWindowFull_wilsonLoop hP1 hA hβ hlo hhi (-k)
  have havg := (h1.add h2).div_const 2
  have hlim : (Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ)) -
        ((A : ℂ) * (k : ℂ) * (γ : ℂ)) / (2 * (Real.pi : ℂ) * (β : ℂ))) +
      Complex.exp (-((A : ℂ) * ((-k : ℤ) : ℂ) ^ 2) / (2 * (β : ℂ)) -
        ((A : ℂ) * ((-k : ℤ) : ℂ) * (γ : ℂ)) / (2 * (Real.pi : ℂ) * (β : ℂ)))) / 2 =
      Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ))) *
        Complex.cosh (((A : ℂ) * (k : ℂ) * (γ : ℂ)) / (2 * (Real.pi : ℂ) * (β : ℂ))) := by
    rw [Complex.cosh]
    have hex1 : Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ)) -
        ((A : ℂ) * (k : ℂ) * (γ : ℂ)) / (2 * (Real.pi : ℂ) * (β : ℂ))) =
        Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ))) *
          Complex.exp (-(((A : ℂ) * (k : ℂ) * (γ : ℂ)) / (2 * (Real.pi : ℂ) * (β : ℂ)))) := by
      rw [← Complex.exp_add]; apply congrArg Complex.exp; ring
    have hex2 : Complex.exp (-((A : ℂ) * ((-k : ℤ) : ℂ) ^ 2) / (2 * (β : ℂ)) -
        ((A : ℂ) * ((-k : ℤ) : ℂ) * (γ : ℂ)) / (2 * (Real.pi : ℂ) * (β : ℂ))) =
        Complex.exp (-((A : ℂ) * (k : ℂ) ^ 2) / (2 * (β : ℂ))) *
          Complex.exp (((A : ℂ) * (k : ℂ) * (γ : ℂ)) / (2 * (Real.pi : ℂ) * (β : ℂ))) := by
      rw [← Complex.exp_add]; apply congrArg Complex.exp; simp only [Int.cast_neg]; ring
    rw [hex1, hex2]; ring
  rwa [hlim] at havg

/-- Order-1 large-exterior limit for a unit Wilson loop at degenerate `γ = π` (`1 ≤ P1, A ≤ P1, β > 0`):
`EWindowFull P1 P2 β π (wilsonLoopObs P1 A 1) → (1 + exp(-A / β)) / 2`. -/
theorem tendsto_EWindowFull_wilsonLoop_pi {P1 A : ℕ} (hP1 : 1 ≤ P1) (hA : A ≤ P1)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun P2 : ℕ => EWindowFull P1 P2 β Real.pi (wilsonLoopObs P1 A 1)) atTop
      (𝓝 ((1 + Complex.exp (-(A : ℂ) / (β : ℂ))) / 2)) := by
  have h := tendsto_EWindowFull_atTop_P2_expObs_pi hP1 hβ (wilsonLoopCoupling P1 A 1)
  rw [cSqSum_wilsonLoop hA 1, cSum_wilsonLoop hA 1] at h
  have hlim : Complex.exp (-((A : ℂ) * ((1 : ℤ) : ℂ) ^ 2) / (2 * (β : ℂ))) *
      Complex.cos (Complex.I * (A : ℂ) * ((1 : ℤ) : ℂ) / (2 * (β : ℂ))) =
      (1 + Complex.exp (-(A : ℂ) / (β : ℂ))) / 2 := by
    rw [Complex.cos]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1 : Complex.exp (-((A : ℂ) * ((1 : ℤ) : ℂ) ^ 2) / (2 * (β : ℂ))) *
        Complex.exp (Complex.I * (A : ℂ) * ((1 : ℤ) : ℂ) / (2 * (β : ℂ)) * Complex.I) =
        Complex.exp (-(A : ℂ) / (β : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      push_cast; field_simp [hβC]
      linear_combination (A : ℂ) * hI2
    have h2 : Complex.exp (-((A : ℂ) * ((1 : ℤ) : ℂ) ^ 2) / (2 * (β : ℂ))) *
        Complex.exp (-(Complex.I * (A : ℂ) * ((1 : ℤ) : ℂ) / (2 * (β : ℂ))) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      push_cast; field_simp [hβC]
      linear_combination -(A : ℂ) * hI2
    calc Complex.exp (-((A : ℂ) * ((1 : ℤ) : ℂ) ^ 2) / (2 * (β : ℂ))) *
          ((Complex.exp (Complex.I * (A : ℂ) * ((1 : ℤ) : ℂ) / (2 * (β : ℂ)) * Complex.I) +
            Complex.exp (-(Complex.I * (A : ℂ) * ((1 : ℤ) : ℂ) / (2 * (β : ℂ))) * Complex.I)) / 2)
        = (Complex.exp (-((A : ℂ) * ((1 : ℤ) : ℂ) ^ 2) / (2 * (β : ℂ))) *
            Complex.exp (Complex.I * (A : ℂ) * ((1 : ℤ) : ℂ) / (2 * (β : ℂ)) * Complex.I) +
          Complex.exp (-((A : ℂ) * ((1 : ℤ) : ℂ) ^ 2) / (2 * (β : ℂ))) *
            Complex.exp (-(Complex.I * (A : ℂ) * ((1 : ℤ) : ℂ) / (2 * (β : ℂ))) * Complex.I)) / 2 := by ring
      _ = (Complex.exp (-(A : ℂ) / (β : ℂ)) + 1) / 2 := by rw [h1, h2]
      _ = (1 + Complex.exp (-(A : ℂ) / (β : ℂ))) / 2 := by ring
  rwa [hlim] at h

/-- Order-1 large-exterior limit for a local phase insertion (`1 ≤ P1, β > 0, γ ∈ (-π, π)`):
`EWindowFull P1 P2 β γ (localPhaseObs P1 lam) → exp(-P1 * lam * (lam + 2 γ) / (8 π² β))`. -/
theorem tendsto_EWindowFull_localPhase {P1 : ℕ} (hP1 : 1 ≤ P1) {β γ : ℝ} (hβ : 0 < β)
    (hlo : -Real.pi < γ) (hhi : γ < Real.pi) (lam : ℝ) :
    Tendsto (fun P2 : ℕ => EWindowFull P1 P2 β γ (localPhaseObs P1 lam)) atTop
      (𝓝 (Complex.exp (-((P1 : ℂ) * (lam : ℂ) * ((lam : ℂ) + 2 * (γ : ℂ))) /
        (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))))) := by
  have h := tendsto_EWindowFull_atTop_P2_expObs hP1 hβ hlo hhi (localPhaseCoupling P1 lam)
  rw [windowOpenExp_expObs P1 hβ γ, cSqSum_localPhase P1 lam, cSum_localPhase P1 lam] at h
  have hlim : Complex.exp (-((P1 : ℂ) * ((lam : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) / (2 * (β : ℂ)) +
      Complex.I * ((γ : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) *
        (Complex.I * (P1 : ℂ) * ((lam : ℂ) / (2 * (Real.pi : ℂ))))) =
      Complex.exp (-((P1 : ℂ) * (lam : ℂ) * ((lam : ℂ) + 2 * (γ : ℂ))) /
        (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) := by
    congr 1
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hβC, hpiC]
    ring_nf; rw [Complex.I_sq]; ring
  rwa [hlim] at h

/-! ### Section 2.2: Order 2 (`P2 → ∞` First at Fixed Cutoff `N`, Then `N → ∞`) -/

/-- Complex `O(1/P)` expansion helper: `P * (exp(z / P) - 1) → z` as `P : ℕ → ∞` for any `z : ℂ`. -/
lemma tendsto_nat_mul_cexp_div_sub_one (z : ℂ) :
    Tendsto (fun P : ℕ => (P : ℂ) * (Complex.exp (z / (P : ℂ)) - 1)) atTop (𝓝 z) := by
  have hder : HasDerivAt (fun w : ℂ => Complex.exp (z * w)) z 0 := by
    have h1 : HasDerivAt (fun w : ℂ => z * w) z 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul z
    simpa [mul_zero, Complex.exp_zero] using h1.cexp
  have hslope := hder.tendsto_slope_zero
  have hinv : Tendsto (fun P : ℕ => ((1 : ℝ) / (P : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hR : Tendsto (fun P : ℕ => (1 : ℝ) / (P : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hR
      refine hC.congr fun P => ?_
      simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    · filter_upwards [eventually_ge_atTop 1] with P hP
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
      exact_mod_cast div_ne_zero one_ne_zero hP0
  have hcomp := hslope.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P hP
  simp only [Function.comp_def, smul_eq_mul, mul_zero, Complex.exp_zero, zero_add,
    Complex.ofReal_one, Complex.ofReal_natCast]
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
  field_simp [hPC]

/-- **Order 2 away from Dirichlet zeros (`1 ≤ P1, β > 0, dirichletKernel N γ ≠ 0`):**
`EWindowTrunc P1 P2 N β γ (expObs c) → exp(T(c)/(2β)) = windowOpenExp P1 β 0 (expObs c)`
as `P2 → ∞`, wiping out all `γ`-dependence. -/
theorem tendsto_EWindowTrunc_atTop_P2_of_dirichlet_ne_zero {P1 : ℕ} (hP1 : 1 ≤ P1) (N : ℕ)
    {β γ : ℝ} (hβ : 0 < β) (hD : dirichletKernel N γ ≠ 0) (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 N β γ (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) := by
  have hratio : ∀ q : ℤ,
      Tendsto (fun P2 : ℕ => (gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ))
        atTop (𝓝 1) := by
    intro q
    exact (tendsto_gVillainPer_ratio_one hβ q).comp (tendsto_add_const_left_nat P1)
  have hnum : Tendsto (fun P2 : ℕ =>
      ZWindowTrunc P1 P2 N β γ (expObs c) / (gVillainPer (P1 + P2) β 0 : ℂ)) atTop
      (𝓝 (dirichletKernel N γ * windowOpenExp P1 β 0 (expObs c))) := by
    have hrew : ∀ᶠ P2 : ℕ in atTop,
        ZWindowTrunc P1 P2 N β γ (expObs c) / (gVillainPer (P1 + P2) β 0 : ℂ) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) *
              E_fixedQ P1 P2 β q (expObs c) := by
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      unfold ZWindowTrunc
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [windowSectorInt_expObs hP1 hP2 hβ q c, E_fixedQ_expObs hP1 hP2 hβ q c]
      push_cast; ring
    rw [tendsto_congr' hrew]
    have hlim_sum : dirichletKernel N γ * windowOpenExp P1 β 0 (expObs c) =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (1 : ℂ) * windowOpenExp P1 β 0 (expObs c) := by
      unfold dirichletKernel; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hlim_sum]
    refine tendsto_finset_sum_complex _ fun q _ => ?_
    have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hratio q)).const_mul
      (Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)))
    exact h1.mul (tendsto_E_fixedQ_expObs hP1 hβ q c)
  have hden : Tendsto (fun P2 : ℕ =>
      ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ)) atTop
      (𝓝 (dirichletKernel N γ)) := by
    have hrew : ∀ᶠ P2 : ℕ in atTop,
        ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) := by
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      unfold ZWindowTrunc
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [windowSectorInt_one hP1 hP2 hβ q]; push_cast; ring
    rw [tendsto_congr' hrew]
    have hlim_sum : dirichletKernel N γ =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (1 : ℂ) := by
      unfold dirichletKernel; refine Finset.sum_congr rfl fun q _ => by ring
    rw [hlim_sum]
    refine tendsto_finset_sum_complex _ fun q _ => ?_
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hratio q)).const_mul _
  have hrew_E : ∀ᶠ P2 : ℕ in atTop,
      EWindowTrunc P1 P2 N β γ (expObs c) =
        (ZWindowTrunc P1 P2 N β γ (expObs c) / (gVillainPer (P1 + P2) β 0 : ℂ)) /
        (ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ)) := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hg0 : (gVillainPer (P1 + P2) β 0 : ℂ) ≠ 0 := by
      exact_mod_cast (gVillainPer_pos (by omega : 1 ≤ P1 + P2) hβ 0).ne'
    unfold EWindowTrunc
    rw [div_div_div_cancel_right₀ hg0]
  rw [tendsto_congr' hrew_E]
  have hdiv := hnum.div hden hD
  rwa [mul_div_cancel_left₀ _ hD] at hdiv

/-- **Explicit non-commutativity witness at `γ = π / 2` (`1 ≤ P1, β > 0`):**
for both the unit Wilson loop `A = 1, k = 1` and the local phase `lam = 1`, `dirichletKernel N (π/2) ≠ 0`
for every `N : ℕ`, so Order 1 and Order 2 both converge for all `N` yet yield strictly distinct values. -/
theorem window_order_of_limits_noncommute_pi_div_two {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ}
    (hβ : 0 < β) :
    (∀ N : ℕ, dirichletKernel N (Real.pi / 2) ≠ 0) ∧
    (Tendsto (fun P2 : ℕ => EWindowFull P1 P2 β (Real.pi / 2) (wilsonLoopObs P1 1 1)) atTop
        (𝓝 (Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)) - (1 : ℂ) / (4 * (β : ℂ))))) ∧
      (∀ N : ℕ, Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 N β (Real.pi / 2) (wilsonLoopObs P1 1 1))
        atTop (𝓝 (Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)))))) ∧
      Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)) - (1 : ℂ) / (4 * (β : ℂ))) ≠
        Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)))) ∧
    (Tendsto (fun P2 : ℕ => EWindowFull P1 P2 β (Real.pi / 2) (localPhaseObs P1 1)) atTop
        (𝓝 (Complex.exp (-((P1 : ℂ) * (1 + (Real.pi : ℂ))) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))))) ∧
      (∀ N : ℕ, Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 N β (Real.pi / 2) (localPhaseObs P1 1))
        atTop (𝓝 (Complex.exp (-(P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))))) ∧
      Complex.exp (-((P1 : ℂ) * (1 + (Real.pi : ℂ))) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) ≠
        Complex.exp (-(P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))) := by
  have hD_all : ∀ N : ℕ, dirichletKernel N (Real.pi / 2) ≠ 0 := by
    intro N h0
    have hsin := sin_mul_dirichletKernel N (Real.pi / 2)
    rw [h0, mul_zero] at hsin
    have hreal : Real.sin (((2 * (N : ℝ) + 1) * (Real.pi / 2)) / 2) = 0 := by
      have : ((Real.sin (((2 * (N : ℝ) + 1) * (Real.pi / 2)) / 2) : ℝ) : ℂ) = 0 := by
        convert hsin.symm using 2; ring
      exact Complex.ofReal_eq_zero.mp this
    rw [Real.sin_eq_zero_iff] at hreal
    obtain ⟨m, hm⟩ := hreal
    have hmul : (2 * (N : ℝ) + 1) * (Real.pi / 2) / 2 = ((2 * N + 1 : ℤ) : ℝ) / 4 * Real.pi := by
      push_cast; ring
    rw [hmul] at hm
    have hq : (m : ℝ) = ((2 * (N : ℤ) + 1 : ℤ) : ℝ) / 4 := mul_right_cancel₀ Real.pi_ne_zero hm
    have hint : (4 * m : ℤ) = 2 * (N : ℤ) + 1 := by
      have hR : 4 * (m : ℝ) = 2 * (N : ℝ) + 1 := by push_cast at hq; linarith
      have hR' : ((4 * m : ℤ) : ℝ) = ((2 * (N : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hR'
    omega
  have hlo : -Real.pi < Real.pi / 2 := by linarith [Real.pi_pos]
  have hhi : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨hD_all, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have h := tendsto_EWindowFull_wilsonLoop hP1 hP1 hβ hlo hhi 1
    have hlim : Complex.exp (-((1 : ℕ) * ((1 : ℤ) : ℂ) ^ 2) / (2 * (β : ℂ)) -
        ((1 : ℕ) * ((1 : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) / (2 * (Real.pi : ℂ) * (β : ℂ))) =
        Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)) - (1 : ℂ) / (4 * (β : ℂ))) := by
      congr 1; push_cast; field_simp [hβC, hpiC]; ring
    rwa [hlim] at h
  · intro N
    have h := tendsto_EWindowTrunc_atTop_P2_of_dirichlet_ne_zero hP1 N hβ (hD_all N) (wilsonLoopCoupling P1 1 1)
    rw [windowOpenExp_expObs P1 hβ 0, cSqSum_wilsonLoop hP1 1] at h
    simpa [wilsonLoopObs] using h
  · intro heq
    have hR : Real.exp (-(1 : ℝ) / (2 * β) - 1 / (4 * β)) = Real.exp (-(1 : ℝ) / (2 * β)) := by
      have h1 : Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)) - (1 : ℂ) / (4 * (β : ℂ))) =
          ((Real.exp (-(1 : ℝ) / (2 * β) - 1 / (4 * β)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
      have h2 : Complex.exp (-(1 : ℂ) / (2 * (β : ℂ))) = ((Real.exp (-(1 : ℝ) / (2 * β)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
      rw [h1, h2] at heq; exact Complex.ofReal_injective heq
    have hinj := Real.exp_injective hR
    have hpos : (0 : ℝ) < 1 / (4 * β) := by positivity
    linarith
  · have h := tendsto_EWindowFull_localPhase hP1 hβ hlo hhi 1
    have hlim : Complex.exp (-((P1 : ℂ) * ((1 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) + 2 * ((Real.pi / 2 : ℝ) : ℂ))) /
        (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) =
        Complex.exp (-((P1 : ℂ) * (1 + (Real.pi : ℂ))) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) := by
      congr 1; push_cast; ring
    rwa [hlim] at h
  · intro N
    have h := tendsto_EWindowTrunc_atTop_P2_of_dirichlet_ne_zero hP1 N hβ (hD_all N) (localPhaseCoupling P1 1)
    rw [windowOpenExp_expObs P1 hβ 0, cSqSum_localPhase P1 1] at h
    have hlim : Complex.exp (-((P1 : ℂ) * (((1 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) / (2 * (β : ℂ)) +
        Complex.I * (((0 : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) * cSum (localPhaseCoupling P1 1)) =
        Complex.exp (-(P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) := by
      congr 1; simp only [Complex.ofReal_zero, zero_div, mul_zero, zero_mul, add_zero, Complex.ofReal_one]
      field_simp [hβC, hpiC]; ring
    rwa [hlim] at h
  · intro heq
    have hR : Real.exp (-((P1 : ℝ) * (1 + Real.pi)) / (8 * Real.pi ^ 2 * β)) =
        Real.exp (-(P1 : ℝ) / (8 * Real.pi ^ 2 * β)) := by
      have h1 : Complex.exp (-((P1 : ℂ) * (1 + (Real.pi : ℂ))) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) =
          ((Real.exp (-((P1 : ℝ) * (1 + Real.pi)) / (8 * Real.pi ^ 2 * β)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
      have h2 : Complex.exp (-(P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) =
          ((Real.exp (-(P1 : ℝ) / (8 * Real.pi ^ 2 * β)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
      rw [h1, h2] at heq; exact Complex.ofReal_injective heq
    have hinj := Real.exp_injective hR
    have hP1pos : (0 : ℝ) < P1 := by exact_mod_cast (by omega : 0 < P1)
    have hpos : (0 : ℝ) < (P1 : ℝ) * Real.pi / (8 * Real.pi ^ 2 * β) := by positivity
    have hdiff : -((P1 : ℝ) * (1 + Real.pi)) / (8 * Real.pi ^ 2 * β) =
        -(P1 : ℝ) / (8 * Real.pi ^ 2 * β) - (P1 : ℝ) * Real.pi / (8 * Real.pi ^ 2 * β) := by ring
    linarith

/-- Leading `1/P` coefficient of `ZWindowTrunc / g_0` (as the `P2 → ∞` limit of
`P * ZWindowTrunc / g_0`, where `P = P1 + P2`) at a Dirichlet zero `D_N(γ) = 0` (`1 ≤ P1, β > 0`). -/
lemma tendsto_P_mul_ZWindowTrunc_at_root {P1 N : ℕ} (hP1 : 1 ≤ P1) {β γ : ℝ} (hβ : 0 < β)
    (hD : dirichletKernel N γ = 0) (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℂ) *
        (ZWindowTrunc P1 P2 N β γ (expObs c) / (gVillainPer (P1 + P2) β 0 : ℂ)))
      atTop
      (𝓝 (Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ +
          2 * (Real.pi : ℂ) * cSum c * dirichletMom1 N γ))) := by
  have hrew : ∀ᶠ P2 : ℕ in atTop,
      ((P1 + P2 : ℕ) : ℂ) * (ZWindowTrunc P1 P2 N β γ (expObs c) / (gVillainPer (P1 + P2) β 0 : ℂ)) =
        Complex.exp (cSqSum c / (2 * (β : ℂ))) *
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              (((P1 + P2 : ℕ) : ℂ) *
                (Complex.exp ((-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2) +
                    2 * (Real.pi : ℂ) * (q : ℂ) * cSum c - (cSum c) ^ 2 / (2 * (β : ℂ))) /
                  ((P1 + P2 : ℕ) : ℂ)) - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hsub : ZWindowTrunc P1 P2 N β γ (expObs c) / (gVillainPer (P1 + P2) β 0 : ℂ) =
        ZWindowTrunc P1 P2 N β γ (expObs c) / (gVillainPer (P1 + P2) β 0 : ℂ) -
          Complex.exp (cSqSum c / (2 * (β : ℂ))) * dirichletKernel N γ := by
      rw [hD, mul_zero, sub_zero]
    rw [hsub]
    unfold ZWindowTrunc dirichletKernel
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [windowSectorInt_expObs hP1 hP2 hβ q c]
    have hrat : (gVillainPer (P1 + P2) β q : ℂ) / (gVillainPer (P1 + P2) β 0 : ℂ) =
        Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2) / ((P1 + P2 : ℕ) : ℂ)) := by
      rw [← Complex.ofReal_div, gVillainPer_ratio_eq_gaussian (by omega : 1 ≤ P1 + P2) hβ q,
        Complex.ofReal_exp]
      congr 1; push_cast
      have hPC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : P1 + P2 ≠ 0)
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      field_simp [hPC, hβC]
    have hprod : ((gVillainPer (P1 + P2) β q : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ)) +
          ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
          (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) /
        (gVillainPer (P1 + P2) β 0 : ℂ) =
        Complex.exp (cSqSum c / (2 * (β : ℂ))) *
          Complex.exp ((-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2) +
              2 * (Real.pi : ℂ) * (q : ℂ) * cSum c - (cSum c) ^ 2 / (2 * (β : ℂ))) /
            ((P1 + P2 : ℕ) : ℂ)) := by
      rw [mul_div_right_comm, hrat, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast
      have hPC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : P1 + P2 ≠ 0)
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      field_simp [hPC, hβC]; ring
    rw [mul_div_assoc, hprod]; ring
  rw [tendsto_congr' hrew]
  have hlim_sum : Complex.exp (cSqSum c / (2 * (β : ℂ))) *
      (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ +
        2 * (Real.pi : ℂ) * cSum c * dirichletMom1 N γ) =
      Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2) +
              2 * (Real.pi : ℂ) * (q : ℂ) * cSum c - (cSum c) ^ 2 / (2 * (β : ℂ))) := by
    congr 1
    have hsplit : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2) +
            2 * (Real.pi : ℂ) * (q : ℂ) * cSum c - (cSum c) ^ 2 / (2 * (β : ℂ)))) =
        -(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ +
          2 * (Real.pi : ℂ) * cSum c * dirichletMom1 N γ -
          ((cSum c) ^ 2 / (2 * (β : ℂ))) * dirichletKernel N γ := by
      unfold dirichletMom2 dirichletMom1 dirichletKernel
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit, hD, mul_zero, sub_zero]
  rw [hlim_sum]
  refine (tendsto_finset_sum_complex _ fun q _ => ?_).const_mul _
  have hq := (tendsto_nat_mul_cexp_div_sub_one (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2) +
      2 * (Real.pi : ℂ) * (q : ℂ) * cSum c - (cSum c) ^ 2 / (2 * (β : ℂ)))).comp
    (tendsto_add_const_left_nat P1)
  exact hq.const_mul (Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)))

/-- **Order 2 at every Dirichlet zero in `(0, 2 π)` (`γ = 2 π k / (2 N + 1)`, `1 ≤ P1, β > 0, N ≥ 1, 1 ≤ k ≤ 2 N`):**
`EWindowTrunc P1 P2 N β γ (expObs c) → exp(T(c)/(2β)) * (1 + I * S(c) / (π β) * tan(γ / 2))`. -/
theorem tendsto_EWindowTrunc_at_root_expObs {P1 N k : ℕ} (hP1 : 1 ≤ P1) (hN : 1 ≤ N)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {β : ℝ} (hβ : 0 < β) (c : Fin P1 → ℂ) :
    let γ : ℝ := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 N β γ (expObs c)) atTop
      (𝓝 (Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        (1 + Complex.I * cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (Real.tan (γ / 2) : ℂ)))) := by
  intro γ
  obtain ⟨hD0, hM2_ne, hratio⟩ := dirichlet_at_root hN hk1 hk2
  have hnum := tendsto_P_mul_ZWindowTrunc_at_root hP1 hβ hD0 c
  have hden0 := tendsto_P_mul_ZWindowTrunc_at_root hP1 hβ hD0 (fun _ : Fin P1 => (0 : ℂ))
  have h1 : (fun _ : Fin P1 → ℝ => (1 : ℂ)) = expObs (fun _ : Fin P1 => (0 : ℂ)) := by
    ext x; unfold expObs; simp
  have hden : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℂ) *
      (ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ))) atTop
      (𝓝 (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ)) := by
    have hc0 : cSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSum; simp
    have hc0sq : cSqSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSqSum; simp
    have hden_lim : Complex.exp (cSqSum (fun _ : Fin P1 => (0 : ℂ)) / (2 * (β : ℂ))) *
        (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ +
          2 * (Real.pi : ℂ) * cSum (fun _ : Fin P1 => (0 : ℂ)) * dirichletMom1 N γ) =
        -(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ := by
      rw [hc0, hc0sq]; simp
    rw [hden_lim] at hden0
    exact hden0.congr fun P2 => by rw [← h1]
  have h2piβ : (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) ≠ 0 := by
    have : (2 * Real.pi ^ 2 * β : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hden_ne : -(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h2piβ) hM2_ne
  have hrew : ∀ᶠ P2 : ℕ in atTop,
      EWindowTrunc P1 P2 N β γ (expObs c) =
        (((P1 + P2 : ℕ) : ℂ) * (ZWindowTrunc P1 P2 N β γ (expObs c) / (gVillainPer (P1 + P2) β 0 : ℂ))) /
        (((P1 + P2 : ℕ) : ℂ) * (ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ))) := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hPC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : P1 + P2 ≠ 0)
    have hg0 : (gVillainPer (P1 + P2) β 0 : ℂ) ≠ 0 := by
      exact_mod_cast (gVillainPer_pos (by omega : 1 ≤ P1 + P2) hβ 0).ne'
    unfold EWindowTrunc
    rw [mul_div_mul_left _ _ hPC, div_div_div_cancel_right₀ hg0]
  rw [tendsto_congr' hrew]
  have hdiv := hnum.div hden hden_ne
  have hM1 : dirichletMom1 N γ = -Complex.I * (Real.tan (γ / 2) : ℂ) * dirichletMom2 N γ := by
    have h := (div_eq_iff (neg_ne_zero.mpr hM2_ne)).mp hratio
    linear_combination h
  have hlim : Complex.exp (cSqSum c / (2 * (β : ℂ))) *
      (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ +
        2 * (Real.pi : ℂ) * cSum c * dirichletMom1 N γ) /
      (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ) =
      Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        (1 + Complex.I * cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (Real.tan (γ / 2) : ℂ)) := by
    rw [hM1]
    set M2 : ℂ := dirichletMom2 N γ
    set T : ℂ := (Real.tan (γ / 2) : ℂ)
    set S : ℂ := cSum c
    set E : ℂ := Complex.exp (cSqSum c / (2 * (β : ℂ)))
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hM2 : M2 ≠ 0 := hM2_ne
    field_simp [hβC, hpiC, hM2]; ring
  rwa [hlim] at hdiv

/-- Order 2 at a Dirichlet zero for a Wilson loop `wilsonLoopObs P1 A m` (`1 ≤ P1, A ≤ P1, β > 0, N ≥ 1, 1 ≤ k ≤ 2 N`):
`EWindowTrunc → exp(-A m² / (2 β)) * (1 - A m / (π β) * tan(γ / 2))`. -/
theorem tendsto_EWindowTrunc_at_root_wilsonLoop {P1 A N k : ℕ} (hP1 : 1 ≤ P1) (hA : A ≤ P1)
    (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {β : ℝ} (hβ : 0 < β) (m : ℤ) :
    let γ : ℝ := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 N β γ (wilsonLoopObs P1 A m)) atTop
      (𝓝 (Complex.exp (-((A : ℂ) * (m : ℂ) ^ 2) / (2 * (β : ℂ))) *
        (1 - ((A : ℂ) * (m : ℂ)) / ((Real.pi : ℂ) * (β : ℂ)) * (Real.tan (γ / 2) : ℂ)))) := by
  intro γ
  have h := tendsto_EWindowTrunc_at_root_expObs hP1 hN hk1 hk2 hβ (wilsonLoopCoupling P1 A m)
  dsimp only at h
  rw [cSqSum_wilsonLoop hA m, cSum_wilsonLoop hA m] at h
  have hlim : Complex.exp (-((A : ℂ) * (m : ℂ) ^ 2) / (2 * (β : ℂ))) *
      (1 + Complex.I * (Complex.I * (A : ℂ) * (m : ℂ)) / ((Real.pi : ℂ) * (β : ℂ)) * (Real.tan (γ / 2) : ℂ)) =
      Complex.exp (-((A : ℂ) * (m : ℂ) ^ 2) / (2 * (β : ℂ))) *
        (1 - ((A : ℂ) * (m : ℂ)) / ((Real.pi : ℂ) * (β : ℂ)) * (Real.tan (γ / 2) : ℂ)) := by
    congr 1
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hβC, hpiC]
    linear_combination (A : ℂ) * (m : ℂ) * (Real.tan (γ / 2) : ℂ) * hI2
  rwa [hlim] at h

/-- Order 2 at a Dirichlet zero for an even cosine Wilson loop `cosLoopObs P1 A m`
(`1 ≤ P1, A ≤ P1, β > 0, N ≥ 1, 1 ≤ k ≤ 2 N`): the odd `tan(γ / 2)` anomaly cancels identically,
giving `exp(-A m² / (2 β))` even at Dirichlet zeros! -/
theorem tendsto_EWindowTrunc_at_root_cosLoop {P1 A N k : ℕ} (hP1 : 1 ≤ P1) (hA : A ≤ P1)
    (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {β : ℝ} (hβ : 0 < β) (m : ℤ) :
    let γ : ℝ := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 N β γ (cosLoopObs P1 A m)) atTop
      (𝓝 (Complex.exp (-((A : ℂ) * (m : ℂ) ^ 2) / (2 * (β : ℂ))))) := by
  intro γ
  have hrew : ∀ᶠ P2 : ℕ in atTop,
      EWindowTrunc P1 P2 N β γ (cosLoopObs P1 A m) =
        (EWindowTrunc P1 P2 N β γ (wilsonLoopObs P1 A m) +
          EWindowTrunc P1 P2 N β γ (wilsonLoopObs P1 A (-m))) / 2 := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    unfold EWindowTrunc ZWindowTrunc cosLoopObs wilsonLoopObs
    have hnum : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          windowSectorInt P1 P2 β q (fun x => (expObs (wilsonLoopCoupling P1 A m) x +
            expObs (wilsonLoopCoupling P1 A (-m)) x) / 2)) =
        ((∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              windowSectorInt P1 P2 β q (expObs (wilsonLoopCoupling P1 A m))) +
         (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              windowSectorInt P1 P2 β q (expObs (wilsonLoopCoupling P1 A (-m))))) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [windowSectorInt_expObs_add_div_two hP1 hP2 hβ q]; ring
    rw [hnum]; ring
  rw [tendsto_congr' hrew]
  have h1 := tendsto_EWindowTrunc_at_root_wilsonLoop hP1 hA hN hk1 hk2 hβ m
  have h2 := tendsto_EWindowTrunc_at_root_wilsonLoop hP1 hA hN hk1 hk2 hβ (-m)
  have havg := (h1.add h2).div_const 2
  have hlim : (Complex.exp (-((A : ℂ) * (m : ℂ) ^ 2) / (2 * (β : ℂ))) *
        (1 - ((A : ℂ) * (m : ℂ)) / ((Real.pi : ℂ) * (β : ℂ)) * (Real.tan (γ / 2) : ℂ)) +
      Complex.exp (-((A : ℂ) * ((-m : ℤ) : ℂ) ^ 2) / (2 * (β : ℂ))) *
        (1 - ((A : ℂ) * ((-m : ℤ) : ℂ)) / ((Real.pi : ℂ) * (β : ℂ)) * (Real.tan (γ / 2) : ℂ))) / 2 =
      Complex.exp (-((A : ℂ) * (m : ℂ) ^ 2) / (2 * (β : ℂ))) := by
    push_cast; ring
  rwa [hlim] at havg

/-- Order 2 at a Dirichlet zero for a local phase insertion `localPhaseObs P1 lam`
(`1 ≤ P1, β > 0, N ≥ 1, 1 ≤ k ≤ 2 N`):
`EWindowTrunc → exp(-P1 lam² / (8 π² β)) * (1 - P1 lam / (2 π² β) * tan(γ / 2))`. -/
theorem tendsto_EWindowTrunc_at_root_localPhase {P1 N k : ℕ} (hP1 : 1 ≤ P1) (hN : 1 ≤ N)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {β : ℝ} (hβ : 0 < β) (lam : ℝ) :
    let γ : ℝ := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 N β γ (localPhaseObs P1 lam)) atTop
      (𝓝 (Complex.exp (-((P1 : ℂ) * (lam : ℂ) ^ 2) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) *
        (1 - ((P1 : ℂ) * (lam : ℂ)) / (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (Real.tan (γ / 2) : ℂ)))) := by
  intro γ
  have h := tendsto_EWindowTrunc_at_root_expObs hP1 hN hk1 hk2 hβ (localPhaseCoupling P1 lam)
  dsimp only at h
  rw [cSqSum_localPhase P1 lam, cSum_localPhase P1 lam] at h
  have hlim : Complex.exp (-((P1 : ℂ) * ((lam : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) / (2 * (β : ℂ))) *
      (1 + Complex.I * (Complex.I * (P1 : ℂ) * ((lam : ℂ) / (2 * (Real.pi : ℂ)))) /
        ((Real.pi : ℂ) * (β : ℂ)) * (Real.tan (γ / 2) : ℂ)) =
      Complex.exp (-((P1 : ℂ) * (lam : ℂ) ^ 2) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) *
        (1 - ((P1 : ℂ) * (lam : ℂ)) / (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (Real.tan (γ / 2) : ℂ)) := by
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    set T : ℂ := (Real.tan (γ / 2) : ℂ)
    refine congrArg₂ (· * ·) ?_ ?_
    · apply congrArg Complex.exp; field_simp [hβC, hpiC]; ring
    · field_simp [hβC, hpiC]
      linear_combination (P1 : ℂ) * (lam : ℂ) * T * hI2
  unfold localPhaseObs
  rwa [hlim] at h

/-- **Outer `N → ∞` limit oscillation in Order 2 at `γ = 2 π / 3` (`1 ≤ P1, β > 0, cSum c ≠ 0`):**
along `N = 3 m`, the inner `P2 → ∞` limit equals `exp(T(c)/(2β))`, whereas along `N = 3 m + 1`
it equals `exp(T(c)/(2β)) * (1 + I * S(c) * √3 / (π β)) ≠ exp(T(c)/(2β))`, so the outer limit
fails to exist for any sequence `L : ℕ → ℂ` of inner limits. -/
theorem window_outer_limit_oscillates_at_two_pi_div_three {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ}
    (hβ : 0 < β) {c : Fin P1 → ℂ} (hc : cSum c ≠ 0) :
    let L0 : ℂ := Complex.exp (cSqSum c / (2 * (β : ℂ)))
    let L1 : ℂ := Complex.exp (cSqSum c / (2 * (β : ℂ))) *
      (1 + Complex.I * cSum c * (Real.sqrt 3 : ℂ) / ((Real.pi : ℂ) * (β : ℂ)))
    (∀ m : ℕ, Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 (3 * m) β (2 * Real.pi / 3) (expObs c))
        atTop (𝓝 L0)) ∧
    (∀ m : ℕ, Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 (3 * m + 1) β (2 * Real.pi / 3) (expObs c))
        atTop (𝓝 L1)) ∧
    L0 ≠ L1 ∧
    (∀ L : ℕ → ℂ, (∀ N : ℕ, Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 N β (2 * Real.pi / 3) (expObs c))
        atTop (𝓝 (L N))) → ¬ ∃ a : ℂ, Tendsto L atTop (𝓝 a)) := by
  intro L0 L1
  have hD_3m : ∀ m : ℕ, dirichletKernel (3 * m) (2 * Real.pi / 3) ≠ 0 := by
    intro m h0
    have hsin := sin_mul_dirichletKernel (3 * m) (2 * Real.pi / 3)
    rw [h0, mul_zero] at hsin
    have harg : ((2 * ((3 * m : ℕ) : ℝ) + 1) * (2 * Real.pi / 3)) / 2 =
        2 * (m : ℝ) * Real.pi + Real.pi / 3 := by push_cast; ring
    have hval : Real.sin (((2 * ((3 * m : ℕ) : ℝ) + 1) * (2 * Real.pi / 3)) / 2) = Real.sqrt 3 / 2 := by
      rw [harg, show 2 * (m : ℝ) * Real.pi + Real.pi / 3 = Real.pi / 3 + (m : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_three]
    have hreal : Real.sin (((2 * ((3 * m : ℕ) : ℝ) + 1) * (2 * Real.pi / 3)) / 2) = 0 := by
      have : ((Real.sin (((2 * ((3 * m : ℕ) : ℝ) + 1) * (2 * Real.pi / 3)) / 2) : ℝ) : ℂ) = 0 := by
        convert hsin.symm using 2; push_cast; ring
      exact Complex.ofReal_eq_zero.mp this
    rw [hval] at hreal
    have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    linarith
  have h3m : ∀ m : ℕ, Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 (3 * m) β (2 * Real.pi / 3) (expObs c))
      atTop (𝓝 L0) := by
    intro m
    have h := tendsto_EWindowTrunc_atTop_P2_of_dirichlet_ne_zero hP1 (3 * m) hβ (hD_3m m) c
    rw [windowOpenExp_expObs P1 hβ 0] at h
    simpa [L0] using h
  have h3m1 : ∀ m : ℕ, Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 (3 * m + 1) β (2 * Real.pi / 3) (expObs c))
      atTop (𝓝 L1) := by
    intro m
    have hN : 1 ≤ 3 * m + 1 := by omega
    have hk1 : 1 ≤ 2 * m + 1 := by omega
    have hk2 : 2 * m + 1 ≤ 2 * (3 * m + 1) := by omega
    have hγ : 2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ) / (2 * ((3 * m + 1 : ℕ) : ℝ) + 1) =
        2 * Real.pi / 3 := by
      push_cast; field_simp; ring
    have h := tendsto_EWindowTrunc_at_root_expObs hP1 hN hk1 hk2 hβ c
    dsimp only at h
    rw [hγ] at h
    have htan : Real.tan (2 * Real.pi / 3 / 2) = Real.sqrt 3 := by
      rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.tan_pi_div_three]
    rw [htan] at h
    have hlim : Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        (1 + Complex.I * cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (Real.sqrt 3 : ℂ)) = L1 := by
      dsimp only [L1]; ring
    rwa [hlim] at h
  have hne : L0 ≠ L1 := by
    intro heq
    dsimp only [L0, L1] at heq
    have h1 : (1 : ℂ) = 1 + Complex.I * cSum c * (Real.sqrt 3 : ℂ) / ((Real.pi : ℂ) * (β : ℂ)) :=
      mul_left_cancel₀ (Complex.exp_ne_zero (cSqSum c / (2 * (β : ℂ))))
        (by rw [mul_one]; exact heq)
    have h0 : Complex.I * cSum c * (Real.sqrt 3 : ℂ) / ((Real.pi : ℂ) * (β : ℂ)) = 0 := by
      linear_combination -h1
    have hden_ne : (Real.pi : ℂ) * (β : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by exact_mod_cast hβ.ne')
    have hnum0 : Complex.I * cSum c * (Real.sqrt 3 : ℂ) = 0 := (div_eq_zero_iff.mp h0).resolve_right hden_ne
    have hsqrt_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    exact absurd hnum0 (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc) hsqrt_ne)
  refine ⟨h3m, h3m1, hne, ?_⟩
  rintro L hL ⟨a, ha⟩
  have hL0 : ∀ m : ℕ, L (3 * m) = L0 := fun m => tendsto_nhds_unique (hL (3 * m)) (h3m m)
  have hL1 : ∀ m : ℕ, L (3 * m + 1) = L1 := fun m => tendsto_nhds_unique (hL (3 * m + 1)) (h3m1 m)
  have hs0 : Tendsto (fun m : ℕ => L (3 * m)) atTop (𝓝 a) :=
    ha.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have hs1 : Tendsto (fun m : ℕ => L (3 * m + 1)) atTop (𝓝 a) :=
    ha.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  simp_rw [hL0] at hs0
  simp_rw [hL1] at hs1
  exact hne ((tendsto_nhds_unique tendsto_const_nhds hs0).trans (tendsto_nhds_unique hs1 tendsto_const_nhds))

/-! ## Section 3: Source Derivatives (`HasDerivAt` / `deriv`) & Commutativity with Limits (Item 3) -/

/-! ### Section 3.1: Fixed-Charge Limit (`P2 → ∞`) — Source Derivatives Always Commute -/

/-- Directional line coupling `c0 + t • a` along a real source parameter `t : ℝ` on `Fin P1`. -/
def lineCoupling {P1 : ℕ} (c0 a : Fin P1 → ℂ) (t : ℝ) : Fin P1 → ℂ :=
  fun p => c0 p + (t : ℂ) * a p

lemma cSum_lineCoupling {P1 : ℕ} (c0 a : Fin P1 → ℂ) (t : ℝ) :
    cSum (lineCoupling c0 a t) = cSum c0 + (t : ℂ) * cSum a := by
  unfold cSum lineCoupling
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

lemma cSqSum_lineCoupling {P1 : ℕ} (c0 a : Fin P1 → ℂ) (t : ℝ) :
    cSqSum (lineCoupling c0 a t) =
      cSqSum c0 + 2 * (t : ℂ) * (∑ p : Fin P1, c0 p * a p) + (t : ℂ) ^ 2 * cSqSum a := by
  unfold cSqSum lineCoupling
  have h : ∀ p : Fin P1, (c0 p + (t : ℂ) * a p) ^ 2 =
      (c0 p) ^ 2 + 2 * (t : ℂ) * (c0 p * a p) + (t : ℂ) ^ 2 * (a p) ^ 2 := by intro p; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact derivative of a quadratic-in-`t` complex exponential `t ↦ exp(A + B t + C t²)`. -/
lemma hasDerivAt_cexp_quad (A B C : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (A + B * (s : ℂ) + C * (s : ℂ) ^ 2))
      (Complex.exp (A + B * (t : ℂ) + C * (t : ℂ) ^ 2) * (B + 2 * C * (t : ℂ))) t := by
  have hofR : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ => B * (s : ℂ)) B t := by
    simpa [mul_one] using hofR.const_mul B
  have h2 : HasDerivAt (fun s : ℝ => C * (s : ℂ) ^ 2) (2 * C * (t : ℂ)) t := by
    have hsq : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      simpa using hofR.fun_pow 2
    have hm := hsq.const_mul C
    have heq : C * (2 * (t : ℂ)) = 2 * C * (t : ℂ) := by ring
    rwa [heq] at hm
  have harg : HasDerivAt (fun s : ℝ => A + B * (s : ℂ) + C * (s : ℂ) ^ 2) (B + 2 * C * (t : ℂ)) t := by
    simpa [zero_add] using ((hasDerivAt_const t A).fun_add h1).fun_add h2
  exact harg.cexp

/-- Exact directional source derivative of `E_fixedQ` (`1 ≤ P1, 1 ≤ P2, β > 0`). -/
theorem hasDerivAt_E_fixedQ_line {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2) {β : ℝ}
    (hβ : 0 < β) (q : ℤ) (c0 a : Fin P1 → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => E_fixedQ P1 P2 β q (expObs (lineCoupling c0 a s)))
      (E_fixedQ P1 P2 β q (expObs (lineCoupling c0 a t)) *
        (((∑ p : Fin P1, (c0 p + (t : ℂ) * a p) * a p) / (β : ℂ)) +
          ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum a -
          (cSum c0 + (t : ℂ) * cSum a) * cSum a / ((β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) t := by
  let A : ℂ := cSqSum c0 / (2 * (β : ℂ)) +
      ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c0 -
      (cSum c0) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))
  let B : ℂ := (∑ p : Fin P1, c0 p * a p) / (β : ℂ) +
      ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum a -
      cSum c0 * cSum a / ((β : ℂ) * ((P1 + P2 : ℕ) : ℂ))
  let C : ℂ := cSqSum a / (2 * (β : ℂ)) - (cSum a) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))
  have hfun : (fun s : ℝ => E_fixedQ P1 P2 β q (expObs (lineCoupling c0 a s))) =
      (fun s : ℝ => Complex.exp (A + B * (s : ℂ) + C * (s : ℂ) ^ 2)) := by
    ext s
    rw [E_fixedQ_expObs hP1 hP2 hβ q (lineCoupling c0 a s), cSqSum_lineCoupling, cSum_lineCoupling]
    apply congrArg Complex.exp
    dsimp only [A, B, C]
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hPC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : P1 + P2 ≠ 0)
    field_simp [hβC, hPC]; ring
  have hd := hasDerivAt_cexp_quad A B C t
  rw [← congrFun hfun t] at hd
  rw [hfun]
  have hval : B + 2 * C * (t : ℂ) =
      ((∑ p : Fin P1, (c0 p + (t : ℂ) * a p) * a p) / (β : ℂ)) +
        ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum a -
        (cSum c0 + (t : ℂ) * cSum a) * cSum a / ((β : ℂ) * ((P1 + P2 : ℕ) : ℂ)) := by
    have hsum_t : (∑ p : Fin P1, (c0 p + (t : ℂ) * a p) * a p) =
        (∑ p : Fin P1, c0 p * a p) + (t : ℂ) * cSqSum a := by
      unfold cSqSum
      have h : ∀ p : Fin P1, (c0 p + (t : ℂ) * a p) * a p = c0 p * a p + (t : ℂ) * (a p) ^ 2 := by
        intro p; ring
      simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_t]; dsimp only [B, C]
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hPC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : P1 + P2 ≠ 0)
    field_simp [hβC, hPC]; ring
  rwa [hval] at hd

/-- Exact directional source derivative of `windowOpenExp P1 β 0` (`β > 0`). -/
lemma hasDerivAt_windowOpenExp_zero_line (P1 : ℕ) {β : ℝ} (hβ : 0 < β)
    (c0 a : Fin P1 → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => windowOpenExp P1 β 0 (expObs (lineCoupling c0 a s)))
      (windowOpenExp P1 β 0 (expObs (lineCoupling c0 a t)) *
        ((∑ p : Fin P1, (c0 p + (t : ℂ) * a p) * a p) / (β : ℂ))) t := by
  let A : ℂ := cSqSum c0 / (2 * (β : ℂ))
  let B : ℂ := (∑ p : Fin P1, c0 p * a p) / (β : ℂ)
  let C : ℂ := cSqSum a / (2 * (β : ℂ))
  have hfun : (fun s : ℝ => windowOpenExp P1 β 0 (expObs (lineCoupling c0 a s))) =
      (fun s : ℝ => Complex.exp (A + B * (s : ℂ) + C * (s : ℂ) ^ 2)) := by
    ext s
    rw [windowOpenExp_expObs P1 hβ 0 (lineCoupling c0 a s), cSqSum_lineCoupling]
    apply congrArg Complex.exp
    dsimp only [A, B, C]
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    simp only [Complex.ofReal_zero, zero_div, mul_zero, zero_mul, add_zero]
    field_simp [hβC]
  have hd := hasDerivAt_cexp_quad A B C t
  rw [← congrFun hfun t] at hd
  rw [hfun]
  have hval : B + 2 * C * (t : ℂ) = (∑ p : Fin P1, (c0 p + (t : ℂ) * a p) * a p) / (β : ℂ) := by
    have hsum_t : (∑ p : Fin P1, (c0 p + (t : ℂ) * a p) * a p) =
        (∑ p : Fin P1, c0 p * a p) + (t : ℂ) * cSqSum a := by
      unfold cSqSum
      have h : ∀ p : Fin P1, (c0 p + (t : ℂ) * a p) * a p = c0 p * a p + (t : ℂ) * (a p) ^ 2 := by
        intro p; ring
      simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_t]; dsimp only [B, C]
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    field_simp [hβC]
  rwa [hval] at hd

/-- **Fixed-charge source derivative commutes with `P2 → ∞` (`1 ≤ P1, β > 0`):**
for any directional source `c0 + t • a` and any `t : ℝ`,
`deriv (s ↦ E_fixedQ P1 P2 β q (expObs (c0 + s • a))) t → deriv (s ↦ windowOpenExp P1 β 0 (expObs (c0 + s • a))) t`. -/
theorem tendsto_deriv_E_fixedQ_multiSource {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    (q : ℤ) (c0 a : Fin P1 → ℂ) (t : ℝ) :
    Tendsto (fun P2 : ℕ => deriv (fun s : ℝ => E_fixedQ P1 P2 β q (expObs (lineCoupling c0 a s))) t)
      atTop
      (𝓝 (deriv (fun s : ℝ => windowOpenExp P1 β 0 (expObs (lineCoupling c0 a s))) t)) := by
  rw [(hasDerivAt_windowOpenExp_zero_line P1 hβ c0 a t).deriv]
  have hrew : ∀ᶠ P2 : ℕ in atTop,
      deriv (fun s : ℝ => E_fixedQ P1 P2 β q (expObs (lineCoupling c0 a s))) t =
        E_fixedQ P1 P2 β q (expObs (lineCoupling c0 a t)) *
          (((∑ p : Fin P1, (c0 p + (t : ℂ) * a p) * a p) / (β : ℂ)) +
            ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum a -
            (cSum c0 + (t : ℂ) * cSum a) * cSum a / ((β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    exact (hasDerivAt_E_fixedQ_line hP1 hP2 hβ q c0 a t).deriv
  rw [tendsto_congr' hrew]
  have hP_top : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_left atTop (P1 : ℝ) tendsto_natCast_atTop_atTop).congr fun P2 => by
      push_cast; rfl
  have hinvC : Tendsto (fun P2 : ℕ => (1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 0) := by
    have hR : Tendsto (fun P2 : ℕ => (1 : ℝ) / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hP_top
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hR
    refine h.congr fun P2 => ?_
    simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  have ht1 : Tendsto (fun P2 : ℕ => ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum a)
      atTop (𝓝 0) := by
    have h := (hinvC.const_mul (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ))).mul_const (cSum a)
    rw [mul_zero, zero_mul] at h
    refine h.congr fun P2 => ?_; push_cast; ring
  have ht2 : Tendsto (fun P2 : ℕ => (cSum c0 + (t : ℂ) * cSum a) * cSum a / ((β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))
      atTop (𝓝 0) := by
    have h := hinvC.const_mul ((cSum c0 + (t : ℂ) * cSum a) * cSum a / (β : ℂ))
    rw [mul_zero] at h
    refine h.congr fun P2 => ?_; ring
  have hfac : Tendsto (fun P2 : ℕ =>
      ((∑ p : Fin P1, (c0 p + (t : ℂ) * a p) * a p) / (β : ℂ)) +
        ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum a -
        (cSum c0 + (t : ℂ) * cSum a) * cSum a / ((β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))
      atTop (𝓝 ((∑ p : Fin P1, (c0 p + (t : ℂ) * a p) * a p) / (β : ℂ))) := by
    simpa using (tendsto_const_nhds.add ht1).sub ht2
  exact (tendsto_E_fixedQ_expObs hP1 hβ q (lineCoupling c0 a t)).mul hfac

/-- **Fixed-charge second source derivative of `chargeSourceObs P1 J` at `J = 0` commutes with `P2 → ∞`**
(`1 ≤ P1, β > 0`), converging to `P1 / (4 π² β)`. -/
theorem tendsto_secondDeriv_E_fixedQ_chargeSource {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    (q : ℤ) :
    Tendsto (fun P2 : ℕ =>
      deriv (deriv (fun J : ℝ => E_fixedQ P1 P2 β q (chargeSourceObs P1 (J : ℂ)))) 0)
      atTop (𝓝 ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))) := by
  have hrew : ∀ᶠ P2 : ℕ in atTop,
      deriv (deriv (fun J : ℝ => E_fixedQ P1 P2 β q (chargeSourceObs P1 (J : ℂ)))) 0 =
        (P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) +
          (((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ))) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    let B : ℂ := (P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)
    let C : ℂ := (P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ))
    have hfun : (fun J : ℝ => E_fixedQ P1 P2 β q (chargeSourceObs P1 (J : ℂ))) =
        (fun J : ℝ => Complex.exp (0 + B * (J : ℂ) + C * (J : ℂ) ^ 2)) := by
      ext J; unfold chargeSourceObs
      rw [E_fixedQ_expObs hP1 hP2 hβ q (chargeSourceCoupling P1 (J : ℂ)),
        cSqSum_chargeSource, cSum_chargeSource]
      apply congrArg Complex.exp
      dsimp only [B, C]
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hPC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : P1 + P2 ≠ 0)
      push_cast; field_simp [hβC, hpiC, hPC]; ring
    have hd1 : deriv (fun J : ℝ => E_fixedQ P1 P2 β q (chargeSourceObs P1 (J : ℂ))) =
        (fun J : ℝ => Complex.exp (0 + B * (J : ℂ) + C * (J : ℂ) ^ 2) * (B + 2 * C * (J : ℂ))) := by
      ext J; rw [hfun]; exact (hasDerivAt_cexp_quad 0 B C J).deriv
    rw [hd1]
    have hofR : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
    have hfac2 : HasDerivAt (fun s : ℝ => B + 2 * C * (s : ℂ)) (2 * C) 0 := by
      simpa [mul_one, zero_add] using (hasDerivAt_const (0 : ℝ) B).fun_add (hofR.const_mul (2 * C))
    have hd2 := (hasDerivAt_cexp_quad 0 B C 0).fun_mul hfac2
    rw [hd2.deriv]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), Complex.exp_zero,
      one_mul]
    dsimp only [B, C]; ring
  rw [tendsto_congr' hrew]
  have hP_top : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_left atTop (P1 : ℝ) tendsto_natCast_atTop_atTop).congr fun P2 => by
      push_cast; rfl
  have hinvC : Tendsto (fun P2 : ℕ => (1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 0) := by
    have hR : Tendsto (fun P2 : ℕ => (1 : ℝ) / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hP_top
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hR
    refine h.congr fun P2 => ?_
    simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  have ht1 : Tendsto (fun P2 : ℕ => (1 : ℂ) - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 1) := by
    have h := hinvC.const_mul (P1 : ℂ)
    rw [mul_zero] at h
    have h' : Tendsto (fun P2 : ℕ => (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 0) :=
      h.congr fun P2 => by ring
    simpa using tendsto_const_nhds.sub h'
  have ht2 : Tendsto (fun P2 : ℕ => ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) ^ 2) atTop (𝓝 0) := by
    have h := hinvC.const_mul ((P1 : ℂ) * (q : ℂ))
    rw [mul_zero] at h
    have h' : Tendsto (fun P2 : ℕ => (P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 0) :=
      h.congr fun P2 => by ring
    simpa using h'.pow 2
  simpa using (ht1.const_mul ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))).add ht2

/-! ### Section 3.2: Order 1 (`N → ∞`, then `P2 → ∞`) — Window Source vs. Total-Charge Source -/

/-- Summability of `|n - γ/(2π)|^m * (villainMode β n γ)^P` (`1 ≤ P, β > 0`). -/
lemma summable_shift_pow_mul_villainMode_pow {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β)
    (γ : ℝ) (m : ℕ) :
    Summable (fun n : ℤ => |(n : ℝ) - γ / (2 * Real.pi)| ^ m * (villainMode β n γ) ^ P) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hc : 0 < (P : ℝ) / (4 * β) := by positivity
  -- Bound `|u|^m * exp(-c u^2) ≤ (m / (2 c))^(m/2) * ...` simply via `|u|^m ≤ m! * exp(|u|)` and completing the square
  have hpow_le : ∀ u : ℝ, |u| ^ m ≤ (Nat.factorial m : ℝ) * Real.exp |u| := by
    intro u
    have h := Real.sum_le_exp_of_nonneg (abs_nonneg u) (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hterm := Finset.single_le_sum (f := fun k => |u| ^ k / (Nat.factorial k : ℝ))
      (fun k _ => by positivity) hmem
    have hfac : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    exact (div_le_iff₀ hfac).mp (le_trans hterm h) |>.trans (by rw [mul_comm])
  have hpre : 0 < (1 / Real.sqrt (2 * Real.pi * β)) ^ P :=
    pow_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) P
  set C1 : ℝ := (1 / Real.sqrt (2 * Real.pi * β)) ^ P * (Nat.factorial m : ℝ) *
    Real.exp (1 / (4 * ((P : ℝ) / (4 * β))))
  have hquad_bound : ∀ u : ℝ,
      |u| ^ m * Real.exp (-((P : ℝ) / (2 * β)) * u ^ 2) ≤
        (Nat.factorial m : ℝ) * Real.exp (1 / (4 * ((P : ℝ) / (4 * β)))) *
          Real.exp (-((P : ℝ) / (4 * β)) * u ^ 2) := by
    intro u
    have h1 := hpow_le u
    have hsq : 0 ≤ (Real.sqrt ((P : ℝ) / (4 * β)) * |u| - 1 / (2 * Real.sqrt ((P : ℝ) / (4 * β)))) ^ 2 :=
      sq_nonneg _
    have hsq2 : (Real.sqrt ((P : ℝ) / (4 * β))) ^ 2 = (P : ℝ) / (4 * β) := Real.sq_sqrt hc.le
    have hne : Real.sqrt ((P : ℝ) / (4 * β)) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
    have hexp_sq : (Real.sqrt ((P : ℝ) / (4 * β)) * |u| - 1 / (2 * Real.sqrt ((P : ℝ) / (4 * β)))) ^ 2 =
        ((P : ℝ) / (4 * β)) * u ^ 2 - |u| + 1 / (4 * ((P : ℝ) / (4 * β))) := by
      field_simp [hne, hc.ne', hβ.ne']; rw [hsq2]; ring_nf; rw [hu2]; field_simp [hβ.ne']
    have hlin : |u| - ((P : ℝ) / (2 * β)) * u ^ 2 ≤
        1 / (4 * ((P : ℝ) / (4 * β))) - ((P : ℝ) / (4 * β)) * u ^ 2 := by
      have hhalf_eq : ((P : ℝ) / (2 * β)) * u ^ 2 = 2 * (((P : ℝ) / (4 * β)) * u ^ 2) := by ring
      linarith
    calc |u| ^ m * Real.exp (-((P : ℝ) / (2 * β)) * u ^ 2)
        ≤ ((Nat.factorial m : ℝ) * Real.exp |u|) * Real.exp (-((P : ℝ) / (2 * β)) * u ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (Nat.factorial m : ℝ) * Real.exp (|u| - ((P : ℝ) / (2 * β)) * u ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ (Nat.factorial m : ℝ) * Real.exp (1 / (4 * ((P : ℝ) / (4 * β))) - ((P : ℝ) / (4 * β)) * u ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlin) (by positivity)
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, mul_assoc]; congr 2; congr 1; ring
  -- Now bound `exp(-c (n - r)^2)` by `C2 * exp(-(c/2) n^2)`
  set r : ℝ := γ / (2 * Real.pi)
  have hshift_le : ∀ n : ℤ,
      Real.exp (-((P : ℝ) / (4 * β)) * ((n : ℝ) - r) ^ 2) ≤
        Real.exp (((P : ℝ) / (4 * β)) * r ^ 2) * Real.exp (-((P : ℝ) / (8 * β)) * (n : ℝ) ^ 2) := by
    intro n
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ ((n : ℝ) - 2 * r) ^ 2 := sq_nonneg _
    have hmul : 0 ≤ ((P : ℝ) / (8 * β)) * ((n : ℝ) - 2 * r) ^ 2 := mul_nonneg (by positivity) hsq
    have h2eq : (P : ℝ) / (4 * β) = 2 * ((P : ℝ) / (8 * β)) := by ring
    rw [h2eq]; nlinarith
  have hdom : Summable (fun n : ℤ =>
      (C1 * Real.exp (((P : ℝ) / (4 * β)) * r ^ 2)) * Real.exp (-((P : ℝ) / (8 * β)) * (n : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_int_sq (by positivity : 0 < (P : ℝ) / (8 * β))).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by
      exact mul_nonneg (pow_nonneg (abs_nonneg _) m) (pow_nonneg (villainMode_pos hβ n γ).le P))
    (fun n => ?_) hdom
  unfold villainMode
  rw [mul_pow, ← Real.exp_natCast_mul]
  have heq_exp : (P : ℝ) * (-(1 / (2 * β)) * ((n : ℝ) - γ / (2 * Real.pi)) ^ 2) =
      -((P : ℝ) / (2 * β)) * ((n : ℝ) - γ / (2 * Real.pi)) ^ 2 := by ring
  rw [heq_exp]
  have hq := hquad_bound ((n : ℝ) - γ / (2 * Real.pi))
  have hs := hshift_le n
  dsimp only [C1, r] at hs ⊢
  calc |(n : ℝ) - γ / (2 * Real.pi)| ^ m *
        ((1 / Real.sqrt (2 * Real.pi * β)) ^ P * Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - γ / (2 * Real.pi)) ^ 2))
      = (1 / Real.sqrt (2 * Real.pi * β)) ^ P *
          (|(n : ℝ) - γ / (2 * Real.pi)| ^ m * Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - γ / (2 * Real.pi)) ^ 2)) := by
        ring
    _ ≤ (1 / Real.sqrt (2 * Real.pi * β)) ^ P *
          ((Nat.factorial m : ℝ) * Real.exp (1 / (4 * ((P : ℝ) / (4 * β)))) *
            Real.exp (-((P : ℝ) / (4 * β)) * ((n : ℝ) - γ / (2 * Real.pi)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hq hpre.le
    _ ≤ (1 / Real.sqrt (2 * Real.pi * β)) ^ P *
          ((Nat.factorial m : ℝ) * Real.exp (1 / (4 * ((P : ℝ) / (4 * β)))) *
            (Real.exp (((P : ℝ) / (4 * β)) * (γ / (2 * Real.pi)) ^ 2) *
              Real.exp (-((P : ℝ) / (8 * β)) * (n : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) hpre.le
    _ = _ := by ring

/-- Exact dual-mode sum representation of `EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ))`
(`1 ≤ P1, 1 ≤ P2, β > 0, J : ℝ`). -/
lemma EWindowFull_chargeSource_eq {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (γ J : ℝ) :
    EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ)) =
      Complex.exp ((P1 : ℂ) * (J : ℂ) ^ 2 / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) *
        (∑' n : ℤ, ((villainMode β n γ) ^ (P1 + P2) : ℂ) *
          Complex.exp (-Complex.I * ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) *
            (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ) * (J : ℂ))) /
        (ZVillainPer (P1 + P2) β γ : ℂ) := by
  unfold EWindowFull chargeSourceObs
  rw [ZWindowFull_expObs_eq_dual hP1 hP2 hβ γ (chargeSourceCoupling P1 (J : ℂ)),
    ZWindowFull_one_eq_ZVillainPer hP1 hP2 hβ γ, cSqSum_chargeSource, cSum_chargeSource]
  rw [← tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hexp : Complex.exp ((P1 : ℂ) * (J : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2) / (2 * (β : ℂ)) -
      Complex.I * ((P1 : ℂ) * (J : ℂ) / (2 * (Real.pi : ℂ)) / (β : ℂ)) *
        (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp ((P1 : ℂ) * (J : ℂ) ^ 2 / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) *
        Complex.exp (-Complex.I * ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) *
          (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ) * (J : ℂ)) := by
    rw [← Complex.exp_add]; apply congrArg Complex.exp
    field_simp [hβC, hpiC]; ring
  rw [hexp]; ring

/-- Dual-mode derivative helper for `J ↦ ∑' n, λ_n^P * (i α_n)^m * exp(i α_n J)` (real `α_n`, `1 ≤ P, β > 0`). -/
lemma hasDerivAt_dual_osc_series {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (γ c0 : ℝ) (m : ℕ)
    (J : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∑' n : ℤ, ((villainMode β n γ) ^ P : ℂ) *
        ((Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ)) ^ m) *
        Complex.exp (Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ) * (s : ℂ)))
      (∑' n : ℤ, ((villainMode β n γ) ^ P : ℂ) *
        ((Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ)) ^ (m + 1)) *
        Complex.exp (Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ) * (J : ℂ)))
      J := by
  let u : ℤ → ℝ := fun n => |c0| ^ (m + 1) * (|(n : ℝ) - γ / (2 * Real.pi)| ^ (m + 1) * (villainMode β n γ) ^ P)
  have hu : Summable u := (summable_shift_pow_mul_villainMode_pow hP hβ γ (m + 1)).mul_left _
  let α : ℤ → ℂ := fun n => Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ)
  refine hasDerivAt_tsum (𝕜 := ℝ)
    (g := fun n (s : ℝ) => ((villainMode β n γ) ^ P : ℂ) * ((α n) ^ m) * Complex.exp (α n * (s : ℂ)))
    (g' := fun n (s : ℝ) => ((villainMode β n γ) ^ P : ℂ) * ((α n) ^ (m + 1)) * Complex.exp (α n * (s : ℂ)))
    (y₀ := (0 : ℝ)) hu (fun n s => ?_) (fun n s => ?_) ?_ J
  · have hofR : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => α n * (t : ℂ)) (α n) s := by
      simpa [mul_one] using hofR.const_mul (α n)
    have hexp := hlin.cexp.const_mul (((villainMode β n γ) ^ P : ℂ) * (α n) ^ m)
    have hval : ((villainMode β n γ) ^ P : ℂ) * (α n) ^ m * (Complex.exp (α n * (s : ℂ)) * α n) =
        ((villainMode β n γ) ^ P : ℂ) * (α n) ^ (m + 1) * Complex.exp (α n * (s : ℂ)) := by
      rw [pow_succ]; ring
    rwa [hval] at hexp
  · have hph : ‖Complex.exp (α n * (s : ℂ))‖ = 1 := by
      dsimp only [α]
      have hre : (Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ) * (s : ℂ)).re = 0 := by
        rw [mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hα : ‖α n‖ = |c0 * ((n : ℝ) - γ / (2 * Real.pi))| := by
      dsimp only [α]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    change ‖((villainMode β n γ) ^ P : ℂ) * (α n) ^ (m + 1) * Complex.exp (α n * (s : ℂ))‖ ≤ u n
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hα, hph, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (villainMode_pos hβ n γ).le, abs_mul, mul_pow]
    dsimp only [u]; exact le_of_eq (by ring)
  · have hu0 : Summable (fun n : ℤ => |c0| ^ m * (|(n : ℝ) - γ / (2 * Real.pi)| ^ m * (villainMode β n γ) ^ P)) :=
      (summable_shift_pow_mul_villainMode_pow hP hβ γ m).mul_left _
    refine Summable.of_norm_bounded hu0 fun n => ?_
    have hα : ‖α n‖ = |c0 * ((n : ℝ) - γ / (2 * Real.pi))| := by
      dsimp only [α]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    change ‖((villainMode β n γ) ^ P : ℂ) * (α n) ^ m * Complex.exp (α n * ((0 : ℝ) : ℂ))‖ ≤ _
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, norm_mul, norm_pow, norm_pow, hα,
      Complex.norm_real, Real.norm_of_nonneg (villainMode_pos hβ n γ).le, abs_mul, mul_pow]
    exact le_of_eq (by ring)

/-- Exact first `J`-derivative of `EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ))` at `J = 0`
(`1 ≤ P1, 1 ≤ P2, β > 0`). -/
theorem hasDerivAt_EWindowFull_chargeSource {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    HasDerivAt (fun J : ℝ => EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ)))
      ((∑' n : ℤ, ((villainMode β n γ) ^ (P1 + P2) : ℂ) *
        (-Complex.I * ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) *
          (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ))) / (ZVillainPer (P1 + P2) β γ : ℂ))
      0 := by
  let c0 : ℝ := -((P1 : ℝ) / (2 * Real.pi * β))
  have hfun : (fun J : ℝ => EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ))) =
      (fun J : ℝ => Complex.exp (0 + 0 * (J : ℂ) +
          ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) * (J : ℂ) ^ 2) *
        (∑' n : ℤ, ((villainMode β n γ) ^ (P1 + P2) : ℂ) *
          ((Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ)) ^ 0) *
          Complex.exp (Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ) * (J : ℂ))) /
        (ZVillainPer (P1 + P2) β γ : ℂ)) := by
    ext J
    rw [EWindowFull_chargeSource_eq hP1 hP2 hβ γ J]
    refine congrArg (· / (ZVillainPer (P1 + P2) β γ : ℂ)) (congrArg₂ (· * ·) ?_ ?_)
    · apply congrArg Complex.exp; ring
    · refine tsum_congr fun n => ?_
      rw [pow_zero, mul_one]
      refine congrArg (((villainMode β n γ) ^ (P1 + P2) : ℂ) * ·) ?_
      apply congrArg Complex.exp
      dsimp only [c0]; push_cast; ring
  rw [hfun]
  have hd_pre := hasDerivAt_cexp_quad 0 0 ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) 0
  have hd_ser := hasDerivAt_dual_osc_series (by omega : 1 ≤ P1 + P2) hβ γ c0 0 0
  have hd := (hd_pre.fun_mul hd_ser).div_const (ZVillainPer (P1 + P2) β γ : ℂ)
  have hval : (Complex.exp (0 + 0 * ((0 : ℝ) : ℂ) +
        (P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * ((0 : ℝ) : ℂ) ^ 2) *
        (0 + 2 * ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) * ((0 : ℝ) : ℂ)) *
        (∑' n : ℤ, ((villainMode β n γ) ^ (P1 + P2) : ℂ) *
          ((Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ)) ^ 0) *
          Complex.exp (Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ) * ((0 : ℝ) : ℂ))) +
      Complex.exp (0 + 0 * ((0 : ℝ) : ℂ) +
        (P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * ((0 : ℝ) : ℂ) ^ 2) *
        (∑' n : ℤ, ((villainMode β n γ) ^ (P1 + P2) : ℂ) *
          ((Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ)) ^ 1) *
          Complex.exp (Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ) * ((0 : ℝ) : ℂ)))) /
      (ZVillainPer (P1 + P2) β γ : ℂ) =
      (∑' n : ℤ, ((villainMode β n γ) ^ (P1 + P2) : ℂ) *
        (-Complex.I * ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) *
          (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ))) / (ZVillainPer (P1 + P2) β γ : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_add, zero_pow (by decide : 2 ≠ 0),
      Complex.exp_zero, zero_mul, one_mul, pow_one, mul_one]
    refine congrArg (· / (ZVillainPer (P1 + P2) β γ : ℂ)) ?_
    refine tsum_congr fun n => ?_; dsimp only [c0]; push_cast; ring
  rwa [hval] at hd

/-- Exact second `J`-derivative of `EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ))` at `J = 0`
(`1 ≤ P1, 1 ≤ P2, β > 0`). -/
theorem hasSecondDerivAt_EWindowFull_chargeSource {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    HasDerivAt (deriv (fun J : ℝ => EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ))))
      ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) +
        (∑' n : ℤ, ((villainMode β n γ) ^ (P1 + P2) : ℂ) *
          ((-Complex.I * ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) *
            (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ)) ^ 2)) / (ZVillainPer (P1 + P2) β γ : ℂ))
      0 := by
  let c0 : ℝ := -((P1 : ℝ) / (2 * Real.pi * β))
  let S0 : ℝ → ℂ := fun J => ∑' n : ℤ, ((villainMode β n γ) ^ (P1 + P2) : ℂ) *
    ((Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ)) ^ 0) *
    Complex.exp (Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ) * (J : ℂ))
  let S1 : ℝ → ℂ := fun J => ∑' n : ℤ, ((villainMode β n γ) ^ (P1 + P2) : ℂ) *
    ((Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ)) ^ 1) *
    Complex.exp (Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ) * (J : ℂ))
  let S2 : ℝ → ℂ := fun J => ∑' n : ℤ, ((villainMode β n γ) ^ (P1 + P2) : ℂ) *
    ((Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ)) ^ 2) *
    Complex.exp (Complex.I * ((c0 * ((n : ℝ) - γ / (2 * Real.pi)) : ℝ) : ℂ) * (J : ℂ))
  let E0 : ℝ → ℂ := fun J => Complex.exp (0 + 0 * (J : ℂ) +
    ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) * (J : ℂ) ^ 2)
  have hfun : (fun J : ℝ => EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ))) =
      (fun J : ℝ => E0 J * S0 J / (ZVillainPer (P1 + P2) β γ : ℂ)) := by
    ext J; rw [EWindowFull_chargeSource_eq hP1 hP2 hβ γ J]
    dsimp only [E0, S0]
    refine congrArg (· / (ZVillainPer (P1 + P2) β γ : ℂ)) (congrArg₂ (· * ·) ?_ ?_)
    · apply congrArg Complex.exp; ring
    · refine tsum_congr fun n => ?_
      rw [pow_zero, mul_one]
      refine congrArg (((villainMode β n γ) ^ (P1 + P2) : ℂ) * ·) ?_
      apply congrArg Complex.exp; dsimp only [c0]; push_cast; ring
  have hd1_eq : deriv (fun J : ℝ => EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ))) =
      (fun J : ℝ => (E0 J * (2 * ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) * (J : ℂ)) * S0 J +
        E0 J * S1 J) / (ZVillainPer (P1 + P2) β γ : ℂ)) := by
    ext J; rw [hfun]
    have hdE : HasDerivAt E0 (E0 J * (0 + 2 * ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) * (J : ℂ))) J :=
      hasDerivAt_cexp_quad 0 0 ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) J
    have hdS : HasDerivAt S0 (S1 J) J := hasDerivAt_dual_osc_series (by omega : 1 ≤ P1 + P2) hβ γ c0 0 J
    have hd := (hdE.fun_mul hdS).div_const (ZVillainPer (P1 + P2) β γ : ℂ)
    rw [hd.deriv]; simp only [zero_add]
  rw [hd1_eq]
  have hofR : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
  have hdE0 : HasDerivAt E0 0 0 := by
    simpa [E0] using hasDerivAt_cexp_quad 0 0 ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) 0
  have hdlin : HasDerivAt (fun J : ℝ => 2 * ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) * (J : ℂ))
      (2 * ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))) 0 := by
    simpa [mul_one] using hofR.const_mul (2 * ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))))
  have hdS0 : HasDerivAt S0 (S1 0) 0 := hasDerivAt_dual_osc_series (by omega : 1 ≤ P1 + P2) hβ γ c0 0 0
  have hdS1 : HasDerivAt S1 (S2 0) 0 := hasDerivAt_dual_osc_series (by omega : 1 ≤ P1 + P2) hβ γ c0 1 0
  have hterm1 := (hdE0.fun_mul hdlin).fun_mul hdS0
  have hterm2 := hdE0.fun_mul hdS1
  have hd := (hterm1.fun_add hterm2).div_const (ZVillainPer (P1 + P2) β γ : ℂ)
  have hS0_0 : S0 0 = (ZVillainPer (P1 + P2) β γ : ℂ) := by
    dsimp only [S0]; unfold ZVillainPer; rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => by simp
  have hZ_ne : (ZVillainPer (P1 + P2) β γ : ℂ) ≠ 0 := by
    exact_mod_cast (ZVillainPer_pos (by omega : 1 ≤ P1 + P2) hβ γ).ne'
  have hS2_0 : S2 0 = ∑' n : ℤ, ((villainMode β n γ) ^ (P1 + P2) : ℂ) *
      ((-Complex.I * ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) *
        (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ)) ^ 2) := by
    dsimp only [S2]
    refine tsum_congr fun n => ?_
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    congr 1; dsimp only [c0]; push_cast; ring
  have hE0_0 : E0 0 = 1 := by dsimp only [E0]; simp
  have hval : ((0 * (2 * ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) * ((0 : ℝ) : ℂ)) +
          E0 0 * (2 * ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))))) * S0 0 +
        E0 0 * (2 * ((P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) * ((0 : ℝ) : ℂ)) * S1 0 +
        (0 * S1 0 + E0 0 * S2 0)) / (ZVillainPer (P1 + P2) β γ : ℂ) =
      (P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) + S2 0 / (ZVillainPer (P1 + P2) β γ : ℂ) := by
    rw [hE0_0, hS0_0]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, add_zero, one_mul]
    rw [add_div, mul_div_cancel_right₀ _ hZ_ne]; ring
  rw [hval, hS2_0] at hd
  exact hd

/-- Helper: `|(n : ℝ) - r| ≤ (1 + |r|) * exp(|n|)`. -/
lemma abs_sub_le_exp (r : ℝ) (n : ℤ) :
    |(n : ℝ) - r| ≤ (1 + |r|) * Real.exp ((n - 0).natAbs : ℝ) := by
  have hna : ((n - 0).natAbs : ℝ) = |(n : ℝ)| := by simp
  rw [hna]
  have h1 : |(n : ℝ)| ≤ Real.exp |(n : ℝ)| := le_trans (by linarith) (Real.add_one_le_exp |(n : ℝ)|)
  have h2 : (1 : ℝ) ≤ Real.exp |(n : ℝ)| := Real.one_le_exp (abs_nonneg _)
  calc |(n : ℝ) - r| ≤ |(n : ℝ)| + |r| := abs_sub _ _
    _ ≤ Real.exp |(n : ℝ)| + |r| * Real.exp |(n : ℝ)| := by nlinarith [abs_nonneg r]
    _ = (1 + |r|) * Real.exp |(n : ℝ)| := by ring

/-- **Order 1 window-source first derivative commutes with `P2 → ∞` on `γ ∈ (-π, π)` (`1 ≤ P1, β > 0`):**
converges to `I * P1 * γ / (4 π² β)`. -/
theorem tendsto_deriv_EWindowFull_chargeSource {P1 : ℕ} (hP1 : 1 ≤ P1) {β γ : ℝ} (hβ : 0 < β)
    (hlo : -Real.pi < γ) (hhi : γ < Real.pi) :
    Tendsto (fun P2 : ℕ => deriv (fun J : ℝ => EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ))) 0)
      atTop (𝓝 (Complex.I * (P1 : ℂ) * (γ : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))) := by
  have hgap : 0 < (1 - |γ| / Real.pi) / (2 * β) := by
    have habs : |γ| < Real.pi := abs_lt.mpr ⟨hlo, hhi⟩
    exact div_pos (by linarith [(div_lt_one Real.pi_pos).mpr habs]) (by positivity)
  let w : ℤ → ℂ := fun n =>
    -Complex.I * ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) * (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ)
  let M : ℝ := ((P1 : ℝ) / (2 * Real.pi * β)) * (1 + |γ / (2 * Real.pi)|)
  have hw : ∀ n : ℤ, ‖w n‖ ≤ M * Real.exp ((1 : ℝ) * ((n - 0).natAbs : ℝ)) := by
    intro n; dsimp only [w, M]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      one_mul]
    have hcoeff : ‖(P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))‖ = (P1 : ℝ) / (2 * Real.pi * β) := by
      have : ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) = (((P1 : ℝ) / (2 * Real.pi * β) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hcoeff]
    calc ((P1 : ℝ) / (2 * Real.pi * β)) * |(n : ℝ) - γ / (2 * Real.pi)|
        ≤ ((P1 : ℝ) / (2 * Real.pi * β)) * ((1 + |γ / (2 * Real.pi)|) * Real.exp ((n - 0).natAbs : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_sub_le_exp _ n) (by positivity)
      _ = _ := by ring
  have hnum_P := tendsto_dual_weighted_sum_div_of_gap hβ γ 0 {0} (by positivity : 0 ≤ M) hgap hw
    (mode_gap_of_mem_Ioo hβ hlo hhi)
  have hnum_shift : Tendsto (fun P2 : ℕ =>
      (∑' n : ℤ, w n * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ))
      atTop (𝓝 (w 0)) := by
    have hcomp := hnum_P.comp (tendsto_add_const_left_nat P1)
    have hsub : Tendsto (fun P2 : ℕ =>
        (∑' n : ℤ, w n * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ) - w 0)
        atTop (𝓝 0) :=
      hcomp.congr fun P2 => by
        dsimp only [Function.comp_def]
        rw [Finset.sum_singleton, div_self (villainMode_pos hβ 0 γ).ne', one_pow, Complex.ofReal_one, mul_one]
    simpa using hsub.add_const (w 0)
  have hden_P := tendsto_dual_weighted_sum_div_of_gap hβ γ 0 {0} (w := fun _ => (1 : ℂ))
    (M := 1) (a := 0) zero_le_one hgap (fun _ => by simp) (mode_gap_of_mem_Ioo hβ hlo hhi)
  have hden_shift : Tendsto (fun P2 : ℕ =>
      (∑' n : ℤ, (1 : ℂ) * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ))
      atTop (𝓝 1) := by
    have hcomp := hden_P.comp (tendsto_add_const_left_nat P1)
    have hsub : Tendsto (fun P2 : ℕ =>
        (∑' n : ℤ, (1 : ℂ) * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ) - 1)
        atTop (𝓝 0) :=
      hcomp.congr fun P2 => by
        dsimp only [Function.comp_def]
        rw [Finset.sum_singleton, div_self (villainMode_pos hβ 0 γ).ne', one_pow, Complex.ofReal_one, mul_one]
    simpa using hsub.add_const 1
  have hrew : ∀ᶠ P2 : ℕ in atTop,
      deriv (fun J : ℝ => EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ))) 0 =
        ((∑' n : ℤ, w n * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ)) /
        ((∑' n : ℤ, (1 : ℂ) * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ)) := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    rw [(hasDerivAt_EWindowFull_chargeSource hP1 hP2 hβ γ).deriv]
    have hlam_ne : ((villainMode β 0 γ) ^ (P1 + P2) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (villainMode_pos hβ 0 γ) (P1 + P2)).ne'
    rw [div_div_div_cancel_right₀ hlam_ne]
    congr 1
    · refine tsum_congr fun n => ?_; dsimp only [w]; ring
    · unfold ZVillainPer; rw [Complex.ofReal_tsum]; refine tsum_congr fun n => by simp
  rw [tendsto_congr' hrew]
  have hdiv := hnum_shift.div hden_shift one_ne_zero
  have hlim : w 0 / 1 = Complex.I * (P1 : ℂ) * (γ : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) := by
    rw [div_one]; dsimp only [w]; push_cast
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hβC, hpiC]; ring
  rwa [hlim] at hdiv

/-- **Order 1 window-source second derivative commutes with `P2 → ∞` on `γ ∈ (-π, π)` (`1 ≤ P1, β > 0`):**
converges to `P1 / (4 π² β) - P1² γ² / (16 π⁴ β²)`. -/
theorem tendsto_secondDeriv_EWindowFull_chargeSource {P1 : ℕ} (hP1 : 1 ≤ P1) {β γ : ℝ} (hβ : 0 < β)
    (hlo : -Real.pi < γ) (hhi : γ < Real.pi) :
    Tendsto (fun P2 : ℕ =>
      deriv (deriv (fun J : ℝ => EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ)))) 0)
      atTop
      (𝓝 ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) -
        (P1 : ℂ) ^ 2 * (γ : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 4 * (β : ℂ) ^ 2))) := by
  have hgap : 0 < (1 - |γ| / Real.pi) / (2 * β) := by
    have habs : |γ| < Real.pi := abs_lt.mpr ⟨hlo, hhi⟩
    exact div_pos (by linarith [(div_lt_one Real.pi_pos).mpr habs]) (by positivity)
  let w : ℤ → ℂ := fun n =>
    (-Complex.I * ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) * (((n : ℝ) - γ / (2 * Real.pi) : ℝ) : ℂ)) ^ 2
  let M : ℝ := (((P1 : ℝ) / (2 * Real.pi * β)) * (1 + |γ / (2 * Real.pi)|)) ^ 2
  have hw : ∀ n : ℤ, ‖w n‖ ≤ M * Real.exp ((2 : ℝ) * ((n - 0).natAbs : ℝ)) := by
    intro n; dsimp only [w, M]
    rw [norm_pow, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcoeff : ‖(P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))‖ = (P1 : ℝ) / (2 * Real.pi * β) := by
      have : ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) = (((P1 : ℝ) / (2 * Real.pi * β) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hcoeff]
    have h1 : ((P1 : ℝ) / (2 * Real.pi * β)) * |(n : ℝ) - γ / (2 * Real.pi)| ≤
        ((P1 : ℝ) / (2 * Real.pi * β)) * (1 + |γ / (2 * Real.pi)|) * Real.exp ((n - 0).natAbs : ℝ) := by
      calc ((P1 : ℝ) / (2 * Real.pi * β)) * |(n : ℝ) - γ / (2 * Real.pi)|
          ≤ ((P1 : ℝ) / (2 * Real.pi * β)) * ((1 + |γ / (2 * Real.pi)|) * Real.exp ((n - 0).natAbs : ℝ)) :=
            mul_le_mul_of_nonneg_left (abs_sub_le_exp _ n) (by positivity)
        _ = _ := by ring
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    conv_rhs at hsq => rw [mul_pow, ← Real.exp_natCast_mul]
    simpa using hsq
  have hnum_P := tendsto_dual_weighted_sum_div_of_gap hβ γ 0 {0} (by positivity : 0 ≤ M) hgap hw
    (mode_gap_of_mem_Ioo hβ hlo hhi)
  have hnum_shift : Tendsto (fun P2 : ℕ =>
      (∑' n : ℤ, w n * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ))
      atTop (𝓝 (w 0)) := by
    have hcomp := hnum_P.comp (tendsto_add_const_left_nat P1)
    have hsub : Tendsto (fun P2 : ℕ =>
        (∑' n : ℤ, w n * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ) - w 0)
        atTop (𝓝 0) :=
      hcomp.congr fun P2 => by
        dsimp only [Function.comp_def]
        rw [Finset.sum_singleton, div_self (villainMode_pos hβ 0 γ).ne', one_pow, Complex.ofReal_one, mul_one]
    simpa using hsub.add_const (w 0)
  have hden_P := tendsto_dual_weighted_sum_div_of_gap hβ γ 0 {0} (w := fun _ => (1 : ℂ))
    (M := 1) (a := 0) zero_le_one hgap (fun _ => by simp) (mode_gap_of_mem_Ioo hβ hlo hhi)
  have hden_shift : Tendsto (fun P2 : ℕ =>
      (∑' n : ℤ, (1 : ℂ) * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ))
      atTop (𝓝 1) := by
    have hcomp := hden_P.comp (tendsto_add_const_left_nat P1)
    have hsub : Tendsto (fun P2 : ℕ =>
        (∑' n : ℤ, (1 : ℂ) * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ) - 1)
        atTop (𝓝 0) :=
      hcomp.congr fun P2 => by
        dsimp only [Function.comp_def]
        rw [Finset.sum_singleton, div_self (villainMode_pos hβ 0 γ).ne', one_pow, Complex.ofReal_one, mul_one]
    simpa using hsub.add_const 1
  have hrew : ∀ᶠ P2 : ℕ in atTop,
      deriv (deriv (fun J : ℝ => EWindowFull P1 P2 β γ (chargeSourceObs P1 (J : ℂ)))) 0 =
        (P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) +
          ((∑' n : ℤ, w n * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ)) /
          ((∑' n : ℤ, (1 : ℂ) * ((villainMode β n γ) ^ (P1 + P2) : ℂ)) / ((villainMode β 0 γ) ^ (P1 + P2) : ℂ)) := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    rw [(hasSecondDerivAt_EWindowFull_chargeSource hP1 hP2 hβ γ).deriv]
    have hlam_ne : ((villainMode β 0 γ) ^ (P1 + P2) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (villainMode_pos hβ 0 γ) (P1 + P2)).ne'
    rw [div_div_div_cancel_right₀ hlam_ne]
    refine congrArg (_ + ·) (congrArg₂ (· / ·) ?_ ?_)
    · refine tsum_congr fun n => ?_; dsimp only [w]; ring
    · unfold ZVillainPer; rw [Complex.ofReal_tsum]; refine tsum_congr fun n => by simp
  rw [tendsto_congr' hrew]
  have hdiv := (hnum_shift.div hden_shift one_ne_zero).const_add ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))
  have hlim : (P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) + w 0 / 1 =
      (P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) -
        (P1 : ℂ) ^ 2 * (γ : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 4 * (β : ℂ) ^ 2) := by
    rw [div_one]; dsimp only [w]; push_cast
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [mul_pow, neg_sq, Complex.I_sq]
    field_simp [hβC, hpiC]; ring
  rwa [hlim] at hdiv

/-- **Order 1 window-source derivatives STILL commute with `P2 → ∞` at degenerate `γ = π` (`1 ≤ P1, β > 0`):**
the first derivative is `0` identically for all `P2 ≥ 1`, and the second derivative converges to
`P1 / (4 π² β) - P1² / (16 π² β²)` (which is strictly negative when `P1 > 4 β`). -/
theorem tendsto_deriv_and_secondDeriv_EWindowFull_chargeSource_pi {P1 : ℕ} (hP1 : 1 ≤ P1)
    {β : ℝ} (hβ : 0 < β) :
    (∀ P2 : ℕ, 1 ≤ P2 →
      deriv (fun J : ℝ => EWindowFull P1 P2 β Real.pi (chargeSourceObs P1 (J : ℂ))) 0 = 0) ∧
    Tendsto (fun P2 : ℕ =>
      deriv (deriv (fun J : ℝ => EWindowFull P1 P2 β Real.pi (chargeSourceObs P1 (J : ℂ)))) 0)
      atTop
      (𝓝 ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) -
        (P1 : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 2 * (β : ℂ) ^ 2))) := by
  have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  have hsymm : ∀ n : ℤ, villainMode β (1 - n) Real.pi = villainMode β n Real.pi := by
    intro n; unfold villainMode; congr 2; congr 1
    rw [hhalf]; push_cast; ring
  constructor
  · intro P2 hP2
    rw [(hasDerivAt_EWindowFull_chargeSource hP1 hP2 hβ Real.pi).deriv]
    have hnum0 : (∑' n : ℤ, ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ) *
        (-Complex.I * ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) *
          (((n : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ))) = 0 := by
      let e : ℤ ≃ ℤ := Equiv.subLeft (1 : ℤ)
      have heq : (∑' n : ℤ, ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ) *
            (-Complex.I * ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) *
              (((n : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ))) =
          -(∑' n : ℤ, ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ) *
            (-Complex.I * ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) *
              (((n : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ))) := by
        conv_lhs => rw [← Equiv.tsum_eq e]
        rw [← tsum_neg]
        refine tsum_congr fun n => ?_
        simp only [e, Equiv.subLeft_apply]
        rw [hsymm n, hhalf]; push_cast; ring
      linear_combination heq / 2
    rw [hnum0, zero_div]
  · have hgap : 0 < 1 / (2 * β) := by positivity
    have hmode01 : villainMode β 1 Real.pi = villainMode β 0 Real.pi := by simpa using hsymm 0
    let w : ℤ → ℂ := fun n =>
      (-Complex.I * ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) *
        (((n : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ)) ^ 2
    let M : ℝ := (((P1 : ℝ) / (2 * Real.pi * β)) * (1 + |Real.pi / (2 * Real.pi)|)) ^ 2
    have hw : ∀ n : ℤ, ‖w n‖ ≤ M * Real.exp ((2 : ℝ) * ((n - 0).natAbs : ℝ)) := by
      intro n; dsimp only [w, M]
      rw [norm_pow, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcoeff : ‖(P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))‖ = (P1 : ℝ) / (2 * Real.pi * β) := by
        have : ((P1 : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) = (((P1 : ℝ) / (2 * Real.pi * β) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hcoeff]
      have h1 : ((P1 : ℝ) / (2 * Real.pi * β)) * |(n : ℝ) - Real.pi / (2 * Real.pi)| ≤
          ((P1 : ℝ) / (2 * Real.pi * β)) * (1 + |Real.pi / (2 * Real.pi)|) * Real.exp ((n - 0).natAbs : ℝ) := by
        calc ((P1 : ℝ) / (2 * Real.pi * β)) * |(n : ℝ) - Real.pi / (2 * Real.pi)|
            ≤ ((P1 : ℝ) / (2 * Real.pi * β)) * ((1 + |Real.pi / (2 * Real.pi)|) * Real.exp ((n - 0).natAbs : ℝ)) :=
              mul_le_mul_of_nonneg_left (abs_sub_le_exp _ n) (by positivity)
          _ = _ := by ring
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      conv_rhs at hsq => rw [mul_pow, ← Real.exp_natCast_mul]
      simpa using hsq
    have hnum_P := tendsto_dual_weighted_sum_div_of_gap hβ Real.pi 0 {0, 1} (by positivity : 0 ≤ M)
      hgap hw (mode_gap_at_pi hβ)
    have hnum_shift : Tendsto (fun P2 : ℕ =>
        (∑' n : ℤ, w n * ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ)) /
          ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ))
        atTop (𝓝 (w 0 + w 1)) := by
      have hcomp := hnum_P.comp (tendsto_add_const_left_nat P1)
      have hsub : Tendsto (fun P2 : ℕ =>
          (∑' n : ℤ, w n * ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ)) /
            ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ) - (w 0 + w 1))
          atTop (𝓝 0) :=
        hcomp.congr fun P2 => by
          dsimp only [Function.comp_def]
          rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), hmode01,
            div_self (villainMode_pos hβ 0 Real.pi).ne', one_pow, Complex.ofReal_one, mul_one, mul_one]
      simpa using hsub.add_const (w 0 + w 1)
    have hden_P := tendsto_dual_weighted_sum_div_of_gap hβ Real.pi 0 {0, 1} (w := fun _ => (1 : ℂ))
      (M := 1) (a := 0) zero_le_one hgap (fun _ => by simp) (mode_gap_at_pi hβ)
    have hden_shift : Tendsto (fun P2 : ℕ =>
        (∑' n : ℤ, (1 : ℂ) * ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ)) /
          ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ))
        atTop (𝓝 2) := by
      have hcomp := hden_P.comp (tendsto_add_const_left_nat P1)
      have hsub : Tendsto (fun P2 : ℕ =>
          (∑' n : ℤ, (1 : ℂ) * ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ)) /
            ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ) - 2)
          atTop (𝓝 0) :=
        hcomp.congr fun P2 => by
          dsimp only [Function.comp_def]
          rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), hmode01,
            div_self (villainMode_pos hβ 0 Real.pi).ne', one_pow, Complex.ofReal_one, mul_one,
            show (1 : ℂ) + 1 = 2 by norm_num]
      simpa using hsub.add_const 2
    have hrew : ∀ᶠ P2 : ℕ in atTop,
        deriv (deriv (fun J : ℝ => EWindowFull P1 P2 β Real.pi (chargeSourceObs P1 (J : ℂ)))) 0 =
          (P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) +
            ((∑' n : ℤ, w n * ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ)) /
              ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ)) /
            ((∑' n : ℤ, (1 : ℂ) * ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ)) /
              ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ)) := by
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      rw [(hasSecondDerivAt_EWindowFull_chargeSource hP1 hP2 hβ Real.pi).deriv]
      have hlam_ne : ((villainMode β 0 Real.pi) ^ (P1 + P2) : ℂ) ≠ 0 := by
        exact_mod_cast (pow_pos (villainMode_pos hβ 0 Real.pi) (P1 + P2)).ne'
      rw [div_div_div_cancel_right₀ hlam_ne]
      refine congrArg (_ + ·) (congrArg₂ (· / ·) ?_ ?_)
      · refine tsum_congr fun n => ?_; dsimp only [w]; ring
      · unfold ZVillainPer; rw [Complex.ofReal_tsum]; refine tsum_congr fun n => by simp
    rw [tendsto_congr' hrew]
    have hdiv := (hnum_shift.div hden_shift (by norm_num : (2 : ℂ) ≠ 0)).const_add
      ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))
    have hlim : (P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) + (w 0 + w 1) / 2 =
        (P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) -
          (P1 : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 2 * (β : ℂ) ^ 2) := by
      dsimp only [w]; rw [hhalf]; push_cast
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp only [mul_pow, neg_sq, Complex.I_sq]
      field_simp [hβC, hpiC]; ring
    rwa [hlim] at hdiv

/-- **Real-axis zero of `ZWindowFull` at `γ = π` and nonzero real source `J_r = (2 π² β / P1) * (2 r + 1)`
(`1 ≤ P1, 1 ≤ P2, β > 0, r : ℤ`):** BOTH the exact finite-volume `ZWindowFull` (for every `P2 ≥ 1`)
AND the limiting ratio `exp(P1 J_r² / (8 π² β)) * cos(P1 J_r / (4 π β))` vanish identically,
breaking log-derivative invertibility at nonzero real `J_r`. -/
theorem ZWindowFull_pi_chargeSource_eq_zero_at_odd_pole {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (r : ℤ) :
    let Jr : ℝ := (2 * Real.pi ^ 2 * β / (P1 : ℝ)) * (2 * (r : ℝ) + 1)
    ZWindowFull P1 P2 β Real.pi (chargeSourceObs P1 (Jr : ℂ)) = 0 ∧
    Complex.exp ((P1 : ℂ) * (Jr : ℂ) ^ 2 / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) *
      Complex.cos ((P1 : ℂ) * (Jr : ℂ) / (4 * (Real.pi : ℂ) * (β : ℂ))) = 0 := by
  intro Jr
  have hP1pos : (0 : ℝ) < P1 := by exact_mod_cast (by omega : 0 < P1)
  have hP1C : (P1 : ℂ) ≠ 0 := by exact_mod_cast hP1pos.ne'
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  have hsymm : ∀ n : ℤ, villainMode β (1 - n) Real.pi = villainMode β n Real.pi := by
    intro n; unfold villainMode; congr 2; congr 1; rw [hhalf]; push_cast; ring
  constructor
  · unfold chargeSourceObs
    rw [ZWindowFull_expObs_eq_dual hP1 hP2 hβ Real.pi (chargeSourceCoupling P1 (Jr : ℂ)),
      cSqSum_chargeSource, cSum_chargeSource]
    let e : ℤ ≃ ℤ := Equiv.subLeft (1 : ℤ)
    have hpair : ∀ n : ℤ,
        Complex.exp (-Complex.I * ((P1 : ℂ) * (Jr : ℂ) / (2 * (Real.pi : ℂ)) / (β : ℂ)) *
          ((((1 - n : ℤ) : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ)) =
        -Complex.exp (-Complex.I * ((P1 : ℂ) * (Jr : ℂ) / (2 * (Real.pi : ℂ)) / (β : ℂ)) *
          (((n : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ)) := by
      intro n
      have harg_diff : -Complex.I * ((P1 : ℂ) * (Jr : ℂ) / (2 * (Real.pi : ℂ)) / (β : ℂ)) *
            ((((1 - n : ℤ) : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ) =
          -Complex.I * ((P1 : ℂ) * (Jr : ℂ) / (2 * (Real.pi : ℂ)) / (β : ℂ)) *
            (((n : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ) +
          (((((2 * n - 1) * (2 * r + 1) : ℤ) : ℂ)) * (Real.pi : ℂ) * Complex.I) := by
        dsimp only [Jr]; rw [hhalf]; push_cast; field_simp [hP1C, hβC, hpiC]; ring
      rw [harg_diff, Complex.exp_add]
      have hodd : Complex.exp (((((2 * n - 1) * (2 * r + 1) : ℤ) : ℂ)) * (Real.pi : ℂ) * Complex.I) = -1 := by
        have hk : (2 * n - 1) * (2 * r + 1) = 2 * (2 * n * r + n - r - 1) + 1 := by ring
        rw [hk]
        have hsp : ((((2 * (2 * n * r + n - r - 1) + 1 : ℤ) : ℂ)) * (Real.pi : ℂ) * Complex.I) =
            ((2 * n * r + n - r - 1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
          push_cast; ring
        rw [hsp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
      rw [hodd]; ring
    have heq : (∑' n : ℤ, ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ) *
          Complex.exp ((P1 : ℂ) * (Jr : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2) / (2 * (β : ℂ)) -
            Complex.I * ((P1 : ℂ) * (Jr : ℂ) / (2 * (Real.pi : ℂ)) / (β : ℂ)) *
              (((n : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ))) =
        -(∑' n : ℤ, ((villainMode β n Real.pi) ^ (P1 + P2) : ℂ) *
          Complex.exp ((P1 : ℂ) * (Jr : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2) / (2 * (β : ℂ)) -
            Complex.I * ((P1 : ℂ) * (Jr : ℂ) / (2 * (Real.pi : ℂ)) / (β : ℂ)) *
              (((n : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ))) := by
      conv_lhs => rw [← Equiv.tsum_eq e]
      rw [← tsum_neg]
      refine tsum_congr fun n => ?_
      simp only [e, Equiv.subLeft_apply]
      have hneg_l : (P1 : ℂ) * (Jr : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2) / (2 * (β : ℂ)) -
          Complex.I * ((P1 : ℂ) * (Jr : ℂ) / (2 * (Real.pi : ℂ)) / (β : ℂ)) *
            ((((1 - n : ℤ) : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ) =
          (P1 : ℂ) * (Jr : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2) / (2 * (β : ℂ)) +
          (-Complex.I * ((P1 : ℂ) * (Jr : ℂ) / (2 * (Real.pi : ℂ)) / (β : ℂ)) *
            ((((1 - n : ℤ) : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ)) := by ring
      have hneg_r : (P1 : ℂ) * (Jr : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2) / (2 * (β : ℂ)) -
          Complex.I * ((P1 : ℂ) * (Jr : ℂ) / (2 * (Real.pi : ℂ)) / (β : ℂ)) *
            (((n : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ) =
          (P1 : ℂ) * (Jr : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2) / (2 * (β : ℂ)) +
          (-Complex.I * ((P1 : ℂ) * (Jr : ℂ) / (2 * (Real.pi : ℂ)) / (β : ℂ)) *
            (((n : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ)) := by ring
      rw [hsymm n, hneg_l, hneg_r, Complex.exp_add, Complex.exp_add, hpair n]; ring
    linear_combination heq / 2
  · have harg : (P1 : ℂ) * (Jr : ℂ) / (4 * (Real.pi : ℂ) * (β : ℂ)) =
        (((r : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) := by
      dsimp only [Jr]; push_cast; field_simp [hP1C, hβC, hpiC]; ring
    rw [harg, ← Complex.ofReal_cos, Real.cos_eq_zero_iff.mpr ⟨r, by ring⟩, Complex.ofReal_zero, mul_zero]

/-- Finite-volume free energy density `freeEnergyPer P β γ = -(1 / P) * log (ZVillainPer P β γ)`. -/
def freeEnergyPer (P : ℕ) (β γ : ℝ) : ℝ :=
  -(1 / (P : ℝ)) * Real.log (ZVillainPer P β γ)

/-- Exact `γ`-derivative of `ZVillainPer P β γ` (`1 ≤ P, β > 0`). -/
theorem hasDerivAt_ZVillainPer {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    HasDerivAt (fun t : ℝ => ZVillainPer P β t)
      (∑' n : ℤ, (P : ℝ) * (villainMode β n γ) ^ P * (((n : ℝ) - γ / (2 * Real.pi)) / (2 * Real.pi * β)))
      γ := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hpre : 0 < (1 / Real.sqrt (2 * Real.pi * β)) ^ P :=
    pow_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) P
  -- Uniform summable bound on `Metric.ball γ 1`
  let R : ℝ := |γ| / (2 * Real.pi) + 1 / (2 * Real.pi) + 1
  let u : ℤ → ℝ := fun n =>
    (P : ℝ) / (2 * Real.pi * β) * (1 + R) * (1 / Real.sqrt (2 * Real.pi * β)) ^ P *
      Real.exp (((P : ℝ) / (2 * β)) * R ^ 2 + 1 / (4 * ((P : ℝ) / (8 * β)))) *
      Real.exp (-((P : ℝ) / (8 * β)) * (n : ℝ) ^ 2)
  have hu : Summable u := (summable_exp_neg_mul_int_sq (by positivity : 0 < (P : ℝ) / (8 * β))).mul_left _
  have hmem : γ ∈ Metric.ball γ 1 := Metric.mem_ball_self one_pos
  have hder := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball γ 1).isPreconnected
    (g := fun n t => (villainMode β n t) ^ P)
    (g' := fun n t => (P : ℝ) * (villainMode β n t) ^ P * (((n : ℝ) - t / (2 * Real.pi)) / (2 * Real.pi * β)))
    (fun n t _ => by
      have hv : (fun s : ℝ => (villainMode β n s) ^ P) =
          (fun s : ℝ => (1 / Real.sqrt (2 * Real.pi * β)) ^ P *
            Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - s / (2 * Real.pi)) ^ 2)) := by
        ext s; unfold villainMode; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
      rw [hv]
      have hlin : HasDerivAt (fun s : ℝ => (n : ℝ) - s / (2 * Real.pi)) (-(1 / (2 * Real.pi))) t := by
        simpa [zero_sub] using (hasDerivAt_const t (n : ℝ)).fun_sub ((hasDerivAt_id' t).div_const (2 * Real.pi))
      have hsq : HasDerivAt (fun s : ℝ => ((n : ℝ) - s / (2 * Real.pi)) ^ 2)
          (2 * ((n : ℝ) - t / (2 * Real.pi)) * (-(1 / (2 * Real.pi)))) t := by
        simpa [pow_one] using hlin.fun_pow 2
      have hexp := (hsq.const_mul (-((P : ℝ) / (2 * β)))).exp.const_mul ((1 / Real.sqrt (2 * Real.pi * β)) ^ P)
      have hval : (1 / Real.sqrt (2 * Real.pi * β)) ^ P *
          (Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - t / (2 * Real.pi)) ^ 2) *
            (-((P : ℝ) / (2 * β)) * (2 * ((n : ℝ) - t / (2 * Real.pi)) * (-(1 / (2 * Real.pi)))))) =
          (P : ℝ) * ((1 / Real.sqrt (2 * Real.pi * β)) ^ P *
            Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - t / (2 * Real.pi)) ^ 2)) *
            (((n : ℝ) - t / (2 * Real.pi)) / (2 * Real.pi * β)) := by
        field_simp [hβ.ne', Real.pi_ne_zero]
      rw [hval] at hexp
      convert hexp using 1
      unfold villainMode; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring)
    (fun n t ht => by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht_abs : |t / (2 * Real.pi)| ≤ R := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have h1 : |t| ≤ |γ| + 1 := by
          calc |t| = |(t - γ) + γ| := by ring_nf
            _ ≤ |t - γ| + |γ| := abs_add_le _ _
            _ ≤ 1 + |γ| := by linarith
            _ = |γ| + 1 := by ring
        dsimp only [R]
        have h2 : |t| / (2 * Real.pi) ≤ |γ| / (2 * Real.pi) + 1 / (2 * Real.pi) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right h1 (by positivity)
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hPpos,
        abs_of_nonneg (pow_nonneg (villainMode_pos hβ n t).le P), abs_div,
        abs_of_pos (by positivity : 0 < 2 * Real.pi * β)]
      have hnt : |(n : ℝ) - t / (2 * Real.pi)| ≤ (1 + R) * Real.exp |(n : ℝ)| := by
        have h1 : |(n : ℝ)| ≤ Real.exp |(n : ℝ)| := le_trans (by linarith) (Real.add_one_le_exp |(n : ℝ)|)
        have h2 : (1 : ℝ) ≤ Real.exp |(n : ℝ)| := Real.one_le_exp (abs_nonneg _)
        have hRnn : 0 ≤ R := by dsimp only [R]; positivity
        calc |(n : ℝ) - t / (2 * Real.pi)| ≤ |(n : ℝ)| + |t / (2 * Real.pi)| := abs_sub _ _
          _ ≤ |(n : ℝ)| + R := by linarith
          _ ≤ Real.exp |(n : ℝ)| + R * Real.exp |(n : ℝ)| := by nlinarith
          _ = (1 + R) * Real.exp |(n : ℝ)| := by ring
      have hexp_b : Real.exp |(n : ℝ)| * Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - t / (2 * Real.pi)) ^ 2) ≤
          Real.exp (((P : ℝ) / (2 * β)) * R ^ 2 + 1 / (4 * ((P : ℝ) / (8 * β)))) *
            Real.exp (-((P : ℝ) / (8 * β)) * (n : ℝ) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : (n : ℝ) ^ 2 / 2 - R ^ 2 ≤ ((n : ℝ) - t / (2 * Real.pi)) ^ 2 := by
          have hsq : 0 ≤ ((n : ℝ) - 2 * (t / (2 * Real.pi))) ^ 2 := sq_nonneg _
          have ht2 : (t / (2 * Real.pi)) ^ 2 ≤ R ^ 2 := by
            rw [← sq_abs (t / (2 * Real.pi))]
            exact pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
          nlinarith
        have h2 : -((P : ℝ) / (2 * β)) * ((n : ℝ) - t / (2 * Real.pi)) ^ 2 ≤
            -((P : ℝ) / (4 * β)) * (n : ℝ) ^ 2 + ((P : ℝ) / (2 * β)) * R ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (P : ℝ) / (2 * β))
          have hring : (P : ℝ) / (2 * β) * ((n : ℝ) ^ 2 / 2 - R ^ 2) =
              (P : ℝ) / (4 * β) * (n : ℝ) ^ 2 - (P : ℝ) / (2 * β) * R ^ 2 := by ring
          linarith
        have hc8 : 0 < (P : ℝ) / (8 * β) := by positivity
        have hsq8 : 0 ≤ (Real.sqrt ((P : ℝ) / (8 * β)) * |(n : ℝ)| - 1 / (2 * Real.sqrt ((P : ℝ) / (8 * β)))) ^ 2 :=
          sq_nonneg _
        have hsq8' : (Real.sqrt ((P : ℝ) / (8 * β))) ^ 2 = (P : ℝ) / (8 * β) := Real.sq_sqrt hc8.le
        have hne8 : Real.sqrt ((P : ℝ) / (8 * β)) ≠ 0 := (Real.sqrt_pos.mpr hc8).ne'
        have hn2 : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
        have hexp8 : (Real.sqrt ((P : ℝ) / (8 * β)) * |(n : ℝ)| - 1 / (2 * Real.sqrt ((P : ℝ) / (8 * β)))) ^ 2 =
            ((P : ℝ) / (8 * β)) * (n : ℝ) ^ 2 - |(n : ℝ)| + 1 / (4 * ((P : ℝ) / (8 * β))) := by
          field_simp [hne8, hc8.ne', hβ.ne']; rw [hsq8']; ring_nf; rw [hn2]; field_simp [hβ.ne']
        have hq8 : -((P : ℝ) / (4 * β)) * (n : ℝ) ^ 2 + ((P : ℝ) / (8 * β)) * (n : ℝ) ^ 2 =
            -((P : ℝ) / (8 * β)) * (n : ℝ) ^ 2 := by ring
        linarith
      unfold villainMode
      rw [mul_pow, ← Real.exp_natCast_mul]
      have heq_e : (P : ℝ) * (-(1 / (2 * β)) * ((n : ℝ) - t / (2 * Real.pi)) ^ 2) =
          -((P : ℝ) / (2 * β)) * ((n : ℝ) - t / (2 * Real.pi)) ^ 2 := by ring
      rw [heq_e]
      dsimp only [u]
      have hfac_nn : 0 ≤ (P : ℝ) / (2 * Real.pi * β) * (1 / Real.sqrt (2 * Real.pi * β)) ^ P := by positivity
      calc (P : ℝ) * ((1 / Real.sqrt (2 * Real.pi * β)) ^ P *
              Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - t / (2 * Real.pi)) ^ 2)) *
            (|(n : ℝ) - t / (2 * Real.pi)| / (2 * Real.pi * β))
          = ((P : ℝ) / (2 * Real.pi * β) * (1 / Real.sqrt (2 * Real.pi * β)) ^ P) *
              (|(n : ℝ) - t / (2 * Real.pi)| *
                Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - t / (2 * Real.pi)) ^ 2)) := by ring
        _ ≤ ((P : ℝ) / (2 * Real.pi * β) * (1 / Real.sqrt (2 * Real.pi * β)) ^ P) *
              (((1 + R) * Real.exp |(n : ℝ)|) *
                Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - t / (2 * Real.pi)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnt (Real.exp_pos _).le) hfac_nn
        _ = ((P : ℝ) / (2 * Real.pi * β) * (1 + R) * (1 / Real.sqrt (2 * Real.pi * β)) ^ P) *
              (Real.exp |(n : ℝ)| * Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - t / (2 * Real.pi)) ^ 2)) := by
            ring
        _ ≤ ((P : ℝ) / (2 * Real.pi * β) * (1 + R) * (1 / Real.sqrt (2 * Real.pi * β)) ^ P) *
              (Real.exp (((P : ℝ) / (2 * β)) * R ^ 2 + 1 / (4 * ((P : ℝ) / (8 * β)))) *
                Real.exp (-((P : ℝ) / (8 * β)) * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_b (by dsimp only [R]; positivity)
        _ = _ := by ring)
    hmem (summable_villainMode_pow hP hβ γ) hmem
  exact hder

/-- **Order 1 total-charge source derivative commutes with `P → ∞` on `γ ∈ (-π, π)` (`β > 0`):**
`deriv (freeEnergyPer P β) γ → γ / (4 π² β)`, matching the derivative of `(1/2) log(2πβ) + γ² / (8π²β)`. -/
theorem tendsto_deriv_freeEnergy_order1 {β γ : ℝ} (hβ : 0 < β) (hlo : -Real.pi < γ)
    (hhi : γ < Real.pi) :
    Tendsto (fun P : ℕ => deriv (fun t : ℝ => freeEnergyPer P β t) γ) atTop
      (𝓝 (γ / (4 * Real.pi ^ 2 * β))) := by
  have hrew : ∀ᶠ P : ℕ in atTop,
      deriv (fun t : ℝ => freeEnergyPer P β t) γ =
        -((∑' n : ℤ, (villainMode β n γ) ^ P * (((n : ℝ) - γ / (2 * Real.pi)) / (2 * Real.pi * β))) /
          ZVillainPer P β γ) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    unfold freeEnergyPer
    have hZ_ne : ZVillainPer P β γ ≠ 0 := (ZVillainPer_pos hP hβ γ).ne'
    have hd := ((hasDerivAt_ZVillainPer hP hβ γ).log hZ_ne).const_mul (-(1 / (P : ℝ)))
    rw [hd.deriv]
    have hpull : (∑' n : ℤ, (P : ℝ) * (villainMode β n γ) ^ P *
          (((n : ℝ) - γ / (2 * Real.pi)) / (2 * Real.pi * β))) =
        (P : ℝ) * ∑' n : ℤ, (villainMode β n γ) ^ P * (((n : ℝ) - γ / (2 * Real.pi)) / (2 * Real.pi * β)) := by
      rw [← tsum_mul_left]; refine tsum_congr fun n => by ring
    rw [hpull, mul_div_assoc, ← mul_assoc]
    have hPne : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
    have hneg1 : -(1 / (P : ℝ)) * (P : ℝ) = -1 := by field_simp [hPne]
    rw [hneg1, neg_one_mul]
  rw [tendsto_congr' hrew]
  -- Reuse `tendsto_dual_weighted_sum_div_of_gap` over `ℂ` and project via `Complex.re`
  have hgap : 0 < (1 - |γ| / Real.pi) / (2 * β) := by
    have habs : |γ| < Real.pi := abs_lt.mpr ⟨hlo, hhi⟩
    exact div_pos (by linarith [(div_lt_one Real.pi_pos).mpr habs]) (by positivity)
  let w : ℤ → ℂ := fun n => ((((n : ℝ) - γ / (2 * Real.pi)) / (2 * Real.pi * β) : ℝ) : ℂ)
  let M : ℝ := (1 + |γ / (2 * Real.pi)|) / (2 * Real.pi * β)
  have hw : ∀ n : ℤ, ‖w n‖ ≤ M * Real.exp ((1 : ℝ) * ((n - 0).natAbs : ℝ)) := by
    intro n; dsimp only [w, M]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * β),
      one_mul, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (abs_sub_le_exp _ n) (by positivity)
  have hnum := tendsto_dual_weighted_sum_div_of_gap hβ γ 0 {0} (by positivity : 0 ≤ M) hgap hw
    (mode_gap_of_mem_Ioo hβ hlo hhi)
  have hnum0 : Tendsto (fun P : ℕ =>
      (∑' n : ℤ, w n * ((villainMode β n γ) ^ P : ℂ)) / ((villainMode β 0 γ) ^ P : ℂ))
      atTop (𝓝 (w 0)) := by
    have hsub : Tendsto (fun P : ℕ =>
        (∑' n : ℤ, w n * ((villainMode β n γ) ^ P : ℂ)) / ((villainMode β 0 γ) ^ P : ℂ) - w 0)
        atTop (𝓝 0) :=
      hnum.congr fun P => by
        rw [Finset.sum_singleton, div_self (villainMode_pos hβ 0 γ).ne', one_pow, Complex.ofReal_one, mul_one]
    simpa using hsub.add_const (w 0)
  have hden := tendsto_dual_weighted_sum_div_of_gap hβ γ 0 {0} (w := fun _ => (1 : ℂ))
    (M := 1) (a := 0) zero_le_one hgap (fun _ => by simp) (mode_gap_of_mem_Ioo hβ hlo hhi)
  have hden0 : Tendsto (fun P : ℕ =>
      (∑' n : ℤ, (1 : ℂ) * ((villainMode β n γ) ^ P : ℂ)) / ((villainMode β 0 γ) ^ P : ℂ))
      atTop (𝓝 1) := by
    have hsub : Tendsto (fun P : ℕ =>
        (∑' n : ℤ, (1 : ℂ) * ((villainMode β n γ) ^ P : ℂ)) / ((villainMode β 0 γ) ^ P : ℂ) - 1)
        atTop (𝓝 0) :=
      hden.congr fun P => by
        rw [Finset.sum_singleton, div_self (villainMode_pos hβ 0 γ).ne', one_pow, Complex.ofReal_one, mul_one]
    simpa using hsub.add_const 1
  have hC := (hnum0.div hden0 one_ne_zero).neg
  have hR := Complex.continuous_re.continuousAt.tendsto.comp hC
  have hlim : (-(w 0 / 1)).re = γ / (4 * Real.pi ^ 2 * β) := by
    rw [div_one]; dsimp only [w]; simp only [Complex.neg_re, Complex.ofReal_re]
    field_simp [Real.pi_ne_zero, hβ.ne']; ring
  rw [hlim] at hR
  refine hR.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P hP
  simp only [Function.comp_apply, Pi.div_apply]
  have hlam_ne : ((villainMode β 0 γ) ^ P : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (villainMode_pos hβ 0 γ) P).ne'
  rw [div_div_div_cancel_right₀ hlam_ne]
  have hnum_eq : (∑' n : ℤ, w n * ((villainMode β n γ) ^ P : ℂ)) =
      ((∑' n : ℤ, (villainMode β n γ) ^ P * (((n : ℝ) - γ / (2 * Real.pi)) / (2 * Real.pi * β)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun n => ?_; dsimp only [w]; push_cast; ring
  have hden_eq : (∑' n : ℤ, (1 : ℂ) * ((villainMode β n γ) ^ P : ℂ)) = (ZVillainPer P β γ : ℂ) := by
    unfold ZVillainPer; rw [Complex.ofReal_tsum]; refine tsum_congr fun n => by simp
  rw [hnum_eq, hden_eq, ← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_re]

/-- **Total-charge source derivative at `γ = π` vanishes identically at every finite `P ≥ 1` (`β > 0`).** -/
theorem hasDerivAt_freeEnergy_pi_eq_zero {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun t : ℝ => freeEnergyPer P β t) 0 Real.pi := by
  unfold freeEnergyPer
  have hZ_ne : ZVillainPer P β Real.pi ≠ 0 := (ZVillainPer_pos hP hβ Real.pi).ne'
  have hd := ((hasDerivAt_ZVillainPer hP hβ Real.pi).log hZ_ne).const_mul (-(1 / (P : ℝ)))
  have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  have hsymm : ∀ n : ℤ, villainMode β (1 - n) Real.pi = villainMode β n Real.pi := by
    intro n; unfold villainMode; congr 2; congr 1; rw [hhalf]; push_cast; ring
  have hsum0 : (∑' n : ℤ, (P : ℝ) * (villainMode β n Real.pi) ^ P *
      (((n : ℝ) - Real.pi / (2 * Real.pi)) / (2 * Real.pi * β))) = 0 := by
    let e : ℤ ≃ ℤ := Equiv.subLeft (1 : ℤ)
    have heq : (∑' n : ℤ, (P : ℝ) * (villainMode β n Real.pi) ^ P *
          (((n : ℝ) - Real.pi / (2 * Real.pi)) / (2 * Real.pi * β))) =
        -(∑' n : ℤ, (P : ℝ) * (villainMode β n Real.pi) ^ P *
          (((n : ℝ) - Real.pi / (2 * Real.pi)) / (2 * Real.pi * β))) := by
      conv_lhs => rw [← Equiv.tsum_eq e]
      rw [← tsum_neg]
      refine tsum_congr fun n => ?_
      simp only [e, Equiv.subLeft_apply]
      rw [hsymm n, hhalf]; push_cast; ring
    linarith
  rw [hsum0, zero_div, mul_zero] at hd
  exact hd

/-- Exact `2π`-periodic limiting free energy `fInf β γ = (1/2) log(2 π β) + (wrap γ)² / (8 π² β)`. -/
def freeEnergyLimit (β γ : ℝ) : ℝ :=
  (1 / 2) * Real.log (2 * Real.pi * β) + (wrap γ) ^ 2 / (8 * Real.pi ^ 2 * β)

/-- **Failure of total-charge derivative commutativity at `γ = π` (`β > 0`):**
`freeEnergyLimit β` has left derivative `+1 / (4 π β)` and right derivative `-1 / (4 π β)` at `π`,
so it is NOT differentiable at `π` (whereas `deriv (freeEnergyPer P β) π = 0` for every `P ≥ 1`). -/
theorem freeEnergy_limit_not_differentiableAt_pi {β : ℝ} (hβ : 0 < β) :
    HasDerivWithinAt (freeEnergyLimit β) (1 / (4 * Real.pi * β)) (Set.Iio Real.pi) Real.pi ∧
    HasDerivWithinAt (freeEnergyLimit β) (-(1 / (4 * Real.pi * β))) (Set.Ioi Real.pi) Real.pi ∧
    ¬ DifferentiableAt ℝ (freeEnergyLimit β) Real.pi := by
  have hleft : HasDerivWithinAt (freeEnergyLimit β) (1 / (4 * Real.pi * β)) (Set.Iio Real.pi) Real.pi := by
    have hg : HasDerivAt (fun t : ℝ => (1 / 2) * Real.log (2 * Real.pi * β) + t ^ 2 / (8 * Real.pi ^ 2 * β))
        (1 / (4 * Real.pi * β)) Real.pi := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * Real.pi) Real.pi := by
        simpa [pow_one] using (hasDerivAt_id' Real.pi).fun_pow 2
      have hd := (hasDerivAt_const Real.pi ((1 / 2) * Real.log (2 * Real.pi * β))).fun_add
        (hsq.div_const (8 * Real.pi ^ 2 * β))
      have hval : 0 + 2 * Real.pi / (8 * Real.pi ^ 2 * β) = 1 / (4 * Real.pi * β) := by
        field_simp [Real.pi_ne_zero, hβ.ne']; ring
      rwa [hval] at hd
    refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · rw [eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ioo (-Real.pi) Real.pi,
        Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -Real.pi < Real.pi), fun t ht => ?_⟩
      unfold freeEnergyLimit; rw [wrap_of_mem ht.1 ht.2.le]
    · unfold freeEnergyLimit; rw [wrap_of_mem (by linarith [Real.pi_pos]) le_rfl]
  have hright : HasDerivWithinAt (freeEnergyLimit β) (-(1 / (4 * Real.pi * β))) (Set.Ioi Real.pi) Real.pi := by
    have hg : HasDerivAt (fun t : ℝ => (1 / 2) * Real.log (2 * Real.pi * β) + (t - 2 * Real.pi) ^ 2 / (8 * Real.pi ^ 2 * β))
        (-(1 / (4 * Real.pi * β))) Real.pi := by
      have hlin : HasDerivAt (fun t : ℝ => t - 2 * Real.pi) 1 Real.pi := by
        simpa using (hasDerivAt_id' Real.pi).sub_const (2 * Real.pi)
      have hsq : HasDerivAt (fun t : ℝ => (t - 2 * Real.pi) ^ 2) (2 * (Real.pi - 2 * Real.pi) * 1) Real.pi := by
        simpa [pow_one] using hlin.fun_pow 2
      have hd := (hasDerivAt_const Real.pi ((1 / 2) * Real.log (2 * Real.pi * β))).fun_add
        (hsq.div_const (8 * Real.pi ^ 2 * β))
      have hval : 0 + 2 * (Real.pi - 2 * Real.pi) * 1 / (8 * Real.pi ^ 2 * β) = -(1 / (4 * Real.pi * β)) := by
        field_simp [Real.pi_ne_zero, hβ.ne']; ring
      rwa [hval] at hd
    refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · rw [eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ioo Real.pi (3 * Real.pi),
        Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : Real.pi < 3 * Real.pi), fun t ht => ?_⟩
      unfold freeEnergyLimit
      have hw : wrap t = t - 2 * Real.pi := by
        have h1 : wrap t = wrap ((t - 2 * Real.pi) + 2 * Real.pi * ((1 : ℤ) : ℝ)) := by congr 1; push_cast; ring
        rw [h1, wrap_add_int_mul, wrap_of_mem (by linarith [ht.1]) (by linarith [ht.2])]
      rw [hw]
    · unfold freeEnergyLimit
      rw [wrap_of_mem (by linarith [Real.pi_pos]) le_rfl]
      congr 1; congr 1; ring
  refine ⟨hleft, hright, fun hdiff => ?_⟩
  have h1a : derivWithin (freeEnergyLimit β) (Set.Iio Real.pi) Real.pi = 1 / (4 * Real.pi * β) :=
    hleft.derivWithin (uniqueDiffWithinAt_Iio Real.pi)
  have h1b : derivWithin (freeEnergyLimit β) (Set.Iio Real.pi) Real.pi = deriv (freeEnergyLimit β) Real.pi :=
    hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio Real.pi)
  have h2a : derivWithin (freeEnergyLimit β) (Set.Ioi Real.pi) Real.pi = -(1 / (4 * Real.pi * β)) :=
    hright.derivWithin (uniqueDiffWithinAt_Ioi Real.pi)
  have h2b : derivWithin (freeEnergyLimit β) (Set.Ioi Real.pi) Real.pi = deriv (freeEnergyLimit β) Real.pi :=
    hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi Real.pi)
  have hpos : (0 : ℝ) < 1 / (4 * Real.pi * β) := by positivity
  linarith

/-- **Jump discontinuity of the Order-1 unit Wilson-loop limit at `γ = π` (`β > 0`):**
the left limit `exp(-1/β)`, right limit `1`, and value at `π` (`(1 + exp(-1/β))/2`) are pairwise distinct. -/
theorem wilsonLoop_order1_jump_at_pi {β : ℝ} (hβ : 0 < β) :
    let f : ℝ → ℂ := fun γ => Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)) - (wrap γ : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ)))
    Tendsto f (𝓝[<] Real.pi) (𝓝 (Complex.exp (-(1 : ℂ) / (β : ℂ)))) ∧
    Tendsto f (𝓝[>] Real.pi) (𝓝 1) ∧
    Complex.exp (-(1 : ℂ) / (β : ℂ)) ≠ 1 ∧
    (1 + Complex.exp (-(1 : ℂ) / (β : ℂ))) / 2 ≠ 1 ∧
    (1 + Complex.exp (-(1 : ℂ) / (β : ℂ))) / 2 ≠ Complex.exp (-(1 : ℂ) / (β : ℂ)) := by
  intro f
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hne1 : Complex.exp (-(1 : ℂ) / (β : ℂ)) ≠ 1 := by
    intro h
    have hR : Real.exp (-(1 : ℝ) / β) = 1 := by
      have h1 : Complex.exp (-(1 : ℂ) / (β : ℂ)) = ((Real.exp (-(1 : ℝ) / β) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
      rw [h1, ← Complex.ofReal_one] at h; exact Complex.ofReal_injective h
    have h0 := Real.exp_injective (hR.trans Real.exp_zero.symm)
    have hpos : (0 : ℝ) < 1 / β := by positivity
    rw [neg_div] at h0; linarith
  refine ⟨?_, ?_, hne1, fun h => hne1 (by linear_combination 2 * h),
    fun h => hne1 (by linear_combination -2 * h)⟩
  · have hcont : ContinuousAt (fun γ : ℝ => Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)) - (γ : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ)))) Real.pi := by
      fun_prop
    have hlim : Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)) - (Real.pi : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) =
        Complex.exp (-(1 : ℂ) / (β : ℂ)) := by
      apply congrArg Complex.exp; field_simp [hβC, hpiC]; ring
    have ht := hcont.tendsto
    rw [hlim] at ht
    refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -Real.pi < Real.pi)] with γ hγ
    dsimp only [f]; rw [wrap_of_mem hγ.1 hγ.2.le]
  · have hcont : ContinuousAt (fun γ : ℝ => Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)) - ((γ - 2 * Real.pi : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ)))) Real.pi := by
      fun_prop
    have hlim : Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)) - ((Real.pi - 2 * Real.pi : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) = 1 := by
      have h0 : -(1 : ℂ) / (2 * (β : ℂ)) - ((Real.pi - 2 * Real.pi : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ)) = 0 := by
        push_cast; field_simp [hβC, hpiC]; ring
      rw [h0, Complex.exp_zero]
    have ht := hcont.tendsto
    rw [hlim] at ht
    refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : Real.pi < 3 * Real.pi)] with γ hγ
    dsimp only [f]
    have hw : wrap γ = γ - 2 * Real.pi := by
      have h1 : wrap γ = wrap ((γ - 2 * Real.pi) + 2 * Real.pi * ((1 : ℤ) : ℝ)) := by congr 1; push_cast; ring
      rw [h1, wrap_add_int_mul, wrap_of_mem (by linarith [hγ.1]) (by linarith [hγ.2])]
    rw [hw]

/-! ### Section 3.3: Order 2 (`P2 → ∞` First at Fixed `N`) — Window Source & Total-Charge Source -/

/-- Exact first and second `J`-derivatives at `J = 0` of `EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ))`
(`1 ≤ P1, 1 ≤ P2, β > 0`). -/
lemma hasDerivAt_EWindowTrunc_chargeSource {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2) (N : ℕ)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    let Z0 : ℂ := ZWindowTrunc P1 P2 N β γ (fun _ => 1)
    let M1 : ℂ := ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (gVillainPer (P1 + P2) β q : ℂ) *
        ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ))
    let M2 : ℂ := ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (gVillainPer (P1 + P2) β q : ℂ) *
        ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) +
          ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) ^ 2)
    HasDerivAt (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ))) (M1 / Z0) 0 ∧
    HasDerivAt (deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ)))) (M2 / Z0) 0 := by
  intro Z0 M1 M2
  let B : ℤ → ℂ := fun q => (P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)
  let C : ℂ := (P1 : ℂ) / (8 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ))
  let Fq : ℤ → ℝ → ℂ := fun q J =>
    Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (gVillainPer (P1 + P2) β q : ℂ) *
      Complex.exp (0 + B q * (J : ℂ) + C * (J : ℂ) ^ 2)
  have hfun : (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ))) =
      (fun J : ℝ => (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Fq q J) / Z0) := by
    ext J; unfold EWindowTrunc ZWindowTrunc chargeSourceObs
    refine congrArg (· / Z0) ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [windowSectorInt_expObs hP1 hP2 hβ q (chargeSourceCoupling P1 (J : ℂ)),
      cSqSum_chargeSource, cSum_chargeSource]
    dsimp only [Fq]; rw [← mul_assoc]
    refine congrArg ((Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (gVillainPer (P1 + P2) β q : ℂ)) * ·) ?_
    apply congrArg Complex.exp
    dsimp only [B, C]
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hPC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : P1 + P2 ≠ 0)
    push_cast; field_simp [hβC, hpiC, hPC]; ring
  have hd_term : ∀ q : ℤ, ∀ J : ℝ,
      HasDerivAt (Fq q) (Fq q J * (B q + 2 * C * (J : ℂ))) J := by
    intro q J
    have hd := (hasDerivAt_cexp_quad 0 (B q) C J).const_mul
      (Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (gVillainPer (P1 + P2) β q : ℂ))
    have hval : Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (gVillainPer (P1 + P2) β q : ℂ) *
        (Complex.exp (0 + B q * (J : ℂ) + C * (J : ℂ) ^ 2) * (B q + 2 * C * (J : ℂ))) =
        Fq q J * (B q + 2 * C * (J : ℂ)) := by dsimp only [Fq]; ring
    rwa [hval] at hd
  have hd1_all : ∀ J : ℝ,
      HasDerivAt (fun s : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (s : ℂ)))
        ((∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Fq q J * (B q + 2 * C * (J : ℂ))) / Z0) J := by
    intro J; rw [hfun]
    exact (HasDerivAt.fun_sum fun q _ => hd_term q J).div_const Z0
  constructor
  · have h0 := hd1_all 0
    have hval : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Fq q 0 * (B q + 2 * C * ((0 : ℝ) : ℂ))) / Z0 = M1 / Z0 := by
      refine congrArg (· / Z0) (Finset.sum_congr rfl fun q _ => ?_)
      dsimp only [Fq, B, M1]; simp
    rwa [hval] at h0
  · have hd1_fun : deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ))) =
        (fun J : ℝ => (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Fq q J * (B q + 2 * C * (J : ℂ))) / Z0) := by
      ext J; exact (hd1_all J).deriv
    rw [hd1_fun]
    have hofR : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
    have hd2_term : ∀ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        HasDerivAt (fun J : ℝ => Fq q J * (B q + 2 * C * (J : ℂ)))
          (Fq q 0 * (B q + 2 * C * ((0 : ℝ) : ℂ)) * (B q + 2 * C * ((0 : ℝ) : ℂ)) + Fq q 0 * (2 * C)) 0 := by
      intro q _
      have hlin : HasDerivAt (fun J : ℝ => B q + 2 * C * (J : ℂ)) (2 * C) 0 := by
        simpa [mul_one, zero_add] using (hasDerivAt_const (0 : ℝ) (B q)).fun_add (hofR.const_mul (2 * C))
      exact (hd_term q 0).fun_mul hlin
    have h0 := (HasDerivAt.fun_sum hd2_term).div_const Z0
    have hval : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (Fq q 0 * (B q + 2 * C * ((0 : ℝ) : ℂ)) * (B q + 2 * C * ((0 : ℝ) : ℂ)) + Fq q 0 * (2 * C))) / Z0 =
        M2 / Z0 := by
      refine congrArg (· / Z0) (Finset.sum_congr rfl fun q _ => ?_)
      dsimp only [Fq, B, C, M2]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
        Complex.exp_zero, mul_one]; ring
    rwa [hval] at h0

/-- **Order 2 away from Dirichlet zeros (`1 ≤ P1, β > 0, dirichletKernel N γ ≠ 0`):**
both first and second `J`-derivatives at `J = 0` commute with `P2 → ∞`, converging to `0` and `P1 / (4 π² β)`. -/
theorem tendsto_deriv_and_secondDeriv_EWindowTrunc_away {P1 : ℕ} (hP1 : 1 ≤ P1) (N : ℕ)
    {β γ : ℝ} (hβ : 0 < β) (hD : dirichletKernel N γ ≠ 0) :
    Tendsto (fun P2 : ℕ => deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ))) 0)
      atTop (𝓝 0) ∧
    Tendsto (fun P2 : ℕ => deriv (deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ)))) 0)
      atTop (𝓝 ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))) := by
  have hP_top : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_left atTop (P1 : ℝ) tendsto_natCast_atTop_atTop).congr fun P2 => by
      push_cast; rfl
  have hinvC : Tendsto (fun P2 : ℕ => (1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 0) := by
    have hR : Tendsto (fun P2 : ℕ => (1 : ℝ) / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hP_top
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hR
    refine h.congr fun P2 => ?_
    simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  have hratio : ∀ q : ℤ,
      Tendsto (fun P2 : ℕ => ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ))
        atTop (𝓝 1) := fun q => by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_gVillainPer_ratio_one hβ q).comp (tendsto_add_const_left_nat P1))
    rw [Complex.ofReal_one] at h
    exact h.congr fun P2 => rfl
  have hden : Tendsto (fun P2 : ℕ =>
      ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ))
      atTop (𝓝 (dirichletKernel N γ)) := by
    have hrew : ∀ᶠ P2 : ℕ in atTop,
        ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) := by
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      unfold ZWindowTrunc; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [windowSectorInt_one hP1 hP2 hβ q]; push_cast; ring
    rw [tendsto_congr' hrew]
    have hlim : dirichletKernel N γ = ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * 1 := by
      unfold dirichletKernel; refine Finset.sum_congr rfl fun q _ => by ring
    rw [hlim]
    exact tendsto_finset_sum_complex _ fun q _ => (hratio q).const_mul _
  constructor
  · have hnum : Tendsto (fun P2 : ℕ =>
        (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) *
            ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ))))
        atTop (𝓝 0) := by
      have h0 : (0 : ℂ) = ∑ _q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (0 : ℂ) := by simp
      rw [h0]
      refine tendsto_finset_sum_complex _ fun q _ => ?_
      have hq : Tendsto (fun P2 : ℕ => (P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 0) := by
        have h := hinvC.const_mul ((P1 : ℂ) * (q : ℂ))
        rw [mul_zero] at h; exact h.congr fun P2 => by ring
      simpa using ((hratio q).const_mul (Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)))).mul hq
    have hrew : ∀ᶠ P2 : ℕ in atTop,
        deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ))) 0 =
          (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) *
              ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ))) /
          (ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ)) := by
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      rw [(hasDerivAt_EWindowTrunc_chargeSource hP1 hP2 N hβ γ).1.deriv]
      have hg0 : (gVillainPer (P1 + P2) β 0 : ℂ) ≠ 0 := by
        exact_mod_cast (gVillainPer_pos (by omega : 1 ≤ P1 + P2) hβ 0).ne'
      have hnum_div : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (gVillainPer (P1 + P2) β q : ℂ) *
            ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ))) / (gVillainPer (P1 + P2) β 0 : ℂ) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) *
              ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun q _ => ?_; push_cast; ring
      rw [← hnum_div, div_div_div_cancel_right₀ hg0]
    rw [tendsto_congr' hrew]
    have hdiv := hnum.div hden hD
    rw [zero_div] at hdiv; exact hdiv
  · have hnum : Tendsto (fun P2 : ℕ =>
        (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) *
            ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) +
              ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) ^ 2)))
        atTop (𝓝 (dirichletKernel N γ * ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ))))) := by
      have hlim : dirichletKernel N γ * ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * 1 * ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) := by
        unfold dirichletKernel; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hlim]
      refine tendsto_finset_sum_complex _ fun q _ => ?_
      have h1 : Tendsto (fun P2 : ℕ => (1 : ℂ) - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 1) := by
        have h := hinvC.const_mul (P1 : ℂ); rw [mul_zero] at h
        have h' : Tendsto (fun P2 : ℕ => (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 0) :=
          h.congr fun P2 => by ring
        have hsub := (tendsto_const_nhds (x := (1 : ℂ))).sub h'
        rw [sub_zero] at hsub; exact hsub
      have h2 : Tendsto (fun P2 : ℕ => ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) ^ 2) atTop (𝓝 0) := by
        have h := hinvC.const_mul ((P1 : ℂ) * (q : ℂ)); rw [mul_zero] at h
        have h' : Tendsto (fun P2 : ℕ => (P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 0) :=
          h.congr fun P2 => by ring
        have hsq := h'.pow 2
        rw [zero_pow (by decide : 2 ≠ 0)] at hsq; exact hsq
      have hfac : Tendsto (fun P2 : ℕ =>
          (P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) +
            ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) ^ 2)
          atTop (𝓝 ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))) := by
        have hmul := (h1.const_mul ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))).add h2
        rw [mul_one, add_zero] at hmul; exact hmul
      exact ((hratio q).const_mul _).mul hfac
    have hrew : ∀ᶠ P2 : ℕ in atTop,
        deriv (deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ)))) 0 =
          (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) *
              ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) +
                ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) ^ 2)) /
          (ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ)) := by
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      rw [(hasDerivAt_EWindowTrunc_chargeSource hP1 hP2 N hβ γ).2.deriv]
      have hg0 : (gVillainPer (P1 + P2) β 0 : ℂ) ≠ 0 := by
        exact_mod_cast (gVillainPer_pos (by omega : 1 ≤ P1 + P2) hβ 0).ne'
      have hnum_div : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (gVillainPer (P1 + P2) β q : ℂ) *
            ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) +
              ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) ^ 2)) / (gVillainPer (P1 + P2) β 0 : ℂ) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) *
              ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) +
                ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) ^ 2) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun q _ => ?_; push_cast; ring
      rw [← hnum_div, div_div_div_cancel_right₀ hg0]
    rw [tendsto_congr' hrew]
    have hdiv := hnum.div hden hD
    rwa [mul_div_cancel_left₀ _ hD] at hdiv

/-- **Order 2 at every Dirichlet zero in `(0, 2 π)` (`γ = 2 π k / (2 N + 1)`, `1 ≤ P1, N ≥ 1, 1 ≤ k ≤ 2 N, β > 0`):**
- First derivative `E'(0) → I * P1 / (2 π² β) * tan(γ / 2)` (commutes with inner `P2 → ∞`);
- Raw second derivative `E''(0) → P1 / (4 π² β)`;
- Connected second derivative `E''(0) - (E'(0))² → P1 / (4 π² β) + P1² / (4 π⁴ β²) * tan(γ / 2)²`
  (jumps UPWARD by `+P1² / (4 π⁴ β²) * tan(γ / 2)² > 0`). -/
theorem tendsto_deriv_and_secondDeriv_EWindowTrunc_at_root {P1 N k : ℕ} (hP1 : 1 ≤ P1)
    (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {β : ℝ} (hβ : 0 < β) :
    let γ : ℝ := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    Tendsto (fun P2 : ℕ => deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ))) 0)
      atTop (𝓝 (Complex.I * (P1 : ℂ) / (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (Real.tan (γ / 2) : ℂ))) ∧
    Tendsto (fun P2 : ℕ => deriv (deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ)))) 0)
      atTop (𝓝 ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))) ∧
    Tendsto (fun P2 : ℕ =>
      deriv (deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ)))) 0 -
        (deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ))) 0) ^ 2)
      atTop
      (𝓝 ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) +
        (P1 : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 4 * (β : ℂ) ^ 2) * (Real.tan (γ / 2) : ℂ) ^ 2)) := by
  intro γ
  obtain ⟨hD0, hM2_ne, hratio⟩ := dirichlet_at_root hN hk1 hk2
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2piβ : (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) ≠ 0 := by
    have : (2 * Real.pi ^ 2 * β : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hden_ne : -(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h2piβ) hM2_ne
  have hden0 := tendsto_P_mul_ZWindowTrunc_at_root hP1 hβ hD0 (fun _ : Fin P1 => (0 : ℂ))
  have h1 : (fun _ : Fin P1 → ℝ => (1 : ℂ)) = expObs (fun _ : Fin P1 => (0 : ℂ)) := by
    ext x; unfold expObs; simp
  have hden : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℂ) *
      (ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ))) atTop
      (𝓝 (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ)) := by
    have hc0 : cSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSum; simp
    have hc0sq : cSqSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSqSum; simp
    have hden_lim : Complex.exp (cSqSum (fun _ : Fin P1 => (0 : ℂ)) / (2 * (β : ℂ))) *
        (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ +
          2 * (Real.pi : ℂ) * cSum (fun _ : Fin P1 => (0 : ℂ)) * dirichletMom1 N γ) =
        -(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ := by rw [hc0, hc0sq]; simp
    rw [hden_lim] at hden0
    exact hden0.congr fun P2 => by rw [← h1]
  have hratio_q : ∀ q : ℤ,
      Tendsto (fun P2 : ℕ => ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ))
        atTop (𝓝 1) := fun q => by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_gVillainPer_ratio_one hβ q).comp (tendsto_add_const_left_nat P1))
    rw [Complex.ofReal_one] at h
    exact h.congr fun P2 => rfl
  have hP_top : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_left atTop (P1 : ℝ) tendsto_natCast_atTop_atTop).congr fun P2 => by
      push_cast; rfl
  have hinvC : Tendsto (fun P2 : ℕ => (1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 0) := by
    have hR : Tendsto (fun P2 : ℕ => (1 : ℝ) / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hP_top
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hR
    refine h.congr fun P2 => ?_
    simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  have hd1 : Tendsto (fun P2 : ℕ => deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ))) 0)
      atTop (𝓝 (Complex.I * (P1 : ℂ) / (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (Real.tan (γ / 2) : ℂ))) := by
    have hnum : Tendsto (fun P2 : ℕ =>
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) * ((P1 : ℂ) * (q : ℂ)))
        atTop (𝓝 ((P1 : ℂ) * dirichletMom1 N γ)) := by
      have hlim : (P1 : ℂ) * dirichletMom1 N γ =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * 1 * ((P1 : ℂ) * (q : ℂ)) := by
        unfold dirichletMom1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [hlim]
      exact tendsto_finset_sum_complex _ fun q _ => ((hratio_q q).const_mul _).mul_const _
    have hrew : ∀ᶠ P2 : ℕ in atTop,
        deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ))) 0 =
          (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) * ((P1 : ℂ) * (q : ℂ))) /
          (((P1 + P2 : ℕ) : ℂ) * (ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ))) := by
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      rw [(hasDerivAt_EWindowTrunc_chargeSource hP1 hP2 N hβ γ).1.deriv]
      have hPC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : P1 + P2 ≠ 0)
      have hg0 : (gVillainPer (P1 + P2) β 0 : ℂ) ≠ 0 := by
        exact_mod_cast (gVillainPer_pos (by omega : 1 ≤ P1 + P2) hβ 0).ne'
      have hnum_eq : ((P1 + P2 : ℕ) : ℂ) * ((∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (gVillainPer (P1 + P2) β q : ℂ) *
            ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ))) / (gVillainPer (P1 + P2) β 0 : ℂ)) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) * ((P1 : ℂ) * (q : ℂ)) := by
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Complex.ofReal_div]; field_simp [hPC, hg0]
      rw [← hnum_eq, mul_div_mul_left _ _ hPC, div_div_div_cancel_right₀ hg0]
    rw [tendsto_congr' hrew]
    have hdiv := hnum.div hden hden_ne
    have hM1 : dirichletMom1 N γ = -Complex.I * (Real.tan (γ / 2) : ℂ) * dirichletMom2 N γ := by
      have h := (div_eq_iff (neg_ne_zero.mpr hM2_ne)).mp hratio
      linear_combination h
    have hlim : (P1 : ℂ) * dirichletMom1 N γ / (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ) =
        Complex.I * (P1 : ℂ) / (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (Real.tan (γ / 2) : ℂ) := by
      rw [hM1]
      set M2 : ℂ := dirichletMom2 N γ
      set T : ℂ := (Real.tan (γ / 2) : ℂ)
      have hM2 : M2 ≠ 0 := hM2_ne
      field_simp [hβC, hpiC, hM2]
    rwa [hlim] at hdiv
  have hd2 : Tendsto (fun P2 : ℕ =>
      deriv (deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ)))) 0)
      atTop (𝓝 ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))) := by
    have hZ_ne : ∀ᶠ P2 : ℕ in atTop, ZWindowTrunc P1 P2 N β γ (fun _ => 1) ≠ 0 := by
      have hne_ev := hden.eventually_ne hden_ne
      filter_upwards [eventually_ge_atTop 1, hne_ev] with P2 hP2 hnz h0
      rw [h0, zero_div, mul_zero] at hnz; exact hnz rfl
    have hrew : ∀ᶠ P2 : ℕ in atTop,
        deriv (deriv (fun J : ℝ => EWindowTrunc P1 P2 N β γ (chargeSourceObs P1 (J : ℂ)))) 0 =
          (P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) +
            ((1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) *
              ((∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                  ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) *
                  ((P1 : ℂ) * (q : ℂ)) ^ 2) /
              (((P1 + P2 : ℕ) : ℂ) * (ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ)))) := by
      filter_upwards [eventually_ge_atTop 1, hZ_ne] with P2 hP2 hZ0
      rw [(hasDerivAt_EWindowTrunc_chargeSource hP1 hP2 N hβ γ).2.deriv]
      have hPC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : P1 + P2 ≠ 0)
      have hg0 : (gVillainPer (P1 + P2) β 0 : ℂ) ≠ 0 := by
        exact_mod_cast (gVillainPer_pos (by omega : 1 ≤ P1 + P2) hβ 0).ne'
      have hsplit : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (gVillainPer (P1 + P2) β q : ℂ) *
            ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) +
              ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) ^ 2)) =
          ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ))) *
            ZWindowTrunc P1 P2 N β γ (fun _ => 1) +
          (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (gVillainPer (P1 + P2) β q : ℂ) *
              ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) ^ 2) := by
        unfold ZWindowTrunc
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [windowSectorInt_one hP1 hP2 hβ q]; ring
      rw [hsplit, add_div, mul_div_cancel_right₀ _ hZ0]
      refine congrArg (((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (1 - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ))) + ·) ?_
      have hq2 : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (gVillainPer (P1 + P2) β q : ℂ) *
            ((P1 : ℂ) * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) ^ 2) =
          (gVillainPer (P1 + P2) β 0 : ℂ) / ((P1 + P2 : ℕ) : ℂ) ^ 2 *
            (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) *
                ((P1 : ℂ) * (q : ℂ)) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Complex.ofReal_div]; field_simp [hPC, hg0]
      rw [hq2]
      set S : ℂ := ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) *
          ((P1 : ℂ) * (q : ℂ)) ^ 2
      field_simp [hPC, hg0, hZ0]
    rw [tendsto_congr' hrew]
    have h1 : Tendsto (fun P2 : ℕ => (1 : ℂ) - (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 1) := by
      have h := hinvC.const_mul (P1 : ℂ); rw [mul_zero] at h
      have h' : Tendsto (fun P2 : ℕ => (P1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 0) :=
        h.congr fun P2 => by ring
      have hsub := (tendsto_const_nhds (x := (1 : ℂ))).sub h'
      rw [sub_zero] at hsub; exact hsub
    have hq2_sum : Tendsto (fun P2 : ℕ =>
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) *
            ((P1 : ℂ) * (q : ℂ)) ^ 2)
        atTop (𝓝 ((P1 : ℂ) ^ 2 * dirichletMom2 N γ)) := by
      have hlim : (P1 : ℂ) ^ 2 * dirichletMom2 N γ =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * 1 * ((P1 : ℂ) * (q : ℂ)) ^ 2 := by
        unfold dirichletMom2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [hlim]
      exact tendsto_finset_sum_complex _ fun q _ => ((hratio_q q).const_mul _).mul_const _
    have hrem : Tendsto (fun P2 : ℕ =>
        ((1 : ℂ) / ((P1 + P2 : ℕ) : ℂ)) *
          ((∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              ((gVillainPer (P1 + P2) β q / gVillainPer (P1 + P2) β 0 : ℝ) : ℂ) *
              ((P1 : ℂ) * (q : ℂ)) ^ 2) /
          (((P1 + P2 : ℕ) : ℂ) * (ZWindowTrunc P1 P2 N β γ (fun _ => 1) / (gVillainPer (P1 + P2) β 0 : ℂ)))))
        atTop (𝓝 0) := by
      simpa using hinvC.mul (hq2_sum.div hden hden_ne)
    simpa using (h1.const_mul ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)))).add hrem
  refine ⟨hd1, hd2, ?_⟩
  have hconn := hd2.sub (hd1.pow 2)
  have hlim : (P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) -
      (Complex.I * (P1 : ℂ) / (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (Real.tan (γ / 2) : ℂ)) ^ 2 =
      (P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) +
        (P1 : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 4 * (β : ℂ) ^ 2) * (Real.tan (γ / 2) : ℂ) ^ 2 := by
    set T : ℂ := (Real.tan (γ / 2) : ℂ)
    simp only [mul_pow, div_pow, Complex.I_sq]
    field_simp [hβC, hpiC]; ring
  rwa [hlim] at hconn

/-- **Real-axis denominator zero of the Order-2 phase-source limit at a Dirichlet zero
(`1 ≤ P1, N ≥ 1, 1 ≤ k ≤ 2 N, β > 0`):** at the real parameter `lam_* = 2 π² β / (P1 * tan(γ / 2))`,
the limiting expectation of `localPhaseObs P1 lam_*` vanishes identically. -/
theorem order2_phaseSource_limit_zero_at_root {P1 N k : ℕ} (hP1 : 1 ≤ P1) (hN : 1 ≤ N)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {β : ℝ} (hβ : 0 < β) :
    let γ : ℝ := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    let lamStar : ℝ := 2 * Real.pi ^ 2 * β / ((P1 : ℝ) * Real.tan (γ / 2))
    Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 N β γ (localPhaseObs P1 lamStar)) atTop (𝓝 0) := by
  intro γ lamStar
  have hP1pos : (0 : ℝ) < P1 := by exact_mod_cast (by omega : 0 < P1)
  have htan_ne : Real.tan (γ / 2) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    have hsin_pos : 0 < Real.sin (γ / 2) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · dsimp only [γ]; positivity
      · dsimp only [γ]
        have hklt : (k : ℝ) < 2 * (N : ℝ) + 1 := by exact_mod_cast (by omega : k < 2 * N + 1)
        have hden : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
        have : 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1) / 2 = Real.pi * ((k : ℝ) / (2 * (N : ℝ) + 1)) := by ring
        rw [this]; nlinarith [Real.pi_pos, (div_lt_one hden).mpr hklt]
    have hcos_ne : Real.cos (γ / 2) ≠ 0 := by
      intro h0
      rw [Real.cos_eq_zero_iff] at h0
      obtain ⟨m, hm⟩ := h0
      have harg : γ / 2 = (k : ℝ) / (2 * (N : ℝ) + 1) * Real.pi := by dsimp only [γ]; ring
      rw [harg] at hm
      have hq : (k : ℝ) / (2 * (N : ℝ) + 1) = (2 * (m : ℝ) + 1) / 2 := by
        have := mul_right_cancel₀ Real.pi_ne_zero (by linarith [hm] : (k : ℝ) / (2 * (N : ℝ) + 1) * Real.pi = ((2 * (m : ℝ) + 1) / 2) * Real.pi)
        exact this
      have hden : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have hmul : 2 * (k : ℝ) = (2 * (m : ℝ) + 1) * (2 * (N : ℝ) + 1) := by
        have := (div_eq_div_iff hden (by norm_num : (2 : ℝ) ≠ 0)).mp hq
        linarith
      have hint : (2 * (k : ℤ)) = (2 * m + 1) * (2 * (N : ℤ) + 1) := by
        have hR : ((2 * (k : ℤ) : ℤ) : ℝ) = (((2 * m + 1) * (2 * (N : ℤ) + 1) : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hR
      have hmod := congrArg (· % 2) hint
      simp [Int.mul_emod] at hmod
    exact div_ne_zero hsin_pos.ne' hcos_ne
  have h := tendsto_EWindowTrunc_at_root_localPhase hP1 hN hk1 hk2 hβ lamStar
  dsimp only at h
  have h0 : 1 - ((P1 : ℂ) * (lamStar : ℂ)) / (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * (Real.tan (γ / 2) : ℂ) = 0 := by
    have hP1C : (P1 : ℂ) ≠ 0 := by exact_mod_cast hP1pos.ne'
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have htanC : (Real.tan (γ / 2) : ℂ) ≠ 0 := by exact_mod_cast htan_ne
    have hlamC : (lamStar : ℂ) = 2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) / ((P1 : ℂ) * (Real.tan (γ / 2) : ℂ)) := by
      dsimp only [lamStar]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_natCast]
    rw [hlamC]
    set T : ℂ := (Real.tan (γ / 2) : ℂ)
    field_simp [hP1C, hβC, hpiC, htanC]; ring
  rw [h0, mul_zero] at h
  exact h

/-- **Outer-limit derivative counterexample in Order 2 at `γ = 2 π / 3` (`1 ≤ P1, β > 0`):**
the raw second `J`-derivative of `EWindowTrunc` at `J = 0` converges to `P1 / (4 π² β)` as `P2 → ∞`
for EVERY `N : ℕ` (so its outer `N → ∞` limit exists), YET for EVERY `J ≠ 0` the inner limit
`L_N(J)` fails to converge as `N → ∞`. -/
theorem order2_outer_second_deriv_exists_while_limit_diverges {P1 : ℕ} (hP1 : 1 ≤ P1)
    {β : ℝ} (hβ : 0 < β) :
    (∀ N : ℕ, Tendsto (fun P2 : ℕ =>
      deriv (deriv (fun J : ℝ => EWindowTrunc P1 P2 N β (2 * Real.pi / 3) (chargeSourceObs P1 (J : ℂ)))) 0)
      atTop (𝓝 ((P1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ))))) ∧
    (∀ J : ℝ, J ≠ 0 → ∀ L : ℕ → ℂ,
      (∀ N : ℕ, Tendsto (fun P2 : ℕ => EWindowTrunc P1 P2 N β (2 * Real.pi / 3) (chargeSourceObs P1 (J : ℂ)))
        atTop (𝓝 (L N))) → ¬ ∃ a : ℂ, Tendsto L atTop (𝓝 a)) := by
  constructor
  · intro N
    by_cases hD : dirichletKernel N (2 * Real.pi / 3) = 0
    · -- `N ≡ 1 (mod 3)` is a Dirichlet zero `k = (2 N + 1) / 3`
      have hsin := sin_mul_dirichletKernel N (2 * Real.pi / 3)
      rw [hD, mul_zero] at hsin
      have hreal : Real.sin (((2 * (N : ℝ) + 1) * (2 * Real.pi / 3)) / 2) = 0 := by
        have : ((Real.sin (((2 * (N : ℝ) + 1) * (2 * Real.pi / 3)) / 2) : ℝ) : ℂ) = 0 := by
          convert hsin.symm using 2; ring
        exact Complex.ofReal_eq_zero.mp this
      rw [Real.sin_eq_zero_iff] at hreal
      obtain ⟨m, hm⟩ := hreal
      have hmul : (2 * (N : ℝ) + 1) * (2 * Real.pi / 3) / 2 = ((2 * (N : ℤ) + 1 : ℤ) : ℝ) / 3 * Real.pi := by
        push_cast; ring
      rw [hmul] at hm
      have hq : (m : ℝ) = ((2 * (N : ℤ) + 1 : ℤ) : ℝ) / 3 := mul_right_cancel₀ Real.pi_ne_zero hm
      have hint : (3 * m : ℤ) = 2 * (N : ℤ) + 1 := by
        have hq' : 3 * (m : ℝ) = 2 * (N : ℝ) + 1 := by push_cast at hq; linarith
        have hR : ((3 * m : ℤ) : ℝ) = ((2 * (N : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast hR
      have hm_pos : 1 ≤ m := by omega
      let k : ℕ := m.toNat
      have hk_eq : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
      have hN1 : 1 ≤ N := by omega
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ 2 * N := by omega
      have hγ : 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1) = 2 * Real.pi / 3 := by
        have hkR : (k : ℝ) = (m : ℝ) := by exact_mod_cast hk_eq
        rw [hkR, hq]; push_cast; field_simp
      have h := (tendsto_deriv_and_secondDeriv_EWindowTrunc_at_root hP1 hN1 hk1 hk2 hβ).2.1
      rwa [hγ] at h
    · exact (tendsto_deriv_and_secondDeriv_EWindowTrunc_away hP1 N hβ hD).2
  · intro J hJ L hL
    have hc : cSum (chargeSourceCoupling P1 (J : ℂ)) ≠ 0 := by
      rw [cSum_chargeSource]
      have hP1C : (P1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : P1 ≠ 0)
      have hJC : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
      have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      exact div_ne_zero (mul_ne_zero hP1C hJC) h2piC
    exact (window_outer_limit_oscillates_at_two_pi_div_three hP1 hβ hc).2.2.2 L hL

/-- Exact `γ`-derivative of `ZTrunc P N β γ`. -/
lemma hasDerivAt_ZTrunc_gamma (P N : ℕ) (β γ : ℝ) :
    HasDerivAt (fun t : ℝ => ZTrunc P N β t)
      (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (gVillainPer P β q : ℂ) * (Complex.I * (q : ℂ)) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)))
      γ := by
  unfold ZTrunc ZVillainSector
  refine HasDerivAt.fun_sum fun q _ => ?_
  have hofR : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) γ := Complex.ofRealCLM.hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (q : ℂ)) (Complex.I * (q : ℂ)) γ := by
    have h := (hofR.const_mul Complex.I).mul_const (q : ℂ)
    simpa [mul_one] using h
  have hd := hlin.cexp.const_mul (gVillainPer P β q : ℂ)
  have hval : (gVillainPer P β q : ℂ) *
      (Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * (Complex.I * (q : ℂ))) =
      (gVillainPer P β q : ℂ) * (Complex.I * (q : ℂ)) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) := by ring
  rwa [hval] at hd

/-- **Order 2 total-charge log-derivative at every Dirichlet zero in `(0, 2 π)`
(`N ≥ 1, 1 ≤ k ≤ 2 N, β > 0`):**
`(deriv (t ↦ ZTrunc P N β t) γ / ZTrunc P N β γ) / P → -(1 / (2 π² β)) * tan(γ / 2)`
(nonzero since `γ / 2 ∈ (0, π) \ {π / 2}`, giving linear divergence in `P`). -/
theorem tendsto_totalCharge_logDeriv_order2_at_root_div_P {N k : ℕ} (hN : 1 ≤ N)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {β : ℝ} (hβ : 0 < β) :
    let γ : ℝ := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    Tendsto (fun P : ℕ => (deriv (fun t : ℝ => ZTrunc P N β t) γ / ZTrunc P N β γ) / (P : ℂ))
      atTop (𝓝 (-(1 / (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) * (Real.tan (γ / 2) : ℂ))) := by
  intro γ
  obtain ⟨hD0, hM2_ne, hratio⟩ := dirichlet_at_root hN hk1 hk2
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hnum : Tendsto (fun P : ℕ =>
      (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((gVillainPer P β q / gVillainPer P β 0 : ℝ) : ℂ) *
          (Complex.I * (q : ℂ)) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))))
      atTop (𝓝 (Complex.I * dirichletMom1 N γ)) := by
    have hlim : Complex.I * dirichletMom1 N γ =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (1 : ℂ) * (Complex.I * (q : ℂ)) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) := by
      unfold dirichletMom1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    rw [hlim]
    refine tendsto_finset_sum_complex _ fun q _ => ?_
    have hq := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_gVillainPer_ratio_one hβ q)
    rw [Complex.ofReal_one] at hq
    exact ((hq.congr fun P => rfl).mul_const (Complex.I * (q : ℂ))).mul_const (Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)))
  have hden : Tendsto (fun P : ℕ => (P : ℂ) * (ZTrunc P N β γ / (gVillainPer P β 0 : ℂ)))
      atTop (𝓝 (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ)) := by
    have hrew : ∀ᶠ P : ℕ in atTop,
        (P : ℂ) * (ZTrunc P N β γ / (gVillainPer P β 0 : ℂ)) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              ((P : ℂ) * (Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2) / (P : ℂ)) - 1)) := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      have hsub : ZTrunc P N β γ / (gVillainPer P β 0 : ℂ) =
          ZTrunc P N β γ / (gVillainPer P β 0 : ℂ) - dirichletKernel N γ := by rw [hD0, sub_zero]
      rw [hsub]; unfold ZTrunc ZVillainSector dirichletKernel
      rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hrat : (gVillainPer P β q : ℂ) / (gVillainPer P β 0 : ℂ) =
          Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2) / (P : ℂ)) := by
        rw [← Complex.ofReal_div, gVillainPer_ratio_eq_gaussian hP hβ q, Complex.ofReal_exp]
        apply congrArg Complex.exp
        have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
        push_cast; field_simp [hPC, hβC]
      rw [mul_div_right_comm, hrat]; ring
    rw [tendsto_congr' hrew]
    have hlim : -(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2)) := by
      unfold dirichletMom2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    rw [hlim]
    exact tendsto_finset_sum_complex _ fun q _ =>
      (tendsto_nat_mul_cexp_div_sub_one _).const_mul _
  have h2piβ : (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) ≠ 0 := by
    have : (2 * Real.pi ^ 2 * β : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hden_ne : -(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h2piβ) hM2_ne
  have hrew : ∀ᶠ P : ℕ in atTop,
      (deriv (fun t : ℝ => ZTrunc P N β t) γ / ZTrunc P N β γ) / (P : ℂ) =
        (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((gVillainPer P β q / gVillainPer P β 0 : ℝ) : ℂ) *
            (Complex.I * (q : ℂ)) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) /
        ((P : ℂ) * (ZTrunc P N β γ / (gVillainPer P β 0 : ℂ))) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    rw [(hasDerivAt_ZTrunc_gamma P N β γ).deriv]
    have hg0 : (gVillainPer P β 0 : ℂ) ≠ 0 := by exact_mod_cast (gVillainPer_pos hP hβ 0).ne'
    have hsum_eq : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (gVillainPer P β q : ℂ) * (Complex.I * (q : ℂ)) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) /
        (gVillainPer P β 0 : ℂ) =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((gVillainPer P β q / gVillainPer P β 0 : ℝ) : ℂ) *
            (Complex.I * (q : ℂ)) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun q _ => ?_; push_cast; ring
    rw [← hsum_eq, div_div, mul_comm (ZTrunc P N β γ) (P : ℂ), mul_div_assoc',
      div_div_div_cancel_right₀ hg0]
  rw [tendsto_congr' hrew]
  have hdiv := hnum.div hden hden_ne
  have hM1 : dirichletMom1 N γ = -Complex.I * (Real.tan (γ / 2) : ℂ) * dirichletMom2 N γ := by
    have h := (div_eq_iff (neg_ne_zero.mpr hM2_ne)).mp hratio
    linear_combination h
  have hlim : Complex.I * dirichletMom1 N γ / (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ) =
      -(1 / (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ))) * (Real.tan (γ / 2) : ℂ) := by
    rw [hM1]
    set M2 : ℂ := dirichletMom2 N γ
    set T : ℂ := (Real.tan (γ / 2) : ℂ)
    have hM2 : M2 ≠ 0 := hM2_ne
    have hI : Complex.I * (-Complex.I * T * M2) = T * M2 := by
      linear_combination -T * M2 * Complex.I_mul_I
    rw [hI]
    field_simp [hβC, hpiC, hM2]
  rwa [hlim] at hdiv

/-! ## Section 4: Unrestricted Full-Volume Lattice Integral & Role of 2D Abelian Factorization (Item 4) -/

/-! ### Section 4.1: Model A Unrestricted Open-Boundary Integral vs. Order 1 and Order 2 -/

/-- Full-volume unrestricted open-boundary Gaussian integral over `P1` window and `P2` exterior plaquettes. -/
def openFullIntA (P1 P2 : ℕ) (β γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  windowOpenInt P1 β γ F * windowOpenInt P2 β γ (fun _ => 1)

/-- Normalized full-volume unrestricted open-boundary Gaussian expectation. -/
def openFullExpA (P1 P2 : ℕ) (β γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  openFullIntA P1 P2 β γ F / openFullIntA P1 P2 β γ (fun _ => 1)

/-- **Exact exterior cancellation in open-boundary Model A (`β > 0`, all `P1 P2 : ℕ`):**
the `P2` exterior plaquettes cancel identically for every `P2 : ℕ`, a direct consequence of 2D
abelian plaquette factorization. -/
theorem openFullExpA_independent_of_P2 (P1 P2 : ℕ) {β : ℝ} (hβ : 0 < β) (γ : ℝ)
    (F : (Fin P1 → ℝ) → ℂ) :
    openFullExpA P1 P2 β γ F = windowOpenExp P1 β γ F := by
  unfold openFullExpA openFullIntA windowOpenExp
  have h1 : (fun _ : Fin P2 → ℝ => (1 : ℂ)) = expObs (fun _ : Fin P2 => (0 : ℂ)) := by
    ext x; unfold expObs; simp
  have hne : windowOpenInt P2 β γ (fun _ => 1) ≠ 0 := by
    rw [h1, windowOpenInt_expObs P2 hβ γ (fun _ => 0)]
    exact mul_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi * β) _).ne')
      (Complex.exp_ne_zero _)
  exact mul_div_mul_right _ _ hne

/-- **Open-BC vs. Order 1 comparison in Model A (`1 ≤ P1, β > 0`):**
- On `γ ∈ (-π, π)`, Order 1 equals Open-BC for every `expObs c`;
- At `γ = π`, for `wilsonLoopObs P1 1 1`, Open-BC equals `exp(-1/β)` while Order 1 equals
  `(1 + exp(-1/β)) / 2`, strictly distinct;
- At `γ = 2 π`, for `wilsonLoopObs P1 1 1`, Order 1 equals `exp(-1/(2β))` (`2π`-periodic) while
  Open-BC equals `exp(-3/(2β))` (not `2π`-periodic), strictly distinct.
(Order 1 vs. Order 2 non-commutativity is proved in `window_order_of_limits_noncommute_pi_div_two`.) -/
theorem openFull_vs_order1_vs_order2 {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β) :
    (∀ γ : ℝ, -Real.pi < γ → γ < Real.pi → ∀ c : Fin P1 → ℂ,
      Tendsto (fun P2 : ℕ => EWindowFull P1 P2 β γ (expObs c)) atTop (𝓝 (openFullExpA P1 0 β γ (expObs c)))) ∧
    (openFullExpA P1 0 β Real.pi (wilsonLoopObs P1 1 1) = Complex.exp (-(1 : ℂ) / (β : ℂ)) ∧
      Tendsto (fun P2 : ℕ => EWindowFull P1 P2 β Real.pi (wilsonLoopObs P1 1 1)) atTop
        (𝓝 ((1 + Complex.exp (-(1 : ℂ) / (β : ℂ))) / 2)) ∧
      Complex.exp (-(1 : ℂ) / (β : ℂ)) ≠ (1 + Complex.exp (-(1 : ℂ) / (β : ℂ))) / 2) ∧
    (openFullExpA P1 0 β (2 * Real.pi) (wilsonLoopObs P1 1 1) = Complex.exp (-(3 : ℂ) / (2 * (β : ℂ))) ∧
      Tendsto (fun P2 : ℕ => EWindowFull P1 P2 β (2 * Real.pi) (wilsonLoopObs P1 1 1)) atTop
        (𝓝 (Complex.exp (-(1 : ℂ) / (2 * (β : ℂ))))) ∧
      Complex.exp (-(3 : ℂ) / (2 * (β : ℂ))) ≠ Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)))) := by
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hopen_wl : ∀ γ : ℝ, openFullExpA P1 0 β γ (wilsonLoopObs P1 1 1) =
      Complex.exp (-(1 : ℂ) / (2 * (β : ℂ)) - (γ : ℂ) / (2 * (Real.pi : ℂ) * (β : ℂ))) := by
    intro γ
    rw [openFullExpA_independent_of_P2 P1 0 hβ γ, wilsonLoopObs, windowOpenExp_expObs P1 hβ γ,
      cSqSum_wilsonLoop hP1 1, cSum_wilsonLoop hP1 1]
    apply congrArg Complex.exp
    push_cast; field_simp [hβC, hpiC]; ring_nf; rw [Complex.I_sq]; ring
  refine ⟨fun γ hlo hhi c => ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [openFullExpA_independent_of_P2 P1 0 hβ γ]
    exact tendsto_EWindowFull_atTop_P2_expObs hP1 hβ hlo hhi c
  · rw [hopen_wl Real.pi]; apply congrArg Complex.exp; field_simp [hβC, hpiC]; ring
  · simpa using tendsto_EWindowFull_wilsonLoop_pi hP1 hP1 hβ
  · exact (wilsonLoop_order1_jump_at_pi hβ).2.2.2.2.symm
  · rw [hopen_wl (2 * Real.pi)]; apply congrArg Complex.exp; push_cast; field_simp [hβC, hpiC]; ring
  · have hper : (fun P2 : ℕ => EWindowFull P1 P2 β (2 * Real.pi) (wilsonLoopObs P1 1 1)) =
        (fun P2 : ℕ => EWindowFull P1 P2 β 0 (wilsonLoopObs P1 1 1)) := by
      ext P2; simpa using EWindowFull_periodic_gamma P1 P2 β 0 (wilsonLoopObs P1 1 1)
    rw [hper]
    have h := tendsto_EWindowFull_wilsonLoop hP1 hP1 hβ (by linarith [Real.pi_pos]) Real.pi_pos 1
    simpa using h
  · intro heq
    have hR : Real.exp (-(3 : ℝ) / (2 * β)) = Real.exp (-(1 : ℝ) / (2 * β)) := by
      have h1 : Complex.exp (-(3 : ℂ) / (2 * (β : ℂ))) = ((Real.exp (-(3 : ℝ) / (2 * β)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
      have h2 : Complex.exp (-(1 : ℂ) / (2 * (β : ℂ))) = ((Real.exp (-(1 : ℝ) / (2 * β)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
      rw [h1, h2] at heq; exact Complex.ofReal_injective heq
    have hinj := Real.exp_injective hR
    have hpos : (0 : ℝ) < 1 / β := by positivity
    have hdiff : -(3 : ℝ) / (2 * β) - -(1 : ℝ) / (2 * β) = -(1 / β) := by ring
    linarith

/-! ### Section 4.2: Model B (Wilson Weight `exp(β cos φ)`) Unrestricted Open-Boundary Integral -/

/-- Open-boundary Wilson-model expectation of a Wilson loop of area `A ≤ P1` and charge `k : ℤ`
in a lattice of `P1 + P2` plaquettes. -/
def wilsonOpenExpLoop (P1 P2 A : ℕ) (k : ℤ) (β γ : ℝ) : ℝ :=
  ((modeCoeff (wilsonWeight β) ((k : ℝ) + γ / (2 * Real.pi))) ^ A *
    (modeCoeff (wilsonWeight β) (γ / (2 * Real.pi))) ^ (P1 - A + P2)) /
  (modeCoeff (wilsonWeight β) (γ / (2 * Real.pi))) ^ (P1 + P2)

/-- Open-boundary Wilson-model expectation of a uniform local phase `exp(i μ ∑_{p < P1} φ_p)`
in a lattice of `P1 + P2` plaquettes. -/
def wilsonOpenExpLocalPhase (P1 P2 : ℕ) (μ β γ : ℝ) : ℝ :=
  ((modeCoeff (wilsonWeight β) (μ + γ / (2 * Real.pi))) ^ P1 *
    (modeCoeff (wilsonWeight β) (γ / (2 * Real.pi))) ^ P2) /
  (modeCoeff (wilsonWeight β) (γ / (2 * Real.pi))) ^ (P1 + P2)

/-- Whenever `A ≤ P1` and `modeCoeff (wilsonWeight β) (γ / (2 π)) ≠ 0`, the `P2` exterior plaquettes cancel
identically in the open-boundary Wilson model, giving exact area law `(φ(k + γ/(2π)) / φ(γ/(2π)))^A`. -/
theorem wilsonOpenExpLoop_eq {P1 P2 A : ℕ} (hA : A ≤ P1) (k : ℤ) (β γ : ℝ)
    (hden : modeCoeff (wilsonWeight β) (γ / (2 * Real.pi)) ≠ 0) :
    wilsonOpenExpLoop P1 P2 A k β γ =
      (modeCoeff (wilsonWeight β) ((k : ℝ) + γ / (2 * Real.pi)) /
        modeCoeff (wilsonWeight β) (γ / (2 * Real.pi))) ^ A := by
  unfold wilsonOpenExpLoop
  have hsplit : P1 + P2 = A + (P1 - A + P2) := by omega
  rw [hsplit, pow_add _ A (P1 - A + P2), mul_div_mul_right _ _ (pow_ne_zero _ hden), div_pow]

/-- Whenever `modeCoeff (wilsonWeight β) (γ / (2 π)) ≠ 0`, the `P2` exterior plaquettes cancel
identically for local phases in the open-boundary Wilson model. -/
theorem wilsonOpenExpLocalPhase_eq (P1 P2 : ℕ) (μ β γ : ℝ)
    (hden : modeCoeff (wilsonWeight β) (γ / (2 * Real.pi)) ≠ 0) :
    wilsonOpenExpLocalPhase P1 P2 μ β γ =
      (modeCoeff (wilsonWeight β) (μ + γ / (2 * Real.pi)) /
        modeCoeff (wilsonWeight β) (γ / (2 * Real.pi))) ^ P1 := by
  unfold wilsonOpenExpLocalPhase
  rw [pow_add, mul_div_mul_right _ _ (pow_ne_zero _ hden), div_pow]

/-- In the Wilson model (`β : ℝ`), `modeCoeff (wilsonWeight β) ν > 0` for all `|ν| ≤ 1 / 2`. -/
theorem wilson_modeCoeff_pos_on_half (β : ℝ) {ν : ℝ} (hν : |ν| ≤ 1 / 2) :
    0 < modeCoeff (wilsonWeight β) ν := by
  unfold modeCoeff wilsonWeight
  dsimp only
  apply mul_pos (by positivity)
  have hcont : Continuous (fun φ : ℝ => Real.exp (β * Real.cos φ) * Real.cos (ν * φ)) := by fun_prop
  have hnn : ∀ φ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ Real.exp (β * Real.cos φ) * Real.cos (ν * φ) := by
    intro φ hφ
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    have hφa : |φ| ≤ Real.pi := abs_le.mpr hφ
    have hmul : |ν * φ| ≤ Real.pi / 2 := by
      rw [abs_mul]
      calc |ν| * |φ| ≤ (1 / 2) * Real.pi :=
            mul_le_mul hν hφa (abs_nonneg φ) (by norm_num)
        _ = Real.pi / 2 := by ring
    exact abs_le.mp hmul
  have hpos0 : 0 < Real.exp (β * Real.cos 0) * Real.cos (ν * 0) := by
    simp [Real.exp_pos]
  exact intervalIntegral.integral_pos (by linarith [Real.pi_pos] : -Real.pi < Real.pi)
    hcont.continuousOn (fun φ hφ => hnn φ ⟨hφ.1.le, hφ.2⟩) ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, hpos0⟩

/-- **Real denominator zero in open-boundary Model B (Wilson weight) for EVERY `β ≥ 0`:**
unlike Gaussian Model A (where the open-boundary denominator never vanishes), double integration by
parts shows `modeCoeff (wilsonWeight β) ν` becomes strictly negative at large half-odd-integers
`ν = 2 m + 3 / 2`, so by the Intermediate Value Theorem there exists `ν > 1 / 2` where
`modeCoeff (wilsonWeight β) ν = 0`. -/
theorem wilson_modeCoeff_has_real_zero {β : ℝ} (hβ : 0 ≤ β) :
    ∃ ν : ℝ, 1 / 2 < ν ∧ modeCoeff (wilsonWeight β) ν = 0 := by
  -- Step 1: continuity of `ν ↦ modeCoeff (wilsonWeight β) ν`
  have hcont_mc : Continuous (fun ν : ℝ => modeCoeff (wilsonWeight β) ν) := by
    unfold modeCoeff wilsonWeight; dsimp only
    refine continuous_const.mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ν φ => Real.exp (β * Real.cos φ) * Real.cos (ν * φ)) (by fun_prop) (-Real.pi) Real.pi
  -- Step 2: double integration by parts bound at `ν = 2 m + 3 / 2` (`m : ℕ`)
  have hbound_neg : ∀ m : ℕ,
      let ν : ℝ := 2 * (m : ℝ) + 3 / 2
      ∫ φ in (-Real.pi)..Real.pi, Real.exp (β * Real.cos φ) * Real.cos (ν * φ) ≤
        -(2 * Real.exp (-β) / ν) + 2 * Real.pi * β * (1 + β) * Real.exp β / ν ^ 2 := by
    intro m ν
    have hνpos : 0 < ν := by dsimp only [ν]; positivity
    have hsin_pi : Real.sin (ν * Real.pi) = -1 := by
      have harg : ν * Real.pi = -(Real.pi / 2) + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp only [ν]; push_cast; ring
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have hsin_npi : Real.sin (ν * (-Real.pi)) = 1 := by
      rw [mul_neg, Real.sin_neg, hsin_pi, neg_neg]
    -- First IBP: `∫_{-π}^π u v' = [u v]_{-π}^π - ∫_{-π}^π u' v` with `u = exp(β cos φ)`, `v = sin(ν φ) / ν`
    have hibp1 : (∫ φ in (-Real.pi)..Real.pi, Real.exp (β * Real.cos φ) * Real.cos (ν * φ)) =
        Real.exp (β * Real.cos Real.pi) * (Real.sin (ν * Real.pi) / ν) -
        Real.exp (β * Real.cos (-Real.pi)) * (Real.sin (ν * (-Real.pi)) / ν) -
        ∫ φ in (-Real.pi)..Real.pi, (-β * Real.sin φ * Real.exp (β * Real.cos φ)) * (Real.sin (ν * φ) / ν) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun φ => Real.exp (β * Real.cos φ))
        (u' := fun φ => -β * Real.sin φ * Real.exp (β * Real.cos φ))
        (v := fun φ => Real.sin (ν * φ) / ν)
        (v' := fun φ => Real.cos (ν * φ))
        (a := -Real.pi) (b := Real.pi)
        (fun φ _ => by
          have hd := ((Real.hasDerivAt_cos φ).const_mul β).exp
          have hval : Real.exp (β * Real.cos φ) * (β * -Real.sin φ) = -β * Real.sin φ * Real.exp (β * Real.cos φ) := by ring
          rwa [hval] at hd)
        (fun φ _ => by
          have hd := ((hasDerivAt_id' φ).const_mul ν).sin.div_const ν
          have hval : Real.cos (ν * φ) * (ν * 1) / ν = Real.cos (ν * φ) := by field_simp [hνpos.ne']
          rwa [hval] at hd)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      exact h
    -- Second IBP on `∫_{-π}^π (sin φ * exp(β cos φ)) * sin(ν φ)`: boundary terms vanish since `sin(±π) = 0`!
    have hibp2 : (∫ φ in (-Real.pi)..Real.pi, (Real.sin φ * Real.exp (β * Real.cos φ)) * Real.sin (ν * φ)) =
        -(∫ φ in (-Real.pi)..Real.pi,
          ((Real.cos φ - β * Real.sin φ ^ 2) * Real.exp (β * Real.cos φ)) * (-(Real.cos (ν * φ) / ν))) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun φ => Real.sin φ * Real.exp (β * Real.cos φ))
        (u' := fun φ => (Real.cos φ - β * Real.sin φ ^ 2) * Real.exp (β * Real.cos φ))
        (v := fun φ => -(Real.cos (ν * φ) / ν))
        (v' := fun φ => Real.sin (ν * φ))
        (a := -Real.pi) (b := Real.pi)
        (fun φ _ => by
          have hd1 := Real.hasDerivAt_sin φ
          have hd2 := ((Real.hasDerivAt_cos φ).const_mul β).exp
          have hd := hd1.fun_mul hd2
          have hval : Real.cos φ * Real.exp (β * Real.cos φ) +
              Real.sin φ * (Real.exp (β * Real.cos φ) * (β * -Real.sin φ)) =
              (Real.cos φ - β * Real.sin φ ^ 2) * Real.exp (β * Real.cos φ) := by ring
          rwa [hval] at hd)
        (fun φ _ => by
          have hd := (((hasDerivAt_id' φ).const_mul ν).cos.div_const ν).neg
          have hval : -(-Real.sin (ν * φ) * (ν * 1) / ν) = Real.sin (ν * φ) := by field_simp [hνpos.ne']
          rwa [hval] at hd)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      simp only [Real.sin_pi, Real.sin_neg, neg_zero, zero_mul, sub_zero, zero_sub] at h
      exact h
    -- Combine both IBPs
    have hcomb : (∫ φ in (-Real.pi)..Real.pi, Real.exp (β * Real.cos φ) * Real.cos (ν * φ)) =
        -(2 * Real.exp (-β) / ν) +
        (β / ν ^ 2) * ∫ φ in (-Real.pi)..Real.pi,
          ((Real.cos φ - β * Real.sin φ ^ 2) * Real.exp (β * Real.cos φ)) * Real.cos (ν * φ) := by
      rw [hibp1, Real.cos_neg, Real.cos_pi, mul_neg_one, hsin_pi, hsin_npi]
      have hfactor : (∫ φ in (-Real.pi)..Real.pi,
            (-β * Real.sin φ * Real.exp (β * Real.cos φ)) * (Real.sin (ν * φ) / ν)) =
          -(β / ν) * ∫ φ in (-Real.pi)..Real.pi,
            (Real.sin φ * Real.exp (β * Real.cos φ)) * Real.sin (ν * φ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun φ _ => by ring
      have hfactor2 : (∫ φ in (-Real.pi)..Real.pi,
            ((Real.cos φ - β * Real.sin φ ^ 2) * Real.exp (β * Real.cos φ)) * (-(Real.cos (ν * φ) / ν))) =
          -(1 / ν) * ∫ φ in (-Real.pi)..Real.pi,
            ((Real.cos φ - β * Real.sin φ ^ 2) * Real.exp (β * Real.cos φ)) * Real.cos (ν * φ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun φ _ => by ring
      rw [hfactor, hibp2, hfactor2]; ring
    rw [hcomb]
    -- Bound the remaining integral by `2 π (1 + β) exp(β)`
    have hint_le : |∫ φ in (-Real.pi)..Real.pi,
        ((Real.cos φ - β * Real.sin φ ^ 2) * Real.exp (β * Real.cos φ)) * Real.cos (ν * φ)| ≤
        (1 + β) * Real.exp β * (Real.pi - (-Real.pi)) := by
      have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
        (f := fun φ => ((Real.cos φ - β * Real.sin φ ^ 2) * Real.exp (β * Real.cos φ)) * Real.cos (ν * φ))
        (C := (1 + β) * Real.exp β)
        (fun φ _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 : |Real.cos φ - β * Real.sin φ ^ 2| ≤ 1 + β := by
            calc |Real.cos φ - β * Real.sin φ ^ 2| ≤ |Real.cos φ| + |β * Real.sin φ ^ 2| := abs_sub _ _
              _ = |Real.cos φ| + β * |Real.sin φ| ^ 2 := by rw [abs_mul, abs_of_nonneg hβ, abs_pow]
              _ ≤ 1 + β * 1 ^ 2 := by
                  have hc1 := Real.abs_cos_le_one φ
                  have hs1 := Real.abs_sin_le_one φ
                  have hs2 : |Real.sin φ| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs1 2
                  nlinarith
              _ = 1 + β := by ring
          have h2 : Real.exp (β * Real.cos φ) ≤ Real.exp β := by
            apply Real.exp_le_exp.mpr
            have hc1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
            nlinarith
          have h3 : |Real.cos (ν * φ)| ≤ 1 := Real.abs_cos_le_one _
          calc |Real.cos φ - β * Real.sin φ ^ 2| * Real.exp (β * Real.cos φ) * |Real.cos (ν * φ)|
              ≤ ((1 + β) * Real.exp β) * 1 :=
                mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)) h3 (abs_nonneg _) (by positivity)
            _ = (1 + β) * Real.exp β := mul_one _)
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi - (-Real.pi))] at hnb
      exact hnb
    have hpos_le : (∫ φ in (-Real.pi)..Real.pi,
        ((Real.cos φ - β * Real.sin φ ^ 2) * Real.exp (β * Real.cos φ)) * Real.cos (ν * φ)) ≤
        (1 + β) * Real.exp β * (2 * Real.pi) := by
      have := le_abs_self (∫ φ in (-Real.pi)..Real.pi,
        ((Real.cos φ - β * Real.sin φ ^ 2) * Real.exp (β * Real.cos φ)) * Real.cos (ν * φ))
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpos_le (by positivity : 0 ≤ β / ν ^ 2)
    calc -(2 * Real.exp (-β) / ν) + (β / ν ^ 2) *
          (∫ φ in (-Real.pi)..Real.pi,
            ((Real.cos φ - β * Real.sin φ ^ 2) * Real.exp (β * Real.cos φ)) * Real.cos (ν * φ))
        ≤ -(2 * Real.exp (-β) / ν) + (β / ν ^ 2) * ((1 + β) * Real.exp β * (2 * Real.pi)) := by linarith
      _ = -(2 * Real.exp (-β) / ν) + 2 * Real.pi * β * (1 + β) * Real.exp β / ν ^ 2 := by ring
  -- Step 3: Pick large `m` where RHS < 0 and apply IVT on `[1/2, 2 m + 3/2]`
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.pi * β * (1 + β) * Real.exp (2 * β))
  let ν1 : ℝ := 2 * (m : ℝ) + 3 / 2
  have hν1_gt : 1 / 2 < ν1 := by dsimp only [ν1]; linarith
  have hν1_pos : 0 < ν1 := by linarith
  have hneg1 : modeCoeff (wilsonWeight β) ν1 < 0 := by
    unfold modeCoeff wilsonWeight; dsimp only
    apply mul_neg_of_pos_of_neg (by positivity)
    have hb := hbound_neg m
    dsimp only at hb
    have hstrict : -(2 * Real.exp (-β) / ν1) + 2 * Real.pi * β * (1 + β) * Real.exp β / ν1 ^ 2 < 0 := by
      have hν1_big : Real.pi * β * (1 + β) * Real.exp (2 * β) < ν1 := by dsimp only [ν1]; linarith
      have hexp2 : Real.exp β / Real.exp (-β) = Real.exp (2 * β) := by
        rw [← Real.exp_sub]; congr 1; ring
      have h1 : 2 * Real.pi * β * (1 + β) * Real.exp β < 2 * Real.exp (-β) * ν1 := by
        have hmul := mul_lt_mul_of_pos_left hν1_big (by positivity : 0 < 2 * Real.exp (-β))
        have hrew : 2 * Real.exp (-β) * (Real.pi * β * (1 + β) * Real.exp (2 * β)) =
            2 * Real.pi * β * (1 + β) * Real.exp β := by
          rw [← hexp2]; field_simp [(Real.exp_pos (-β)).ne']
        linarith
      have h2 : 2 * Real.pi * β * (1 + β) * Real.exp β / ν1 ^ 2 < 2 * Real.exp (-β) / ν1 := by
        rw [div_lt_div_iff₀ (pow_pos hν1_pos 2) hν1_pos]
        nlinarith
      linarith
    linarith
  have hpos_half : 0 < modeCoeff (wilsonWeight β) (1 / 2) :=
    wilson_modeCoeff_pos_on_half β (by norm_num)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (modeCoeff (wilsonWeight β) ν1) (modeCoeff (wilsonWeight β) (1 / 2)) :=
    ⟨hneg1.le, hpos_half.le⟩
  obtain ⟨ν0, hν0_mem, hν0_eq⟩ := intermediate_value_Icc' hν1_gt.le hcont_mc.continuousOn h0_mem
  have hν0_gt : 1 / 2 < ν0 := lt_of_le_of_ne hν0_mem.1 (fun heq => by
    dsimp only at hν0_eq; rw [heq, hν0_eq] at hpos_half; exact lt_irrefl 0 hpos_half)
  exact ⟨ν0, hν0_gt, hν0_eq⟩

/-! ### Section 4.3: Role of 2D Abelian Factorization — Coupled-Interface Deformation -/

/-- Interface-coupled fixed-charge window integral with linear screening correlation `κ : ℝ`,
replacing the independent-plaquette exterior kernel `gExt P2 β (q - Q_1)` by
`gExt P2 β (q - (1 + κ) * Q_1)`. -/
def coupledSectorInt (P1 P2 : ℕ) (β κ : ℝ) (q : ℤ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  ∫ x : Fin P1 → ℝ,
    F x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
      (gExt P2 β ((q : ℝ) - (1 + κ) * windowCharge x) : ℂ)

/-- Normalized fixed-charge expectation in the interface-coupled model. -/
def E_coupledFixedQ (P1 P2 : ℕ) (β κ : ℝ) (q : ℤ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  coupledSectorInt P1 P2 β κ q F / coupledSectorInt P1 P2 β κ q (fun _ => 1)

/-- Truncated sector-summed numerator in the interface-coupled model. -/
def ZCoupledTrunc (P1 P2 N : ℕ) (β κ γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * coupledSectorInt P1 P2 β κ q F

/-- Truncated expectation ratio in the interface-coupled model. -/
def ECoupledTrunc (P1 P2 N : ℕ) (β κ γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  ZCoupledTrunc P1 P2 N β κ γ F / ZCoupledTrunc P1 P2 N β κ γ (fun _ => 1)

/-- Exact closed-form evaluation of `coupledSectorInt P1 P2 β κ q (expObs c)` (`1 ≤ P1, 1 ≤ P2, β > 0, κ : ℝ`),
with effective area `P_η = P2 + (1 + κ)² P1 > 0`. -/
theorem coupledSectorInt_expObs {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2) {β : ℝ} (hβ : 0 < β)
    (κ : ℝ) (q : ℤ) (c : Fin P1 → ℂ) :
    let η : ℝ := 1 + κ
    let Pη : ℝ := (P2 : ℝ) + η ^ 2 * (P1 : ℝ)
    coupledSectorInt P1 P2 β κ q (expObs c) =
      (((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt Pη *
          Real.exp (-(2 * Real.pi ^ 2 * β / Pη) * (q : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ)) +
          ((2 * Real.pi * η * (q : ℝ) / Pη : ℝ) : ℂ) * cSum c -
          ((η ^ 2 : ℝ) : ℂ) * (cSum c) ^ 2 / (2 * (β : ℂ) * (Pη : ℂ))) := by
  intro η Pη
  have hP2pos : (0 : ℝ) < P2 := by exact_mod_cast (by omega : 0 < P2)
  have hPηpos : 0 < Pη := by dsimp only [Pη]; positivity
  have h2piβ : 0 < 2 * Real.pi * β := by positivity
  unfold coupledSectorInt
  let K : (Fin P1 → ℝ) → ℝ → ℂ := fun x s =>
    expObs c x *
      (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
      (((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
      Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
      Complex.exp (Complex.I * ((2 * Real.pi * ((q : ℝ) - η * windowCharge x) : ℝ) : ℂ) * (s : ℂ))
  have hK_eq : ∀ x : Fin P1 → ℝ,
      expObs c x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
          (gExt P2 β ((q : ℝ) - η * windowCharge x) : ℂ) =
        ∫ s : ℝ, K x s := by
    intro x
    rw [gExt_eq_fourier_integral hP2 hβ ((q : ℝ) - η * windowCharge x), ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_); dsimp only [K]; ring
  have hrew_int : (∫ x : Fin P1 → ℝ,
      expObs c x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
        (gExt P2 β ((q : ℝ) - (1 + κ) * windowCharge x) : ℂ)) =
      ∫ x : Fin P1 → ℝ, ∫ s : ℝ, K x s :=
    integral_congr_ae (Filter.Eventually.of_forall hK_eq)
  rw [hrew_int]
  have hInt : Integrable (Function.uncurry K) (volume.prod volume) := by
    let gx : (Fin P1 → ℝ) → ℝ := fun x =>
      (1 / (2 * Real.pi)) ^ P1 *
        Real.exp (-(β / 2) * (∑ p : Fin P1, (x p) ^ 2) + ∑ p : Fin P1, (c p).re * x p)
    let hs : ℝ → ℝ := fun s =>
      (2 * Real.pi * β) ^ (-((P2 : ℝ) / 2)) * Real.exp (-((P2 : ℝ) / (2 * β)) * s ^ 2)
    have hgx_int : Integrable gx volume := by
      have hC := GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := Fin P1)
        (b := ((β / 2 : ℝ) : ℂ)) (by simp only [Complex.ofReal_re]; positivity) (fun p => ((c p).re : ℂ))
      have hre : Integrable (fun x : Fin P1 → ℝ =>
          Real.exp (-(β / 2) * (∑ p : Fin P1, (x p) ^ 2) + ∑ p : Fin P1, (c p).re * x p)) volume := by
        refine hC.norm.congr (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        have harg : -(((β / 2 : ℝ) : ℂ)) * ∑ i : Fin P1, (x i : ℂ) ^ 2 +
            ∑ i : Fin P1, ((c i).re : ℂ) * (x i : ℂ) =
            (((-(β / 2) * ∑ p : Fin P1, (x p) ^ 2 + ∑ p : Fin P1, (c p).re * x p : ℝ) : ℂ)) := by
          push_cast; rfl
        rw [harg, Complex.norm_exp_ofReal]
      exact hre.const_mul _
    have hhs_int : Integrable hs volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < (P2 : ℝ) / (2 * β))).const_mul _
    have hmeas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) := by
      refine Continuous.aestronglyMeasurable ?_
      unfold Function.uncurry K expObs windowCharge; fun_prop
    refine (hgx_int.mul_prod hhs_int).mono' hmeas (Filter.Eventually.of_forall fun ⟨x, s⟩ => ?_)
    dsimp only [Function.uncurry, K, gx, hs]
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have hnorm_phase : ‖Complex.exp (Complex.I * ((2 * Real.pi * ((q : ℝ) - η * windowCharge x) : ℝ) : ℂ) * (s : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hnorm_exp_s : ‖Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2)‖ =
        Real.exp (-((P2 : ℝ) / (2 * β)) * s ^ 2) := by
      have harg : -(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2 =
          (((-((P2 : ℝ) / (2 * β)) * s ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
      rw [harg, Complex.norm_exp_ofReal]
    have hnorm_pre : ‖(((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ)‖ =
        (2 * Real.pi * β) ^ (-((P2 : ℝ) / 2)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos h2piβ _).le]
    have hnorm_obs : ‖expObs c x‖ = Real.exp (∑ p : Fin P1, (c p).re * x p) := by
      unfold expObs; rw [Complex.norm_exp]; congr 1
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_; simp [Complex.mul_re]
    have hnorm_prod : ‖∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)‖ =
        (1 / (2 * Real.pi)) ^ P1 * Real.exp (-(β / 2) * (∑ p : Fin P1, (x p) ^ 2)) := by
      rw [norm_prod]
      have hterm : ∀ p : Fin P1,
          ‖((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)‖ =
            (1 / (2 * Real.pi)) * Real.exp (-(β / 2) * (x p) ^ 2) := by
        intro p; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, div_eq_inv_mul]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum]
    rw [hnorm_phase, hnorm_exp_s, hnorm_pre, hnorm_obs, hnorm_prod, mul_one]
    have hexp_add : Real.exp (∑ p : Fin P1, (c p).re * x p) *
        Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2) =
        Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2 + ∑ p : Fin P1, (c p).re * x p) := by
      rw [← Real.exp_add, add_comm]
    calc Real.exp (∑ p : Fin P1, (c p).re * x p) *
          ((1 / (2 * Real.pi)) ^ P1 * Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2)) *
          (2 * Real.pi * β) ^ (-((P2 : ℝ) / 2)) * Real.exp (-((P2 : ℝ) / (2 * β)) * s ^ 2)
        = (1 / (2 * Real.pi)) ^ P1 *
            (Real.exp (∑ p : Fin P1, (c p).re * x p) *
              Real.exp (-(β / 2) * ∑ p : Fin P1, (x p) ^ 2)) *
            ((2 * Real.pi * β) ^ (-((P2 : ℝ) / 2)) * Real.exp (-((P2 : ℝ) / (2 * β)) * s ^ 2)) := by ring
      _ = _ := by rw [hexp_add]
      _ ≤ _ := le_rfl
  rw [MeasureTheory.integral_integral_swap hInt]
  have hinner : ∀ s : ℝ, (∫ x : Fin P1 → ℝ, K x s) =
      (((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        Complex.exp (-(((Pη / (2 * β) : ℝ) : ℂ)) * (s : ℂ) ^ 2 +
          Complex.I * (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) - (η : ℂ) * cSum c / (β : ℂ)) * (s : ℂ) + 0) := by
    intro s
    let cs : Fin P1 → ℂ := fun p => c p - Complex.I * (η : ℂ) * (s : ℂ)
    have hK_split : ∀ x : Fin P1 → ℝ,
        K x s = ((((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
            Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ))) *
          (expObs cs x * (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ))) := by
      intro x; dsimp only [K]; unfold expObs windowCharge
      have hphase : Complex.exp (Complex.I * ((2 * Real.pi * ((q : ℝ) - η * ((∑ p : Fin P1, x p) / (2 * Real.pi))) : ℝ) : ℂ) * (s : ℂ)) =
          Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
            Complex.exp (-(Complex.I * (η : ℂ) * (s : ℂ)) * (∑ p : Fin P1, (x p : ℂ))) := by
        rw [← Complex.exp_add]; apply congrArg Complex.exp
        have hmul : 2 * Real.pi * ((q : ℝ) - η * ((∑ p : Fin P1, x p) / (2 * Real.pi))) =
            2 * Real.pi * (q : ℝ) - η * ∑ p : Fin P1, x p := by field_simp [Real.pi_ne_zero]
        rw [hmul]; push_cast; ring
      rw [hphase]
      have hcomb : Complex.exp (∑ p : Fin P1, c p * (x p : ℂ)) *
            Complex.exp (-(Complex.I * (η : ℂ) * (s : ℂ)) * ∑ p : Fin P1, (x p : ℂ)) =
          Complex.exp (∑ p : Fin P1, cs p * (x p : ℂ)) := by
        rw [← Complex.exp_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun p _ => ?_; dsimp only [cs]; ring
      calc Complex.exp (∑ p : Fin P1, c p * (x p : ℂ)) *
            (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) *
            (((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
            (Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
              Complex.exp (-(Complex.I * (η : ℂ) * (s : ℂ)) * ∑ p : Fin P1, (x p : ℂ)))
          = ((((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
              Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
              Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ))) *
            ((Complex.exp (∑ p : Fin P1, c p * (x p : ℂ)) *
              Complex.exp (-(Complex.I * (η : ℂ) * (s : ℂ)) * ∑ p : Fin P1, (x p : ℂ))) *
              (∏ p : Fin P1, ((Real.exp (-(β / 2) * (x p) ^ 2) / (2 * Real.pi) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hcomb]
    simp_rw [hK_split, MeasureTheory.integral_const_mul]
    rw [windowGaussianInt_expObs P1 hβ cs]
    have hpow : (((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
        (((2 * Real.pi * β : ℝ) ^ (-((P1 : ℝ) / 2)) : ℝ) : ℂ) =
        (((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add h2piβ]; congr 2; push_cast; ring
    have hsq : cSqSum cs = cSqSum c - 2 * Complex.I * (η : ℂ) * (s : ℂ) * cSum c -
        (P1 : ℂ) * (η : ℂ) ^ 2 * (s : ℂ) ^ 2 := by
      unfold cSqSum cSum
      have hexp : ∀ p : Fin P1, (cs p) ^ 2 = (c p) ^ 2 - 2 * Complex.I * (η : ℂ) * (s : ℂ) * c p -
          (η : ℂ) ^ 2 * (s : ℂ) ^ 2 := by
        intro p; dsimp only [cs]; ring_nf; rw [Complex.I_sq]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsq]
    have hexps : Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
          Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
          Complex.exp ((cSqSum c - 2 * Complex.I * (η : ℂ) * (s : ℂ) * cSum c -
            (P1 : ℂ) * (η : ℂ) ^ 2 * (s : ℂ) ^ 2) / (2 * (β : ℂ))) =
        Complex.exp (cSqSum c / (2 * (β : ℂ))) *
          Complex.exp (-(((Pη / (2 * β) : ℝ) : ℂ)) * (s : ℂ) ^ 2 +
            Complex.I * (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) - (η : ℂ) * cSum c / (β : ℂ)) * (s : ℂ) + 0) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      apply congrArg Complex.exp; dsimp only [Pη]; push_cast
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      field_simp [hβC]; ring
    calc (((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
          Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
          Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
          ((((2 * Real.pi * β : ℝ) ^ (-((P1 : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp ((cSqSum c - 2 * Complex.I * (η : ℂ) * (s : ℂ) * cSum c -
              (P1 : ℂ) * (η : ℂ) ^ 2 * (s : ℂ) ^ 2) / (2 * (β : ℂ))))
        = ((((2 * Real.pi * β : ℝ) ^ (-((P2 : ℝ) / 2)) : ℝ) : ℂ) *
            (((2 * Real.pi * β : ℝ) ^ (-((P1 : ℝ) / 2)) : ℝ) : ℂ)) *
          (Complex.exp (-(((P2 : ℝ) / (2 * β) : ℝ) : ℂ) * (s : ℂ) ^ 2) *
            Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
            Complex.exp ((cSqSum c - 2 * Complex.I * (η : ℂ) * (s : ℂ) * cSum c -
              (P1 : ℂ) * (η : ℂ) ^ 2 * (s : ℂ) ^ 2) / (2 * (β : ℂ)))) := by ring
      _ = _ := by rw [hpow, hexps]; ring
  simp_rw [hinner, MeasureTheory.integral_const_mul]
  have hb_neg : (-(((Pη / (2 * β) : ℝ) : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.ofReal_re]; linarith [div_pos hPηpos (mul_pos two_pos hβ)]
  rw [integral_cexp_quadratic hb_neg, neg_neg]
  have hcpow : ((Real.pi : ℂ) / (((Pη / (2 * β) : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
      (((2 * Real.pi * β : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt Pη : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (((Pη / (2 * β) : ℝ) : ℂ)) = (((2 * Real.pi * β / Pη : ℝ) : ℂ)) := by
      push_cast; field_simp [hβ.ne', hPηpos.ne']
    rw [hdiv, show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
    congr 1; rw [Real.div_rpow h2piβ.le hPηpos.le, Real.sqrt_eq_rpow]
  rw [hcpow]
  have hpow_g : (((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
      (((2 * Real.pi * β : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt Pη : ℝ) : ℂ) =
      ((((2 * Real.pi * β : ℝ) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt Pη : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [mul_div_assoc', ← Real.rpow_add h2piβ]; congr 2; ring
  have hexp_comb : Complex.exp (cSqSum c / (2 * (β : ℂ))) *
      Complex.exp (0 - (Complex.I * (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) - (η : ℂ) * cSum c / (β : ℂ))) ^ 2 /
        (4 * -(((Pη / (2 * β) : ℝ) : ℂ)))) =
      ((Real.exp (-(2 * Real.pi ^ 2 * β / Pη) * (q : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ)) +
          ((2 * Real.pi * η * (q : ℝ) / Pη : ℝ) : ℂ) * cSum c -
          ((η ^ 2 : ℝ) : ℂ) * (cSum c) ^ 2 / (2 * (β : ℂ) * (Pη : ℂ))) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    apply congrArg Complex.exp
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hPηC : (Pη : ℂ) ≠ 0 := by exact_mod_cast hPηpos.ne'
    push_cast; field_simp [hβC, hPηC]; ring_nf; rw [Complex.I_sq]; ring
  calc (((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        ((((2 * Real.pi * β : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt Pη : ℝ) : ℂ) *
          Complex.exp (0 - (Complex.I * (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) - (η : ℂ) * cSum c / (β : ℂ))) ^ 2 /
            (4 * -(((Pη / (2 * β) : ℝ) : ℂ)))))
      = ((((2 * Real.pi * β : ℝ) ^ (-(((P1 + P2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
          (((2 * Real.pi * β : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt Pη : ℝ) : ℂ)) *
        (Complex.exp (cSqSum c / (2 * (β : ℂ))) *
          Complex.exp (0 - (Complex.I * (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) - (η : ℂ) * cSum c / (β : ℂ))) ^ 2 /
            (4 * -(((Pη / (2 * β) : ℝ) : ℂ))))) := by ring
    _ = _ := by rw [hpow_g, hexp_comb]; push_cast; ring

/-- **Role of 2D abelian factorization (`1 ≤ P1, β > 0, κ : ℝ`):**
under the interface-coupling deformation `gExt P2 β (q - (1 + κ) Q_1)`:
1. Fixed-`q` collapse to `windowOpenExp P1 β 0 (expObs c)` SURVIVES for all `κ : ℝ`;
2. Away-from-Dirichlet-zero Order-2 collapse (`D_N(γ) ≠ 0`) SURVIVES for all `κ : ℝ`;
3. At every Dirichlet zero in `(0, 2 π)` (`γ = 2 π k / (2 N + 1)`, `N ≥ 1, 1 ≤ k ≤ 2 N`), both
   the numerator and denominator sector sums (after dividing out the common `q = 0` Gaussian
   prefactor) vanish at leading `O(1)` order and are `O(1/Pη) = O(1/P2)`
   (`Pη = P2 + (1 + κ)² P1`), with the denominator surviving at nonzero `1/Pη` order
   (`-(2 π² β) * dirichletMom2 N γ ≠ 0`) while the numerator's `1/Pη` coefficient vanishes iff
   `1 + (1 + κ) * I * S(c) / (π β) * tan(γ / 2) = 0`; taking their ratio leaves a finite `O(1)`
   normalized-ratio limit whose Dirichlet-zero shift scales linearly with `(1 + κ)`:
   `ECoupledTrunc → exp(T(c)/(2β)) * (1 + (1 + κ) * I * S(c) / (π β) * tan(γ / 2))`
   (nonzero relative to the `κ = -1` decoupled limit whenever `(1 + κ) * S(c) ≠ 0`),
   showing that the bare-`Q_1` (`κ = 0`) Dirichlet-zero shift depends on 2D abelian plaquette independence. -/
theorem coupled_interface_factorization_comparison {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    (κ : ℝ) (c : Fin P1 → ℂ) :
    (∀ q : ℤ, Tendsto (fun P2 : ℕ => E_coupledFixedQ P1 P2 β κ q (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c)))) ∧
    (∀ N : ℕ, ∀ γ : ℝ, dirichletKernel N γ ≠ 0 →
      Tendsto (fun P2 : ℕ => ECoupledTrunc P1 P2 N β κ γ (expObs c)) atTop
        (𝓝 (windowOpenExp P1 β 0 (expObs c)))) ∧
    (∀ N k : ℕ, 1 ≤ N → 1 ≤ k → k ≤ 2 * N →
      let γ : ℝ := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
      Tendsto (fun P2 : ℕ => ECoupledTrunc P1 P2 N β κ γ (expObs c)) atTop
        (𝓝 (Complex.exp (cSqSum c / (2 * (β : ℂ))) *
          (1 + ((1 + κ : ℝ) : ℂ) * Complex.I * cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (Real.tan (γ / 2) : ℂ))))) := by
  let η : ℝ := 1 + κ
  let Pη : ℕ → ℝ := fun P2 => (P2 : ℝ) + η ^ 2 * (P1 : ℝ)
  have hPη_pos : ∀ P2 : ℕ, 1 ≤ P2 → 0 < Pη P2 := fun P2 hP2 => by
    have hP2pos : (0 : ℝ) < P2 := by exact_mod_cast (by omega : 0 < P2)
    dsimp only [Pη]; positivity
  have hPη_top : Tendsto Pη atTop atTop :=
    tendsto_atTop_add_const_right atTop (η ^ 2 * (P1 : ℝ)) tendsto_natCast_atTop_atTop
  have hinvC : Tendsto (fun P2 : ℕ => (1 : ℂ) / (Pη P2 : ℂ)) atTop (𝓝 0) := by
    have hR : Tendsto (fun P2 : ℕ => (1 : ℝ) / Pη P2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hPη_top
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hR
    refine h.congr fun P2 => ?_
    simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_one]
  have h1_obs : (fun _ : Fin P1 → ℝ => (1 : ℂ)) = expObs (fun _ : Fin P1 => (0 : ℂ)) := by
    ext x; unfold expObs; simp
  have hc0 : cSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSum; simp
  have hc0sq : cSqSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSqSum; simp
  have hcoupled_one : ∀ P2 : ℕ, 1 ≤ P2 → ∀ q : ℤ,
      coupledSectorInt P1 P2 β κ q (fun _ => 1) =
        (((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt (Pη P2) *
          Real.exp (-(2 * Real.pi ^ 2 * β / Pη P2) * (q : ℝ) ^ 2) : ℝ) : ℂ) := by
    intro P2 hP2 q
    rw [h1_obs, coupledSectorInt_expObs hP1 hP2 hβ κ q (fun _ => 0)]
    dsimp only [Pη, η]; rw [hc0, hc0sq]; simp
  have hpre_pos : ∀ P2 : ℕ, 1 ≤ P2 →
      0 < (2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt (Pη P2) := by
    intro P2 hP2
    have := hPη_pos P2 hP2
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr this)
  have hfixed : ∀ q : ℤ, Tendsto (fun P2 : ℕ => E_coupledFixedQ P1 P2 β κ q (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) := by
    intro q
    have hrew : ∀ᶠ P2 : ℕ in atTop,
        E_coupledFixedQ P1 P2 β κ q (expObs c) =
          Complex.exp (cSqSum c / (2 * (β : ℂ)) +
            ((2 * Real.pi * η * (q : ℝ) / Pη P2 : ℝ) : ℂ) * cSum c -
            ((η ^ 2 : ℝ) : ℂ) * (cSum c) ^ 2 / (2 * (β : ℂ) * (Pη P2 : ℂ))) := by
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      unfold E_coupledFixedQ
      rw [coupledSectorInt_expObs hP1 hP2 hβ κ q c, hcoupled_one P2 hP2 q]
      have hne : (((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt (Pη P2) *
          Real.exp (-(2 * Real.pi ^ 2 * β / Pη P2) * (q : ℝ) ^ 2) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos (hpre_pos P2 hP2) (Real.exp_pos _)).ne'
      exact mul_div_cancel_left₀ _ hne
    rw [tendsto_congr' hrew, windowOpenExp_expObs P1 hβ 0 c]
    have ht1 : Tendsto (fun P2 : ℕ => ((2 * Real.pi * η * (q : ℝ) / Pη P2 : ℝ) : ℂ) * cSum c) atTop (𝓝 0) := by
      have h := (hinvC.const_mul (((2 * Real.pi * η * (q : ℝ) : ℝ) : ℂ))).mul_const (cSum c)
      rw [mul_zero, zero_mul] at h; exact h.congr fun P2 => by push_cast; ring
    have ht2 : Tendsto (fun P2 : ℕ => ((η ^ 2 : ℝ) : ℂ) * (cSum c) ^ 2 / (2 * (β : ℂ) * (Pη P2 : ℂ))) atTop (𝓝 0) := by
      have h := hinvC.const_mul (((η ^ 2 : ℝ) : ℂ) * (cSum c) ^ 2 / (2 * (β : ℂ)))
      rw [mul_zero] at h; exact h.congr fun P2 => by ring
    have harg : Tendsto (fun P2 : ℕ => cSqSum c / (2 * (β : ℂ)) +
        ((2 * Real.pi * η * (q : ℝ) / Pη P2 : ℝ) : ℂ) * cSum c -
        ((η ^ 2 : ℝ) : ℂ) * (cSum c) ^ 2 / (2 * (β : ℂ) * (Pη P2 : ℂ)))
        atTop (𝓝 (cSqSum c / (2 * (β : ℂ)) + Complex.I * ((0 : ℝ) / (2 * (Real.pi : ℂ) * (β : ℂ))) * cSum c)) := by
      simpa using (tendsto_const_nhds.add ht1).sub ht2
    exact Complex.continuous_exp.continuousAt.tendsto.comp harg
  -- Helper: `Pη P2 * (exp(z / Pη P2) - 1) → z`
  have hslope_Pη : ∀ z : ℂ,
      Tendsto (fun P2 : ℕ => (Pη P2 : ℂ) * (Complex.exp (z / (Pη P2 : ℂ)) - 1)) atTop (𝓝 z) := by
    intro z
    have hder : HasDerivAt (fun w : ℂ => Complex.exp (z * w)) z 0 := by
      simpa [mul_zero, Complex.exp_zero] using ((hasDerivAt_id (0 : ℂ)).const_mul z).cexp
    have hinv_nhds : Tendsto (fun P2 : ℕ => (1 : ℂ) / (Pη P2 : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hinvC, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact div_ne_zero one_ne_zero (by exact_mod_cast (hPη_pos P2 hP2).ne')
    refine (hder.tendsto_slope_zero.comp hinv_nhds).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    simp only [Function.comp_def, smul_eq_mul, mul_zero, Complex.exp_zero, zero_add]
    have hne : (Pη P2 : ℂ) ≠ 0 := by exact_mod_cast (hPη_pos P2 hP2).ne'
    field_simp [hne]
  refine ⟨hfixed, ?_, ?_⟩
  · intro N γ hD
    have hrat_q : ∀ q : ℤ,
        Tendsto (fun P2 : ℕ => ((Real.exp (-(2 * Real.pi ^ 2 * β / Pη P2) * (q : ℝ) ^ 2) : ℝ) : ℂ))
          atTop (𝓝 1) := by
      intro q
      have harg : Tendsto (fun P2 : ℕ => -(2 * Real.pi ^ 2 * β / Pη P2) * (q : ℝ) ^ 2) atTop (𝓝 0) := by
        have hR0 : Tendsto (fun P2 : ℕ => (1 : ℝ) / Pη P2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hPη_top
        have h := hR0.const_mul (-(2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2))
        rw [mul_zero] at h; exact h.congr fun P2 => by ring
      have hR : Tendsto (fun P2 : ℕ => Real.exp (-(2 * Real.pi ^ 2 * β / Pη P2) * (q : ℝ) ^ 2)) atTop (𝓝 1) := by
        have h := Real.continuous_exp.continuousAt.tendsto.comp harg
        rw [Real.exp_zero] at h; exact h.congr fun P2 => rfl
      have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hR
      rw [Complex.ofReal_one] at hC; exact hC.congr fun P2 => rfl
    have hnum : Tendsto (fun P2 : ℕ =>
        ZCoupledTrunc P1 P2 N β κ γ (expObs c) / coupledSectorInt P1 P2 β κ 0 (fun _ => 1))
        atTop (𝓝 (dirichletKernel N γ * windowOpenExp P1 β 0 (expObs c))) := by
      have hrew : ∀ᶠ P2 : ℕ in atTop,
          ZCoupledTrunc P1 P2 N β κ γ (expObs c) / coupledSectorInt P1 P2 β κ 0 (fun _ => 1) =
            ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                ((Real.exp (-(2 * Real.pi ^ 2 * β / Pη P2) * (q : ℝ) ^ 2) : ℝ) : ℂ) *
                E_coupledFixedQ P1 P2 β κ q (expObs c) := by
        filter_upwards [eventually_ge_atTop 1] with P2 hP2
        unfold ZCoupledTrunc E_coupledFixedQ; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [coupledSectorInt_expObs hP1 hP2 hβ κ q c, hcoupled_one P2 hP2 q, hcoupled_one P2 hP2 0]
        simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one]
        have hpre_ne : (((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt (Pη P2) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (hpre_pos P2 hP2).ne'
        have hexp_ne : ((Real.exp (-(2 * Real.pi ^ 2 * β / Pη P2) * (q : ℝ) ^ 2) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.exp_pos _).ne'
        push_cast; field_simp [hpre_ne, hexp_ne]
      rw [tendsto_congr' hrew]
      have hlim : dirichletKernel N γ * windowOpenExp P1 β 0 (expObs c) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * 1 * windowOpenExp P1 β 0 (expObs c) := by
        unfold dirichletKernel; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [hlim]
      exact tendsto_finset_sum_complex _ fun q _ => ((hrat_q q).const_mul _).mul (hfixed q)
    have hden : Tendsto (fun P2 : ℕ =>
        ZCoupledTrunc P1 P2 N β κ γ (fun _ => 1) / coupledSectorInt P1 P2 β κ 0 (fun _ => 1))
        atTop (𝓝 (dirichletKernel N γ)) := by
      have hrew : ∀ᶠ P2 : ℕ in atTop,
          ZCoupledTrunc P1 P2 N β κ γ (fun _ => 1) / coupledSectorInt P1 P2 β κ 0 (fun _ => 1) =
            ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                ((Real.exp (-(2 * Real.pi ^ 2 * β / Pη P2) * (q : ℝ) ^ 2) : ℝ) : ℂ) := by
        filter_upwards [eventually_ge_atTop 1] with P2 hP2
        unfold ZCoupledTrunc; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hcoupled_one P2 hP2 q, hcoupled_one P2 hP2 0]
        simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one]
        have hpre_ne : (((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt (Pη P2) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (hpre_pos P2 hP2).ne'
        rw [Complex.ofReal_mul, mul_div_assoc, mul_div_cancel_left₀ _ hpre_ne]
      rw [tendsto_congr' hrew]
      have hlim : dirichletKernel N γ = ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * 1 := by
        unfold dirichletKernel; refine Finset.sum_congr rfl fun q _ => by ring
      rw [hlim]
      exact tendsto_finset_sum_complex _ fun q _ => (hrat_q q).const_mul _
    have hrew_E : ∀ᶠ P2 : ℕ in atTop,
        ECoupledTrunc P1 P2 N β κ γ (expObs c) =
          (ZCoupledTrunc P1 P2 N β κ γ (expObs c) / coupledSectorInt P1 P2 β κ 0 (fun _ => 1)) /
          (ZCoupledTrunc P1 P2 N β κ γ (fun _ => 1) / coupledSectorInt P1 P2 β κ 0 (fun _ => 1)) := by
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      have hne : coupledSectorInt P1 P2 β κ 0 (fun _ => 1) ≠ 0 := by
        rw [hcoupled_one P2 hP2 0]; exact_mod_cast (mul_pos (hpre_pos P2 hP2) (Real.exp_pos _)).ne'
      unfold ECoupledTrunc; rw [div_div_div_cancel_right₀ hne]
    rw [tendsto_congr' hrew_E]
    have hdiv := hnum.div hden hD
    rwa [mul_div_cancel_left₀ _ hD] at hdiv
  · intro N k hN hk1 hk2 γ
    obtain ⟨hD0, hM2_ne, hratio⟩ := dirichlet_at_root hN hk1 hk2
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hexp_expand : ∀ c' : Fin P1 → ℂ,
        Tendsto (fun P2 : ℕ => (Pη P2 : ℂ) *
            (ZCoupledTrunc P1 P2 N β κ γ (expObs c') / coupledSectorInt P1 P2 β κ 0 (fun _ => 1)))
          atTop
          (𝓝 (Complex.exp (cSqSum c' / (2 * (β : ℂ))) *
            (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ +
              2 * (Real.pi : ℂ) * (η : ℂ) * cSum c' * dirichletMom1 N γ))) := by
      intro c'
      have hrew : ∀ᶠ P2 : ℕ in atTop,
          (Pη P2 : ℂ) * (ZCoupledTrunc P1 P2 N β κ γ (expObs c') / coupledSectorInt P1 P2 β κ 0 (fun _ => 1)) =
            Complex.exp (cSqSum c' / (2 * (β : ℂ))) *
              ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                  ((Pη P2 : ℂ) *
                    (Complex.exp ((-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2) +
                        2 * (Real.pi : ℂ) * (η : ℂ) * (q : ℂ) * cSum c' -
                        (η : ℂ) ^ 2 * (cSum c') ^ 2 / (2 * (β : ℂ))) / (Pη P2 : ℂ)) - 1)) := by
        filter_upwards [eventually_ge_atTop 1] with P2 hP2
        have hsub : ZCoupledTrunc P1 P2 N β κ γ (expObs c') / coupledSectorInt P1 P2 β κ 0 (fun _ => 1) =
            ZCoupledTrunc P1 P2 N β κ γ (expObs c') / coupledSectorInt P1 P2 β κ 0 (fun _ => 1) -
              Complex.exp (cSqSum c' / (2 * (β : ℂ))) * dirichletKernel N γ := by rw [hD0, mul_zero, sub_zero]
        rw [hsub]; unfold ZCoupledTrunc dirichletKernel
        rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [coupledSectorInt_expObs hP1 hP2 hβ κ q c', hcoupled_one P2 hP2 0]
        simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one]
        have hpre_ne : (((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt (Pη P2) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (hpre_pos P2 hP2).ne'
        have hPηC : (Pη P2 : ℂ) ≠ 0 := by exact_mod_cast (hPη_pos P2 hP2).ne'
        have hprod : ((((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt (Pη P2) *
              Real.exp (-(2 * Real.pi ^ 2 * β / Pη P2) * (q : ℝ) ^ 2) : ℝ) : ℂ) *
            Complex.exp (cSqSum c' / (2 * (β : ℂ)) +
              ((2 * Real.pi * η * (q : ℝ) / Pη P2 : ℝ) : ℂ) * cSum c' -
              ((η ^ 2 : ℝ) : ℂ) * (cSum c') ^ 2 / (2 * (β : ℂ) * (Pη P2 : ℂ)))) /
            (((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) / Real.sqrt (Pη P2) : ℝ) : ℂ) =
            Complex.exp (cSqSum c' / (2 * (β : ℂ))) *
              Complex.exp ((-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2) +
                  2 * (Real.pi : ℂ) * (η : ℂ) * (q : ℂ) * cSum c' -
                  (η : ℂ) ^ 2 * (cSum c') ^ 2 / (2 * (β : ℂ))) / (Pη P2 : ℂ)) := by
          rw [Complex.ofReal_mul, mul_assoc, mul_div_cancel_left₀ _ hpre_ne,
            Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
          apply congrArg Complex.exp; push_cast; field_simp [hβC, hPηC]; ring
        rw [mul_div_assoc, hprod]; ring
      rw [tendsto_congr' hrew]
      have hlim_sum : Complex.exp (cSqSum c' / (2 * (β : ℂ))) *
          (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ +
            2 * (Real.pi : ℂ) * (η : ℂ) * cSum c' * dirichletMom1 N γ) =
          Complex.exp (cSqSum c' / (2 * (β : ℂ))) *
            ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2) +
                  2 * (Real.pi : ℂ) * (η : ℂ) * (q : ℂ) * cSum c' -
                  (η : ℂ) ^ 2 * (cSum c') ^ 2 / (2 * (β : ℂ))) := by
        congr 1
        have hsplit : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (q : ℂ) ^ 2) +
                2 * (Real.pi : ℂ) * (η : ℂ) * (q : ℂ) * cSum c' -
                (η : ℂ) ^ 2 * (cSum c') ^ 2 / (2 * (β : ℂ)))) =
            -(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ +
              2 * (Real.pi : ℂ) * (η : ℂ) * cSum c' * dirichletMom1 N γ -
              ((η : ℂ) ^ 2 * (cSum c') ^ 2 / (2 * (β : ℂ))) * dirichletKernel N γ := by
          unfold dirichletMom2 dirichletMom1 dirichletKernel
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ => by ring
        rw [hsplit, hD0, mul_zero, sub_zero]
      rw [hlim_sum]
      exact (tendsto_finset_sum_complex _ fun q _ => (hslope_Pη _).const_mul _).const_mul _
    have hnum := hexp_expand c
    have hden0 := hexp_expand (fun _ => 0)
    have hden : Tendsto (fun P2 : ℕ => (Pη P2 : ℂ) *
        (ZCoupledTrunc P1 P2 N β κ γ (fun _ => 1) / coupledSectorInt P1 P2 β κ 0 (fun _ => 1)))
        atTop (𝓝 (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ)) := by
      have hden_lim : Complex.exp (cSqSum (fun _ : Fin P1 => (0 : ℂ)) / (2 * (β : ℂ))) *
          (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ +
            2 * (Real.pi : ℂ) * (η : ℂ) * cSum (fun _ : Fin P1 => (0 : ℂ)) * dirichletMom1 N γ) =
          -(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ := by rw [hc0, hc0sq]; simp
      rw [hden_lim] at hden0
      exact hden0.congr fun P2 => by rw [← h1_obs]
    have h2piβ : (2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) ≠ 0 := by
      have : (2 * Real.pi ^ 2 * β : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    have hden_ne : -(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr h2piβ) hM2_ne
    have hrew : ∀ᶠ P2 : ℕ in atTop,
        ECoupledTrunc P1 P2 N β κ γ (expObs c) =
          ((Pη P2 : ℂ) * (ZCoupledTrunc P1 P2 N β κ γ (expObs c) / coupledSectorInt P1 P2 β κ 0 (fun _ => 1))) /
          ((Pη P2 : ℂ) * (ZCoupledTrunc P1 P2 N β κ γ (fun _ => 1) / coupledSectorInt P1 P2 β κ 0 (fun _ => 1))) := by
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      have hPηC : (Pη P2 : ℂ) ≠ 0 := by exact_mod_cast (hPη_pos P2 hP2).ne'
      have h0ne : coupledSectorInt P1 P2 β κ 0 (fun _ => 1) ≠ 0 := by
        rw [hcoupled_one P2 hP2 0]; exact_mod_cast (mul_pos (hpre_pos P2 hP2) (Real.exp_pos _)).ne'
      unfold ECoupledTrunc; rw [mul_div_mul_left _ _ hPηC, div_div_div_cancel_right₀ h0ne]
    rw [tendsto_congr' hrew]
    have hdiv := hnum.div hden hden_ne
    have hM1 : dirichletMom1 N γ = -Complex.I * (Real.tan (γ / 2) : ℂ) * dirichletMom2 N γ := by
      have h := (div_eq_iff (neg_ne_zero.mpr hM2_ne)).mp hratio
      linear_combination h
    have hlim : Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ +
          2 * (Real.pi : ℂ) * (η : ℂ) * cSum c * dirichletMom1 N γ) /
        (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ)) * dirichletMom2 N γ) =
        Complex.exp (cSqSum c / (2 * (β : ℂ))) *
          (1 + ((1 + κ : ℝ) : ℂ) * Complex.I * cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (Real.tan (γ / 2) : ℂ)) := by
      rw [hM1]
      set M2 : ℂ := dirichletMom2 N γ
      set T : ℂ := (Real.tan (γ / 2) : ℂ)
      set S : ℂ := cSum c
      set E : ℂ := Complex.exp (cSqSum c / (2 * (β : ℂ)))
      have hM2 : M2 ≠ 0 := hM2_ne
      dsimp only [η]
      field_simp [hβC, hpiC, hM2]; ring
    rwa [hlim] at hdiv

/-! ## Headline Provenance Records -/

/-- Headline provenance record for `Ai:2024cnp#EQ-01` (infinite-volume-first topological sector sum). -/
def windowOrder2_eq01_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_165.window_order_of_limits_noncommute_pi_div_two"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 154
    lineEnd := 160
    latexLabel := some "partition:function:sectors"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

/-- Headline provenance record for `Ai:2024cnp#EQ-02` (conventional finite-volume limit ordering). -/
def windowOrder1_eq02_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_165.tendsto_EWindowFull_atTop_P2_expObs"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 173
    lineEnd := 182
    latexLabel := some "partition:function:wrong:limits"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

/-- Headline provenance record for `Ai:2024cnp#EQ-13` (finite-subvolume expectation with exterior removed). -/
def exteriorRemoval_eq13_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_165.tendsto_EWindowTrunc_at_root_expObs"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 634
    lineEnd := 638
    latexLabel := some "exp:val:local"
  }
  assumptions := [
    "Ai:2024cnp#ASSUMP-02",
    "Ai:2024cnp#ASSUMP-03",
    "Ai:2024cnp#ASSUMP-04",
    "Ai:2024cnp#ASSUMP-05"
  ]
  validityLimits := ["Ai:2024cnp#LIMIT-04", "Ai:2024cnp#LIMIT-05"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

/-- Headline provenance record for `Ai:2020ptm#EQ-14` (local subvolume expectation after exterior removal). -/
def exteriorRemoval_eq14_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-14"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_165.window_outer_limit_oscillates_at_two_pi_div_three"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1944
    lineEnd := 1955
    latexLabel := some "exp:val:local"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-03", "Ai:2020ptm#ASSUMP-05", "Ai:2020ptm#ASSUMP-06"]
  validityLimits := ["Ai:2020ptm#LIMIT-02", "Ai:2020ptm#LIMIT-03"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

/-- Headline provenance record for `Ai:2020ptm#EQ-15` (fixed-sector expectation in finite volume). -/
def fixedSector_eq15_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-15"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_165.E_fixedQ_expObs"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1976
    lineEnd := 1979
    latexLabel := some "eq:clusterfinite"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-05", "Ai:2020ptm#ASSUMP-06"]
  validityLimits := ["Ai:2020ptm#LIMIT-03"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

/-- Headline provenance record for `Ai:2020ptm#EQ-17` (fixed-sector large-exterior limit). -/
def fixedSectorLimit_eq17_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_165.tendsto_E_fixedQ_expObs"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2050
    lineEnd := 2079
    latexLabel := some "eq:Ocluster_fixed_sector"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-05", "Ai:2020ptm#ASSUMP-06"]
  validityLimits := ["Ai:2020ptm#LIMIT-03", "Ai:2020ptm#LIMIT-04"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

end
end LeanHEP.Topics.StrongCP.Extensions.T001_165
