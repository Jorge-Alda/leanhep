/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-dimensional compact U(1) lattice gauge model: sector weights, subvolume convolution, and limit orders

Formalizes the four checks of `T001-164` as a self-contained two-dimensional compact `U(1)`
lattice gauge model statement (with no claim about four-dimensional Yang-Mills), linking to
`Ai:2022htq#EQ-01` (`CP_proceedings_arxiv.tex` L135–137), `Ai:2020ptm#EQ-08`
(`CPlimits.tex` L1763–1769), and `Ai:2024cnp#EQ-14` (`cpconservation.tex` L644–646):

1. **Principal plaquette angles, integer charge conditions, and boundary conditions:**
   - Defines the principal-branch map `wrap : ℝ → ℝ` into `(-π, π]` and the normalized total
     charge `totalCharge φ = (∑ p, φ p) / (2 π)`.
   - Proves that on a periodic `L1 × L2` torus (`L1, L2 ≥ 1`), the oriented sum of link
     plaquette angles vanishes identically (`torus_sum_plaquettes_eq_zero`), so
     `totalCharge` is ALWAYS an integer (`torus_totalCharge_isInt`).
   - Proves discrete Stokes' theorem on an open planar `L1 × L2` grid
     (`open_sum_plaquettes_eq_boundary`): `totalCharge` is an integer iff the boundary loop
     holonomy is an integer multiple of `2 π` (`open_totalCharge_isInt_iff`). Under free
     (open) boundary conditions, for `L1, L2 ≥ 1`, non-integer charges occur (explicit `1/2`
     witness, `open_totalCharge_not_int_witness`), whereas trivial boundary holonomy (including
     Dirichlet boundary links) forces `totalCharge ∈ ℤ`.
   - Proves for `P ≥ 1` and `φ p ∈ (-π, π]` the exact integer-charge bounds
     `-(P : ℝ) / 2 < q ≤ P / 2` (`totalCharge_bounds`), pointwise attainability of every integer
     in that range (`totalCharge_attained`), and that for even `P = 2 m` with `φ p ≤ π` the upper
     endpoint `q = m` forces `φ p = π` for every plaquette (`totalCharge_even_upper_forces_pi`, a
     single point of measure zero for `m ≥ 1`).
   - Instantiates positive even `2π`-periodic continuous plaquette weights (`PlaquetteWeight`)
     for both the **Wilson** weight `exp(β cos φ)` (`wilsonWeight`) and the **Villain**
     heat-kernel weight `∑' k : ℤ, exp(-(β / 2) (φ + 2 π k)²)` (`villainWeight`, `β > 0`).
   - Proves that the open-boundary partition function `ZOpen W P θ = (modeCoeff W (θ / (2 π))) ^ P`
     is strictly smaller at `θ = 2 π` than at `θ = 0` for every `P ≥ 1` and every `PlaquetteWeight W`,
     hence NEVER `2π`-periodic in `θ` (`ZOpen_not_two_pi_periodic`).
   - Proves the exact Gaussian Fourier transform and Poisson-summation duality for the
     **Villain-shifted** heat-kernel model (`ZVillainPer_eq_tsum_gVillainPer`, `P ≥ 1, β > 0`),
     yielding exact pure-Gaussian sector weights `gVillainPer P β q`, and bounds the discrepancy
     between literal principal-angle Villain mode coefficients and the shifted Gaussian mode
     coefficients (`villain_principal_eq_shifted_at_int`, `villain_principal_sub_shifted_bound`).
2. **Subregion convolution law (`g_q(P1 + P2) = ∑_{q1} g_{q1}(P1) g_{q - q1}(P2)`):**
   - For the constrained-plaquette sector integral `sectorIntegral W P q` (representing both
     periodic torus and trivial-boundary-holonomy planar regions), proves that discrete
     convolution **FAILS universally** for EVERY `PlaquetteWeight W` at `P1 = P2 = 2, q = 1`
     (`sectorIntegral_convolution_fails_two_two`: convolution sum `= 0`, `sectorIntegral W 4 1 > 0`),
     and also fails for Wilson (`β > 0`) at `P1 = P2 = 1, q = 0` (`sectorIntegral_convolution_fails_one_one_wilson`).
   - For the Villain-shifted model (`β > 0`), proves `ZVillainPer (P1 + P2) β θ < ZVillainDecoupled P1 P2 β θ`
     (`ZVillainDecoupled P1 P2 β θ = ZVillainPer P1 β θ * ZVillainPer P2 β θ`)
     strictly for all `P1, P2 ≥ 1` and all `θ : ℝ` (`ZVillainPer_lt_decoupled`), showing that
     freezing the interior interface holonomy (`ψ = 0`) decouples the subregions and produces
     discrete convolution (`ZVillainDecoupled_eq_convolution`), whereas integrating over the
     interface holonomy `ψ ∈ (-π, π]` projects onto the diagonal `n = m` and recovers
     `ZVillainPer (P1 + P2) β θ` (`ZVillainPer_interface_projection`). Concludes that
     discrete convolution fails for `gVillainPer` for all `P1, P2 ≥ 1, β > 0`
     (`gVillainPer_convolution_fails`, with explicit `P1 = P2 = 1, q = 0` inequality
     `gVillainPer_convolution_gt_one_one`).
   - Open-boundary partition functions satisfy the multiplicative law
     `ZOpen W (P1 + P2) θ = ZOpen W P1 θ * ZOpen W P2 θ` (`ZOpen_add`).
3. **Phase, parity, and Gaussian vs. Bessel scaling:**
   - Proves exact real non-negativity (`sectorIntegral_nonneg`), vanishing for `P ≤ 2 |q|`
     (`sectorIntegral_eq_zero_of_two_mul_abs_ge`, `P ≥ 1`), strict positivity for `2 |q| < P`
     (`sectorIntegral_pos_of_two_mul_abs_lt`, `P ≥ 1`), and exact parity
     `sectorIntegral W P (-q) = sectorIntegral W P q` (`sectorIntegral_even`) for any
     `PlaquetteWeight W`, and exact positivity for `P ≥ 1, β > 0` (`gVillainPer_pos`), parity
     (`gVillainPer_even`), and phase factorization `ZVillainSector P β θ q = exp(i θ q) * gVillainPer P β q`
     in the Villain-shifted model.
   - Proves that the normalized Villain-shifted sector ratios (`P ≥ 1, β > 0`) depend ONLY on the
     continuum area `A = P / β` as a pure Gaussian `exp(-2 π² q² / A)` (`gVillainPer_ratio_eq_gaussian`),
     obeying `g_2 / g_0 = (g_1 / g_0)^4` (`gVillainPer_ratio_two_eq_pow_four`), whereas the
     modified Bessel power-series ratio `besselINat 2 x / besselINat 0 x` strictly exceeds
     `(besselINat 1 x / besselINat 0 x)^4` for `0 < x ≤ 1` (`besselINat_ratio_gt_pow_four`),
     distinguishing the 2D `U(1)` Gaussian sector ratios from the modified Bessel series ratios.
   - Proves that the thermodynamic free-energy density in the Villain-shifted model converges
     for `β > 0` and `θ ∈ (-π, π)` to the quadratic function `(1/2) log(2 π β) + θ² / (8 π² β)`
     (`tendsto_freeEnergy_order1`), and at `θ = π` to `(1/2) log(2 π β) + 1 / (8 β)`
     (`tendsto_freeEnergy_order1_pi`).
4. **Both orders of the volume (`P → ∞`) and sector-cutoff (`N → ∞`) limits (`θ`-dependence):**
   - **Order 1 (`N → ∞` first at fixed `P ≥ 1`, then `P → ∞`):** proves for `β > 0` that the
     truncated charge density `RTrunc P N β θ` converges as `N → ∞` to `RFull P β θ`
     (`tendsto_RTrunc_atTop_N`), which equals the dual-mode ratio (`RFull_eq_dual`); as
     `P → ∞`, `RFull P β θ → i θ / (4 π² β)` for all `θ ∈ (-π, π)` (`tendsto_RFull_atTop_P`),
     while `RFull P β π = 0` identically for all `P ≥ 1, β > 0` (`RFull_at_pi`; the Lean signature
     omits `P ≥ 1, β > 0` because degenerate `P = 0` or `β ≤ 0` inputs also evaluate to `0` via
     Lean's totalized `tsum`/`Real.sqrt`/division defaults).
   - **Order 2 (`P → ∞` first at fixed `N : ℕ`, then `N → ∞`, for `β > 0`):** proves
     `gVillainPer P β q / gVillainPer P β 0 → 1` (`tendsto_gVillainPer_ratio_one`) and
     `ZTrunc P N β θ / gVillainPer P β 0 → dirichletKernel N θ` (`tendsto_ZTrunc_div_g0`).
     - Away from Dirichlet zeros (`dirichletKernel N θ ≠ 0`): `RTrunc P N β θ → 0`
       (`tendsto_RTrunc_atTop_P_of_dirichlet_ne_zero`) and
       `-(1/P) log ‖ZTrunc P N β θ‖ → (1/2) log(2 π β)` (`tendsto_freeEnergy_abs_order2`),
       wiping out all `θ`-dependence (witnessed by `θ = π / 2`, where `dirichletKernel N (π/2) ≠ 0`
       for every `N : ℕ`, giving `order_of_limits_noncommute_pi_div_two`). Also proves
       `(ZTrunc P 1 β π).re < 0` eventually as `P → ∞` (`ZTrunc_real_neg_at_N1_pi`), showing
       the truncated partition function becomes negative in real part at `N = 1, θ = π`.
     - At every Dirichlet zero `θ_k = 2 π k / (2 N + 1)` (`N ≥ 1, 1 ≤ k ≤ 2 N`): proves
       `dirichletKernel N θ_k = 0`, `dirichletMom2 N θ_k ≠ 0` (`dirichlet_at_root`), and
       `RTrunc P N β θ_k → i tan(θ_k / 2) / (2 π² β)` (`tendsto_RTrunc_at_root`). Consequently,
       at `θ = 2 π / 3`, the inner volume-first limit takes the value `0` along `N = 3 m` and
       `i √3 / (2 π² β) ≠ 0` along `N = 3 m + 1`, so the outer `N → ∞` limit does not converge
       (`outer_limit_oscillates_at_two_pi_div_three`).

Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_164

noncomputable section

open Complex Real MeasureTheory Filter Topology Set Finset

lemma tendsto_finset_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {a : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) +
      (∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ))) := by
  have hf0 : Summable (fun n : ℤ => if n = 0 then f n else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp [Finset.mem_singleton.not.mp hn])
  have hfpos : Summable (fun n : ℤ => if 0 < n then f n else 0) := by
    refine Summable.of_norm_bounded hf.norm fun n => ?_
    split_ifs
    · exact le_rfl
    · simp
  have hfneg : Summable (fun n : ℤ => if n < 0 then f n else 0) := by
    refine Summable.of_norm_bounded hf.norm fun n => ?_
    split_ifs
    · exact le_rfl
    · simp
  have hdecomp : ∀ n : ℤ,
      f n = (if n = 0 then f n else 0) + (if 0 < n then f n else 0) +
        (if n < 0 then f n else 0) := by
    intro n
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · simp [hlt.ne, not_lt.mpr hlt.le, hlt]
    · simp
    · simp [hgt.ne', hgt, not_lt.mpr hgt.le]
  have hsum : (∑' n : ℤ, f n) = (∑' n : ℤ, if n = 0 then f n else 0) +
      (∑' n : ℤ, if 0 < n then f n else 0) + (∑' n : ℤ, if n < 0 then f n else 0) := by
    rw [← hf0.tsum_add hfpos, ← (hf0.add hfpos).tsum_add hfneg]
    congr 1; ext n; exact hdecomp n
  have h0_eq : (∑' n : ℤ, if n = 0 then f n else 0) = f 0 := by
    have : (fun n : ℤ => if n = 0 then f n else 0) = fun n => if n = 0 then f 0 else 0 := by
      ext n; split_ifs with h <;> simp [h]
    rw [this, tsum_ite_eq]
  have hpos_eq : (∑' n : ℤ, if 0 < n then f n else 0) = ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℤ | 0 < n}) (by intro n hn; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn; exact hn.1)]
    let e : ℕ ≃ ({n : ℤ | 0 < n} : Set ℤ) :=
      { toFun := fun k => ⟨((k + 1 : ℕ) : ℤ), by simp only [Set.mem_ofPred_eq]; omega⟩
        invFun := fun n => (n.1 - 1).toNat
        left_inv := fun k => by dsimp only; omega
        right_inv := fun ⟨n, hn⟩ => Subtype.ext (by simp only [Set.mem_ofPred_eq] at hn; dsimp only; omega) }
    rw [← Equiv.tsum_eq e]
    congr 1; ext k
    change (if (0 : ℤ) < ((k + 1 : ℕ) : ℤ) then f ((k + 1 : ℕ) : ℤ) else 0) = f ((k + 1 : ℕ) : ℤ)
    exact ite_eq_left_iff.mpr (fun h => absurd (by omega : (0 : ℤ) < ((k + 1 : ℕ) : ℤ)) h)
  have hneg_eq : (∑' n : ℤ, if n < 0 then f n else 0) = ∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℤ | n < 0}) (by intro n hn; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn; exact hn.1)]
    let e : ℕ ≃ ({n : ℤ | n < 0} : Set ℤ) :=
      { toFun := fun k => ⟨-((k + 1 : ℕ) : ℤ), by simp only [Set.mem_ofPred_eq]; omega⟩
        invFun := fun n => (-n.1 - 1).toNat
        left_inv := fun k => by dsimp only; omega
        right_inv := fun ⟨n, hn⟩ => Subtype.ext (by simp only [Set.mem_ofPred_eq] at hn; dsimp only; omega) }
    rw [← Equiv.tsum_eq e]
    congr 1; ext k
    change (if -((k + 1 : ℕ) : ℤ) < 0 then f (-((k + 1 : ℕ) : ℤ)) else 0) = f (-((k + 1 : ℕ) : ℤ))
    exact ite_eq_left_iff.mpr (fun h => absurd (by omega : -((k + 1 : ℕ) : ℤ) < 0) h)
  rw [hsum, h0_eq, hpos_eq, hneg_eq]

theorem summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  have h0 := summable_geometric_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (by linarith : -c < 0))
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) h0
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => norm_num
      | succ m =>
        have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa using hnat⟩

/-! ## Part 1: Principal Plaquette Angles, Integrality Conditions, and Weights -/

/-- Principal representative of a real angle modulo `2 π`, taking values in `(-π, π]`. -/
def wrap (x : ℝ) : ℝ :=
  x - 2 * Real.pi * (⌈(x - Real.pi) / (2 * Real.pi)⌉ : ℝ)

theorem wrap_gt_neg_pi (x : ℝ) : -Real.pi < wrap x := by
  unfold wrap
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlt : (⌈(x - Real.pi) / (2 * Real.pi)⌉ : ℝ) < (x - Real.pi) / (2 * Real.pi) + 1 :=
    Int.ceil_lt_add_one _
  have hmul := mul_lt_mul_of_pos_left hlt h2pi
  have hsimp : 2 * Real.pi * ((x - Real.pi) / (2 * Real.pi) + 1) = x + Real.pi := by
    field_simp [Real.pi_ne_zero]; ring
  linarith

theorem wrap_le_pi (x : ℝ) : wrap x ≤ Real.pi := by
  unfold wrap
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hle : (x - Real.pi) / (2 * Real.pi) ≤ (⌈(x - Real.pi) / (2 * Real.pi)⌉ : ℝ) :=
    Int.le_ceil _
  have hmul := mul_le_mul_of_nonneg_left hle h2pi.le
  have hsimp : 2 * Real.pi * ((x - Real.pi) / (2 * Real.pi)) = x - Real.pi := by
    field_simp [Real.pi_ne_zero]
  linarith

theorem wrap_sub_eq_int_mul (x : ℝ) : ∃ k : ℤ, x - wrap x = 2 * Real.pi * (k : ℝ) := by
  refine ⟨⌈(x - Real.pi) / (2 * Real.pi)⌉, ?_⟩
  unfold wrap; ring

theorem wrap_of_mem {x : ℝ} (hlo : -Real.pi < x) (hhi : x ≤ Real.pi) : wrap x = x := by
  unfold wrap
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hceil : ⌈(x - Real.pi) / (2 * Real.pi)⌉ = 0 := by
    rw [Int.ceil_eq_iff]
    constructor
    · rw [lt_div_iff₀ h2pi]; norm_num; linarith
    · rw [div_le_iff₀ h2pi]; norm_num; linarith
  simp [hceil]

theorem wrap_zero : wrap 0 = 0 :=
  wrap_of_mem (by linarith [Real.pi_pos]) Real.pi_pos.le

theorem wrap_add_int_mul (x : ℝ) (k : ℤ) : wrap (x + 2 * Real.pi * (k : ℝ)) = wrap x := by
  unfold wrap
  have hdiv : (x + 2 * Real.pi * (k : ℝ) - Real.pi) / (2 * Real.pi) =
      (x - Real.pi) / (2 * Real.pi) + (k : ℝ) := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hdiv, Int.ceil_add_intCast]
  push_cast
  ring

theorem wrap_neg_of_lt_pi {x : ℝ} (hlo : -Real.pi < x) (hhi : x < Real.pi) : wrap (-x) = -x :=
  wrap_of_mem (by linarith) (by linarith)

/-- Normalized total topological charge `Q(φ) = (∑ p, φ p) / (2 π)` for `P` plaquette angles. -/
def totalCharge {P : ℕ} (φ : Fin P → ℝ) : ℝ :=
  (∑ p : Fin P, φ p) / (2 * Real.pi)

/-- `totalCharge φ` is an integer if and only if `∑ p, φ p` is an integer multiple of `2 π`. -/
theorem totalCharge_isInt_iff {P : ℕ} (φ : Fin P → ℝ) :
    (∃ q : ℤ, totalCharge φ = (q : ℝ)) ↔ ∃ k : ℤ, (∑ p : Fin P, φ p) = 2 * Real.pi * (k : ℝ) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    unfold totalCharge at hq
    rwa [div_eq_iff h2pi, mul_comm] at hq
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    unfold totalCharge
    rw [hk]
    field_simp [Real.pi_ne_zero]

/-- For wrapped plaquette angles `φ p = wrap (Φ p)`, `totalCharge φ` is an integer if and only if
the unwrapped sum `∑ p, Φ p` is an integer multiple of `2 π`. -/
theorem totalCharge_wrap_isInt_iff {P : ℕ} (Φ : Fin P → ℝ) :
    (∃ q : ℤ, totalCharge (fun p => wrap (Φ p)) = (q : ℝ)) ↔
      ∃ k : ℤ, (∑ p : Fin P, Φ p) = 2 * Real.pi * (k : ℝ) := by
  rw [totalCharge_isInt_iff]
  have hdiff : ∃ m : ℤ, (∑ p : Fin P, Φ p) - (∑ p : Fin P, wrap (Φ p)) = 2 * Real.pi * (m : ℝ) := by
    choose k hk using fun p => wrap_sub_eq_int_mul (Φ p)
    refine ⟨∑ p : Fin P, k p, ?_⟩
    rw [← Finset.sum_sub_distrib]
    simp_rw [hk, ← Finset.mul_sum]
    push_cast
    rfl
  obtain ⟨m, hm⟩ := hdiff
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + m, ?_⟩
    push_cast; linarith
  · rintro ⟨k, hk⟩
    refine ⟨k - m, ?_⟩
    push_cast; linarith

/-! ### Periodic torus vs. open planar grid integrality -/

/-- Oriented plaquette holonomy on a periodic `L1 × L2` torus (`NeZero L1`, `NeZero L2`). -/
def torusPlaquette {L1 L2 : ℕ} [NeZero L1] [NeZero L2]
    (θH θV : Fin L1 × Fin L2 → ℝ) (p : Fin L1 × Fin L2) : ℝ :=
  θH (p.1, p.2) + θV (p.1 + 1, p.2) - θH (p.1, p.2 + 1) - θV (p.1, p.2)

/-- Every periodic link cancels pairwise across adjacent torus faces, so the total unwrapped
plaquette sum is identically zero. -/
theorem torus_sum_plaquettes_eq_zero {L1 L2 : ℕ} [NeZero L1] [NeZero L2]
    (θH θV : Fin L1 × Fin L2 → ℝ) :
    (∑ p : Fin L1 × Fin L2, torusPlaquette θH θV p) = 0 := by
  unfold torusPlaquette
  have hH : (∑ p : Fin L1 × Fin L2, θH (p.1, p.2 + 1)) = ∑ p : Fin L1 × Fin L2, θH p := by
    let e : Fin L1 × Fin L2 ≃ Fin L1 × Fin L2 := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hV : (∑ p : Fin L1 × Fin L2, θV (p.1 + 1, p.2)) = ∑ p : Fin L1 × Fin L2, θV p := by
    let e : Fin L1 × Fin L2 ≃ Fin L1 × Fin L2 := Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _)
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hH, hV]
  ring

/-- On a periodic `L1 × L2` torus (`NeZero L1`, `NeZero L2`), the sum of principal plaquette angles
is ALWAYS an integer multiple of `2 π` (`totalCharge ∈ ℤ` for all link configurations). -/
theorem torus_totalCharge_isInt {L1 L2 : ℕ} [NeZero L1] [NeZero L2]
    (θH θV : Fin L1 × Fin L2 → ℝ) :
    ∃ q : ℤ, (∑ p : Fin L1 × Fin L2, wrap (torusPlaquette θH θV p)) / (2 * Real.pi) = (q : ℝ) := by
  let e : Fin (L1 * L2) ≃ Fin L1 × Fin L2 := finProdFinEquiv.symm
  have hsum : (∑ k : Fin (L1 * L2), torusPlaquette θH θV (e k)) = 0 := by
    rw [Fintype.sum_equiv e _ (torusPlaquette θH θV) (fun _ => rfl), torus_sum_plaquettes_eq_zero]
  have hiff := (totalCharge_wrap_isInt_iff (fun k : Fin (L1 * L2) => torusPlaquette θH θV (e k))).mpr
    ⟨0, by simpa using hsum⟩
  obtain ⟨q, hq⟩ := hiff
  refine ⟨q, ?_⟩
  unfold totalCharge at hq
  rwa [Fintype.sum_equiv e _ (fun p => wrap (torusPlaquette θH θV p)) (fun _ => rfl)] at hq

/-- Oriented plaquette holonomy on an open planar `L1 × L2` grid with horizontal edges
`θH : Fin L1 → Fin (L2 + 1) → ℝ` and vertical edges `θV : Fin (L1 + 1) → Fin L2 → ℝ`. -/
def openPlaquette {L1 L2 : ℕ}
    (θH : Fin L1 → Fin (L2 + 1) → ℝ) (θV : Fin (L1 + 1) → Fin L2 → ℝ)
    (i : Fin L1) (j : Fin L2) : ℝ :=
  θH i j.castSucc + θV i.succ j - θH i j.succ - θV i.castSucc j

/-- Oriented boundary loop holonomy around the perimeter of the open planar `L1 × L2` grid. -/
def openBoundaryHolonomy {L1 L2 : ℕ}
    (θH : Fin L1 → Fin (L2 + 1) → ℝ) (θV : Fin (L1 + 1) → Fin L2 → ℝ) : ℝ :=
  (∑ i : Fin L1, (θH i 0 - θH i (Fin.last L2))) +
    (∑ j : Fin L2, (θV (Fin.last L1) j - θV 0 j))

lemma sum_fin_succ_sub_castSucc {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [← Fin.castSucc_succ]
    rw [ih (fun k => f k.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- **Discrete Stokes' theorem on an open planar `L1 × L2` grid:** the sum of unwrapped plaquette
angles equals the oriented boundary loop holonomy. -/
theorem open_sum_plaquettes_eq_boundary {L1 L2 : ℕ}
    (θH : Fin L1 → Fin (L2 + 1) → ℝ) (θV : Fin (L1 + 1) → Fin L2 → ℝ) :
    (∑ i : Fin L1, ∑ j : Fin L2, openPlaquette θH θV i j) = openBoundaryHolonomy θH θV := by
  unfold openPlaquette openBoundaryHolonomy
  have hsplit : ∀ i : Fin L1, ∀ j : Fin L2,
      θH i j.castSucc + θV i.succ j - θH i j.succ - θV i.castSucc j =
        -(θH i j.succ - θH i j.castSucc) + (θV i.succ j - θV i.castSucc j) := by
    intro i j; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_fin_succ_sub_castSucc]
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact sum_fin_succ_sub_castSucc (fun i => θV i j)

/-- On an open planar `L1 × L2` grid, the sum of principal plaquette angles is an integer multiple
of `2 π` **if and only if** the boundary loop holonomy is an integer multiple of `2 π`. -/
theorem open_totalCharge_isInt_iff {L1 L2 : ℕ}
    (θH : Fin L1 → Fin (L2 + 1) → ℝ) (θV : Fin (L1 + 1) → Fin L2 → ℝ) :
    (∃ q : ℤ, (∑ p : Fin L1 × Fin L2, wrap (openPlaquette θH θV p.1 p.2)) / (2 * Real.pi) = (q : ℝ)) ↔
      ∃ k : ℤ, openBoundaryHolonomy θH θV = 2 * Real.pi * (k : ℝ) := by
  let e : Fin (L1 * L2) ≃ Fin L1 × Fin L2 := finProdFinEquiv.symm
  have hsum : (∑ k : Fin (L1 * L2), openPlaquette θH θV (e k).1 (e k).2) =
      openBoundaryHolonomy θH θV := by
    rw [Fintype.sum_equiv e _ (fun p => openPlaquette θH θV p.1 p.2) (fun _ => rfl),
      Fintype.sum_prod_type, open_sum_plaquettes_eq_boundary]
  have hwrap : (∑ k : Fin (L1 * L2), wrap (openPlaquette θH θV (e k).1 (e k).2)) =
      ∑ p : Fin L1 × Fin L2, wrap (openPlaquette θH θV p.1 p.2) :=
    Fintype.sum_equiv e _ (fun p => wrap (openPlaquette θH θV p.1 p.2)) (fun _ => rfl)
  have hiff := totalCharge_wrap_isInt_iff (fun k : Fin (L1 * L2) => openPlaquette θH θV (e k).1 (e k).2)
  unfold totalCharge at hiff
  rwa [hwrap, hsum] at hiff

/-- Under free (open) boundary conditions on any `L1 × L2` grid (`L1, L2 ≥ 1`), non-integer
topological charge occurs: explicitly, there is a link configuration with `totalCharge = 1 / 2`. -/
theorem open_totalCharge_not_int_witness {L1 L2 : ℕ} (h1 : 1 ≤ L1) (h2 : 1 ≤ L2) :
    ∃ (θH : Fin L1 → Fin (L2 + 1) → ℝ) (θV : Fin (L1 + 1) → Fin L2 → ℝ),
      (∑ p : Fin L1 × Fin L2, wrap (openPlaquette θH θV p.1 p.2)) / (2 * Real.pi) = 1 / 2 ∧
      ¬ ∃ q : ℤ, (∑ p : Fin L1 × Fin L2, wrap (openPlaquette θH θV p.1 p.2)) / (2 * Real.pi) = (q : ℝ) := by
  let i0 : Fin L1 := ⟨0, by omega⟩
  let j0 : Fin L2 := ⟨0, by omega⟩
  let θH : Fin L1 → Fin (L2 + 1) → ℝ := fun i j => if i = i0 ∧ j = 0 then Real.pi else 0
  let θV : Fin (L1 + 1) → Fin L2 → ℝ := fun _ _ => 0
  have hval : ∀ p : Fin L1 × Fin L2,
      wrap (openPlaquette θH θV p.1 p.2) = if p = (i0, j0) then Real.pi else 0 := by
    intro p
    unfold openPlaquette
    have hsucc : p.2.succ ≠ (0 : Fin (L2 + 1)) := Fin.succ_ne_zero _
    have hcast : p.2.castSucc = (0 : Fin (L2 + 1)) ↔ p.2 = j0 := by
      constructor
      · intro h; ext; simpa [j0] using congrArg Fin.val h
      · intro h; rw [h]; rfl
    by_cases hp : p = (i0, j0)
    · subst hp
      simp [θH, θV, hsucc, hcast, wrap_of_mem (by linarith [Real.pi_pos]) le_rfl]
    · have hnot : ¬ (p.1 = i0 ∧ p.2.castSucc = 0) := by
        rintro ⟨hi, hj⟩
        exact hp (Prod.ext hi (hcast.mp hj))
      simp [θH, θV, hsucc, hnot, hp, wrap_zero]
  refine ⟨θH, θV, ?_, ?_⟩
  · simp_rw [hval, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp [Real.pi_ne_zero]
  · simp_rw [hval, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rintro ⟨q, hq⟩
    have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    rw [hhalf] at hq
    have h2q : (2 : ℝ) * (q : ℝ) = 1 := by linarith
    have h2qZ : (2 * q : ℤ) = 1 := by exact_mod_cast h2q
    omega

/-- Exact pointwise bounds on integer charge `q` for `P ≥ 1` principal angles `φ p ∈ (-π, π]`:
`-P / 2 < q ≤ P / 2`. -/
theorem totalCharge_bounds {P : ℕ} (hP : 1 ≤ P) {φ : Fin P → ℝ}
    (hlo : ∀ p, -Real.pi < φ p) (hhi : ∀ p, φ p ≤ Real.pi)
    {q : ℤ} (hq : totalCharge φ = (q : ℝ)) :
    -(P : ℝ) / 2 < (q : ℝ) ∧ (q : ℝ) ≤ (P : ℝ) / 2 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsum : (∑ p : Fin P, φ p) = 2 * Real.pi * (q : ℝ) := by
    unfold totalCharge at hq
    rwa [div_eq_iff h2pi.ne', mul_comm] at hq
  have hnonempty : (Finset.univ : Finset (Fin P)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlt : -(P : ℝ) * Real.pi < ∑ p : Fin P, φ p := by
    have h1 := Finset.sum_lt_sum_of_nonempty hnonempty (fun p _ => hlo p)
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h1
  have hle : (∑ p : Fin P, φ p) ≤ (P : ℝ) * Real.pi := by
    have h1 := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hhi p)
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h1
  rw [hsum] at hlt hle
  constructor
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- Every integer `q` in `(-P / 2, P / 2]` (`P ≥ 1`) is attained as `totalCharge φ` by constant
principal angles `φ p = 2 π q / P ∈ (-π, π]`. -/
theorem totalCharge_attained {P : ℕ} (hP : 1 ≤ P) {q : ℤ}
    (hlo : -(P : ℝ) / 2 < (q : ℝ)) (hhi : (q : ℝ) ≤ (P : ℝ) / 2) :
    ∃ φ : Fin P → ℝ, (∀ p, -Real.pi < φ p ∧ φ p ≤ Real.pi) ∧ totalCharge φ = (q : ℝ) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  refine ⟨fun _ => 2 * Real.pi * (q : ℝ) / (P : ℝ), fun _ => ⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ hPpos]; nlinarith [Real.pi_pos]
  · rw [div_le_iff₀ hPpos]; nlinarith [Real.pi_pos]
  · unfold totalCharge
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hPpos.ne', Real.pi_ne_zero]

/-- For even `P = 2 m` with `∀ p, φ p ≤ π`, attaining the upper endpoint `totalCharge φ = m`
forces `φ p = π` on EVERY plaquette (hence for `m ≥ 1` a single point of measure zero in the
`(2m - 1)`-dimensional constrained manifold). -/
theorem totalCharge_even_upper_forces_pi {m : ℕ} {φ : Fin (2 * m) → ℝ}
    (hhi : ∀ p, φ p ≤ Real.pi) (hq : totalCharge φ = (m : ℝ)) :
    ∀ p : Fin (2 * m), φ p = Real.pi := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsum : (∑ p : Fin (2 * m), φ p) = ∑ _p : Fin (2 * m), Real.pi := by
    unfold totalCharge at hq
    rw [div_eq_iff h2pi] at hq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    linarith
  have hsub : (∑ p : Fin (2 * m), (Real.pi - φ p)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  intro p
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (hhi k))).mp hsub
    p (Finset.mem_univ p)
  linarith

/-! ### Positive even `2π`-periodic plaquette weights (Wilson and Villain) -/

/-- A strictly positive, even, `2π`-periodic continuous plaquette weight `w : ℝ → (0, ∞)`. -/
structure PlaquetteWeight where
  w : ℝ → ℝ
  pos : ∀ φ, 0 < w φ
  even : ∀ φ, w (-φ) = w φ
  periodic : ∀ φ, w (φ + 2 * Real.pi) = w φ
  cont : Continuous w

/-- Concrete Wilson plaquette weight `w_W(φ; β) = exp(β cos φ)` (valid for any real `β`). -/
def wilsonWeight (β : ℝ) : PlaquetteWeight where
  w := fun φ => Real.exp (β * Real.cos φ)
  pos := fun _ => Real.exp_pos _
  even := fun φ => by simp [Real.cos_neg]
  periodic := fun φ => by simp [Real.cos_add_two_pi]
  cont := by fun_prop

/-- Summability of the Villain heat-kernel series `∑_k exp(-(β / 2) (φ + 2 π k)²)` for `β > 0`. -/
theorem villain_summable (β : ℝ) (hβ : 0 < β) (φ : ℝ) :
    Summable (fun k : ℤ => Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2)) := by
  have hbase : Summable (fun k : ℤ => Real.exp (-(β * Real.pi ^ 2) * (k : ℝ) ^ 2)) :=
    summable_exp_neg_mul_int_sq (by positivity)
  -- Bound `-(β/2) (φ + 2πk)² ≤ β φ² / 2 - β π² k²` since `(φ + 2πk)² ≥ 2 π² k² - φ²`
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    (hbase.mul_left (Real.exp (β / 2 * φ ^ 2)))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (φ + Real.pi * (k : ℝ))]

/-- Concrete Villain (periodized Gaussian / heat-kernel) weight
`w_V(φ; β) = ∑' k : ℤ, exp(-(β / 2) (φ + 2 π k)²)` for `β > 0`. -/
def villainWeight (β : ℝ) (hβ : 0 < β) : PlaquetteWeight where
  w := fun φ => ∑' k : ℤ, Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2)
  pos := fun φ => by
    have h0 : 0 < Real.exp (-(β / 2) * (φ + 2 * Real.pi * ((0 : ℤ) : ℝ)) ^ 2) := Real.exp_pos _
    exact lt_of_lt_of_le h0 ((villain_summable β hβ φ).le_tsum 0 (fun _ _ => (Real.exp_pos _).le))
  even := fun φ => by
    have hrew : ∀ k : ℤ,
        Real.exp (-(β / 2) * (-φ + 2 * Real.pi * (k : ℝ)) ^ 2) =
          Real.exp (-(β / 2) * (φ + 2 * Real.pi * ((-k : ℤ) : ℝ)) ^ 2) := by
      intro k; congr 1; push_cast; ring
    simp_rw [hrew]
    exact Equiv.tsum_eq (Equiv.neg ℤ)
      (fun k : ℤ => Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2))
  periodic := fun φ => by
    have hrew : ∀ k : ℤ,
        Real.exp (-(β / 2) * (φ + 2 * Real.pi + 2 * Real.pi * (k : ℝ)) ^ 2) =
          Real.exp (-(β / 2) * (φ + 2 * Real.pi * ((k + 1 : ℤ) : ℝ)) ^ 2) := by
      intro k; congr 1; push_cast; ring
    simp_rw [hrew]
    exact Equiv.tsum_eq (Equiv.addRight (1 : ℤ))
      (fun k : ℤ => Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2))
  cont := by
    rw [continuous_iff_continuousAt]
    intro φ0
    let R : ℝ := |φ0| + 1
    have hcontOn : ContinuousOn
        (fun φ => ∑' k : ℤ, Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2))
        (Set.Icc (-R) R) := by
      have hbase : Summable (fun k : ℤ => Real.exp (β / 2 * R ^ 2) *
          Real.exp (-(β * Real.pi ^ 2) * (k : ℝ) ^ 2)) :=
        (summable_exp_neg_mul_int_sq (by positivity)).mul_left _
      refine continuousOn_tsum (u := fun k : ℤ =>
          Real.exp (β / 2 * R ^ 2) * Real.exp (-(β * Real.pi ^ 2) * (k : ℝ) ^ 2))
        (fun k => (by fun_prop : Continuous fun φ : ℝ =>
          Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2)).continuousOn)
        hbase (fun k φ hφ => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hφsq : φ ^ 2 ≤ R ^ 2 := by
        have habs : |φ| ≤ R := abs_le.mpr hφ
        nlinarith [sq_abs φ, abs_nonneg φ]
      nlinarith [sq_nonneg (φ + Real.pi * (k : ℝ))]
    refine hcontOn.continuousAt (Icc_mem_nhds ?_ ?_)
    · have := neg_abs_le φ0; dsimp [R]; linarith
    · have := le_abs_self φ0; dsimp [R]; linarith

/-! ### Windowed Fourier coefficients and open-boundary partition function -/

/-- Windowed cosine Fourier coefficient `γ(s) = (1 / (2 π)) ∫_{-π}^{π} w(φ) cos(s φ) dφ`. -/
def modeCoeff (W : PlaquetteWeight) (s : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ φ in (-Real.pi)..Real.pi, W.w φ * Real.cos (s * φ)

theorem modeCoeff_even (W : PlaquetteWeight) (s : ℝ) : modeCoeff W (-s) = modeCoeff W s := by
  unfold modeCoeff
  simp [Real.cos_neg]

theorem complex_modeCoeff_eq (W : PlaquetteWeight) (s : ℝ) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ φ in (-Real.pi)..Real.pi, (W.w φ : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) =
      (modeCoeff W s : ℂ) := by
  have hsplit : ∀ φ : ℝ,
      (W.w φ : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) =
        ((W.w φ * Real.cos (s * φ) : ℝ) : ℂ) +
          Complex.I * ((W.w φ * Real.sin (s * φ) : ℝ) : ℂ) := by
    intro φ
    have hmul : Complex.I * (s : ℂ) * (φ : ℂ) = ((s * φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_mul_I]
    push_cast
    ring
  simp_rw [hsplit]
  have hint1 : IntervalIntegrable (fun φ : ℝ => ((W.w φ * Real.cos (s * φ) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi :=
    (Continuous.comp Complex.continuous_ofReal (W.cont.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun φ : ℝ => Complex.I * ((W.w φ * Real.sin (s * φ) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul (Continuous.comp Complex.continuous_ofReal (W.cont.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
  have hodd : ∫ φ in (-Real.pi)..Real.pi, W.w φ * Real.sin (s * φ) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (f := fun φ => W.w φ * Real.sin (s * φ))
    have hneg : ∀ φ : ℝ, W.w (-φ) * Real.sin (s * -φ) = -(W.w φ * Real.sin (s * φ)) := by
      intro φ; rw [W.even, mul_neg, Real.sin_neg]; ring
    simp_rw [neg_neg, hneg, intervalIntegral.integral_neg] at hcomp
    linarith
  have hre : (∫ φ in (-Real.pi)..Real.pi, ((W.w φ * Real.cos (s * φ) : ℝ) : ℂ)) =
      ((∫ φ in (-Real.pi)..Real.pi, W.w φ * Real.cos (s * φ) : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  have him : (∫ φ in (-Real.pi)..Real.pi, ((W.w φ * Real.sin (s * φ) : ℝ) : ℂ)) =
      ((∫ φ in (-Real.pi)..Real.pi, W.w φ * Real.sin (s * φ) : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hre, him, hodd, Complex.ofReal_zero, mul_zero, add_zero]
  unfold modeCoeff
  push_cast
  ring

theorem modeCoeff_zero_pos (W : PlaquetteWeight) : 0 < modeCoeff W 0 := by
  unfold modeCoeff
  apply mul_pos (by positivity)
  simp only [zero_mul, Real.cos_zero, mul_one]
  exact intervalIntegral.integral_pos (by linarith [Real.pi_pos]) W.cont.continuousOn
    (fun x _ => (W.pos x).le) ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, W.pos 0⟩

theorem modeCoeff_one_lt_zero (W : PlaquetteWeight) : modeCoeff W 1 < modeCoeff W 0 := by
  unfold modeCoeff
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hsub : 0 < ∫ φ in (-Real.pi)..Real.pi, W.w φ * (1 - Real.cos φ) := by
    refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      (W.cont.mul (continuous_const.sub Real.continuous_cos)).continuousOn
      (fun φ _ => mul_nonneg (W.pos φ).le (sub_nonneg.mpr (Real.cos_le_one φ)))
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.cos_pi_div_two, sub_zero, mul_one]
    exact W.pos _
  have h1 : IntervalIntegrable (fun φ => W.w φ) volume (-Real.pi) Real.pi :=
    W.cont.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun φ => W.w φ * Real.cos φ) volume (-Real.pi) Real.pi :=
    (W.cont.mul Real.continuous_cos).intervalIntegrable _ _
  have heq : (∫ φ in (-Real.pi)..Real.pi, W.w φ * (1 - Real.cos φ)) =
      (∫ φ in (-Real.pi)..Real.pi, W.w φ) - (∫ φ in (-Real.pi)..Real.pi, W.w φ * Real.cos φ) := by
    rw [← intervalIntegral.integral_sub h1 h2]
    congr 1; ext φ; ring
  simp only [one_mul, zero_mul, Real.cos_zero, mul_one]
  linarith

/-- Open-boundary partition function for `P` independent plaquettes: `Z_open(P, θ) = γ(θ / (2 π))^P`. -/
def ZOpen (W : PlaquetteWeight) (P : ℕ) (θ : ℝ) : ℝ :=
  (modeCoeff W (θ / (2 * Real.pi))) ^ P

/-- Open-boundary partition functions multiply across disjoint subregions (`ZOpen (P1 + P2) = ZOpen P1 * ZOpen P2`),
reflecting continuous (non-integer) convolution of `Q` on `ℝ`. -/
theorem ZOpen_add (W : PlaquetteWeight) (P1 P2 : ℕ) (θ : ℝ) :
    ZOpen W (P1 + P2) θ = ZOpen W P1 θ * ZOpen W P2 θ := by
  unfold ZOpen
  rw [pow_add]

/-- For every `PlaquetteWeight W` and every `P ≥ 1`, `ZOpen W P` is NOT `2π`-periodic in `θ`:
specifically `ZOpen W P (2 π) < ZOpen W P 0` strictly (in fact `|modeCoeff W 1| < modeCoeff W 0`). -/
theorem ZOpen_not_two_pi_periodic (W : PlaquetteWeight) {P : ℕ} (hP : 1 ≤ P) :
    ZOpen W P (2 * Real.pi) < ZOpen W P 0 := by
  unfold ZOpen
  have h2pi : (2 * Real.pi : ℝ) / (2 * Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
  rw [h2pi, zero_div]
  have hpos0 : 0 < modeCoeff W 0 := modeCoeff_zero_pos W
  have habs : |modeCoeff W 1| < modeCoeff W 0 := by
    rw [abs_lt]
    constructor
    · unfold modeCoeff
      have hadd : 0 < ∫ φ in (-Real.pi)..Real.pi, W.w φ * (1 + Real.cos φ) := by
        refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
          (W.cont.mul (continuous_const.add Real.continuous_cos)).continuousOn
          (fun φ _ => mul_nonneg (W.pos φ).le (by linarith [Real.neg_one_le_cos φ]))
          ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ?_⟩
        rw [Real.cos_zero]
        have := W.pos 0; linarith
      have h1 : IntervalIntegrable (fun φ => W.w φ) volume (-Real.pi) Real.pi :=
        W.cont.intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun φ => W.w φ * Real.cos φ) volume (-Real.pi) Real.pi :=
        (W.cont.mul Real.continuous_cos).intervalIntegrable _ _
      have heq : (∫ φ in (-Real.pi)..Real.pi, W.w φ * (1 + Real.cos φ)) =
          (∫ φ in (-Real.pi)..Real.pi, W.w φ) + (∫ φ in (-Real.pi)..Real.pi, W.w φ * Real.cos φ) := by
        rw [← intervalIntegral.integral_add h1 h2]
        congr 1; ext φ; ring
      have hmul : 0 < (1 / (2 * Real.pi)) * (∫ φ in (-Real.pi)..Real.pi, W.w φ * (1 + Real.cos φ)) :=
        mul_pos (by positivity) hadd
      rw [heq] at hmul
      simp only [one_mul, zero_mul, Real.cos_zero, mul_one]
      linarith
    · exact modeCoeff_one_lt_zero W
  calc (modeCoeff W 1) ^ P ≤ |modeCoeff W 1| ^ P := by
        rcases le_or_gt 0 (modeCoeff W 1) with h | h
        · rw [abs_of_nonneg h]
        · exact le_trans (le_abs_self _) (by rw [abs_pow])
    _ < (modeCoeff W 0) ^ P := pow_lt_pow_left₀ habs (abs_nonneg _) (by omega)

/-! ### Constrained-plaquette sector integral (torus & trivial-boundary-holonomy planar region) -/

/-- Fixed-charge sector weight `g_q(P)` on the constrained manifold `∑_{p=1}^P φ_p = 2 π q`
with `φ_p ∈ (-π, π]` (representing both periodic torus and trivial-boundary-holonomy planar
regions with `P` plaquettes). -/
def sectorIntegral (W : PlaquetteWeight) : ℕ → ℤ → ℝ
  | 0, q => if q = 0 then 1 else 0
  | 1, q => if q = 0 then W.w 0 else 0
  | k + 2, q =>
    (2 * Real.pi) ^ (-(k + 1 : ℤ)) *
      ∫ φ : Fin (k + 1) → ℝ in Set.univ.pi (fun _ => Set.Ioc (-Real.pi) Real.pi),
        if -Real.pi < 2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ∧
            2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ≤ Real.pi then
          (∏ j : Fin (k + 1), W.w (φ j)) * W.w (2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j)
        else 0

theorem sectorIntegral_nonneg (W : PlaquetteWeight) (P : ℕ) (q : ℤ) :
    0 ≤ sectorIntegral W P q := by
  match P with
  | 0 => simp only [sectorIntegral]; split_ifs <;> norm_num
  | 1 =>
    simp only [sectorIntegral]
    split_ifs
    · exact (W.pos 0).le
    · norm_num
  | k + 2 =>
    simp only [sectorIntegral]
    apply mul_nonneg (by positivity)
    refine setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun φ _ => ?_
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun j _ => (W.pos _).le) (W.pos _).le
    · norm_num

/-- Whenever `2 * |q| ≥ P` (`P ≥ 1`), the constrained sector weight `sectorIntegral W P q` vanishes
identically (including the even-`P` upper endpoint `q = P / 2`, which has measure zero!). -/
theorem sectorIntegral_eq_zero_of_two_mul_abs_ge (W : PlaquetteWeight) {P : ℕ} (hP : 1 ≤ P)
    {q : ℤ} (hq : (P : ℤ) ≤ 2 * |q|) :
    sectorIntegral W P q = 0 := by
  match P with
  | 0 => omega
  | 1 =>
    simp only [sectorIntegral]
    have hq0 : q ≠ 0 := by rcases abs_cases q with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    simp [hq0]
  | k + 2 =>
    simp only [sectorIntegral]
    suffices hzero : ∫ φ : Fin (k + 1) → ℝ in Set.univ.pi (fun _ => Set.Ioc (-Real.pi) Real.pi),
        (if -Real.pi < 2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ∧
            2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ≤ Real.pi then
          (∏ j : Fin (k + 1), W.w (φ j)) * W.w (2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j)
        else 0) = 0 by
      rw [hzero, mul_zero]
    -- On `(-π, π)^{k+1}` (which differs from `(-π, π]^{k+1}` by a null set), `-(k+1)π < ∑ φ_j < (k+1)π`,
    -- so for `2|q| ≥ k + 2`, `2πq - ∑ φ_j` can NEVER lie in `(-π, π]`.
    have hae : (fun φ : Fin (k + 1) → ℝ =>
        if -Real.pi < 2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ∧
            2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ≤ Real.pi then
          (∏ j : Fin (k + 1), W.w (φ j)) * W.w (2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j)
        else 0) =ᵐ[volume.restrict (Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi)] 0 := by
      have hnull : (volume : Measure (Fin (k + 1) → ℝ))
          ((Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi) \
            (Set.univ.pi fun _ => Set.Ioo (-Real.pi) Real.pi)) = 0 := by
        have hsub : (Set.univ.pi fun _ : Fin (k + 1) => Set.Ioc (-Real.pi) Real.pi) \
            (Set.univ.pi fun _ : Fin (k + 1) => Set.Ioo (-Real.pi) Real.pi) ⊆
            ⋃ i : Fin (k + 1), {φ : Fin (k + 1) → ℝ | φ i = Real.pi} := by
          intro φ ⟨hIoc, hnotIoo⟩
          simp only [Set.mem_univ_pi, Set.mem_Ioc, Set.mem_Ioo, not_forall] at hIoc hnotIoo
          obtain ⟨i, hi⟩ := hnotIoo
          refine Set.mem_iUnion.mpr ⟨i, ?_⟩
          have ⟨h1, h2⟩ := hIoc i
          have hnotlt : ¬ φ i < Real.pi := fun hlt => hi ⟨h1, hlt⟩
          exact le_antisymm h2 (not_lt.mp hnotlt)
        refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
        have hslice : {φ : Fin (k + 1) → ℝ | φ i = Real.pi} =
            Set.univ.pi (fun j : Fin (k + 1) => if j = i then ({Real.pi} : Set ℝ) else Set.univ) := by
          ext φ; simp
        rw [hslice]
        change Measure.pi (fun _ : Fin (k + 1) => (volume : Measure ℝ)) _ = 0
        rw [Measure.pi_pi]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp
      have hopen : ∀ᵐ φ ∂volume.restrict (Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi),
          φ ∈ Set.univ.pi (fun _ : Fin (k + 1) => Set.Ioo (-Real.pi) Real.pi) := by
        rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
        rw [ae_iff]
        have hset : {φ : Fin (k + 1) → ℝ |
            ¬ (φ ∈ Set.univ.pi (fun _ => Set.Ioc (-Real.pi) Real.pi) →
              φ ∈ Set.univ.pi (fun _ => Set.Ioo (-Real.pi) Real.pi))} =
            (Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi) \
              (Set.univ.pi fun _ => Set.Ioo (-Real.pi) Real.pi) := by
          ext φ; simp
        rw [hset]; exact hnull
      filter_upwards [hopen] with φ hφ
      have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
      have hsum_lo : -((k + 1 : ℕ) : ℝ) * Real.pi < ∑ j : Fin (k + 1), φ j := by
        have h := Finset.sum_lt_sum_of_nonempty hne (fun j _ => (hφ j (Set.mem_univ j)).1)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
        linarith
      have hsum_hi : (∑ j : Fin (k + 1), φ j) < ((k + 1 : ℕ) : ℝ) * Real.pi := by
        have h := Finset.sum_lt_sum_of_nonempty hne (fun j _ => (hφ j (Set.mem_univ j)).2)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
        linarith
      simp only [Pi.zero_apply, ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exfalso
      have hqR : ((k + 2 : ℕ) : ℝ) ≤ 2 * |(q : ℝ)| := by exact_mod_cast hq
      rcases le_or_gt 0 (q : ℝ) with hqpos | hqneg
      · rw [abs_of_nonneg hqpos] at hqR
        push_cast at hsum_lo hsum_hi hqR
        nlinarith [Real.pi_pos]
      · rw [abs_of_neg hqneg] at hqR
        push_cast at hsum_lo hsum_hi hqR
        nlinarith [Real.pi_pos]
    rw [integral_congr_ae hae]; simp

/-- Whenever `2 * |q| < P` (`P ≥ 1`), the constrained sector weight `sectorIntegral W P q` is
STRICTLY POSITIVE (proved by an explicit open box of positive measure around `φ_j* = 2 π q / P`). -/
theorem sectorIntegral_pos_of_two_mul_abs_lt (W : PlaquetteWeight) {P : ℕ} (hP : 1 ≤ P)
    {q : ℤ} (hq : 2 * |q| < (P : ℤ)) :
    0 < sectorIntegral W P q := by
  match P with
  | 0 => omega
  | 1 =>
    simp only [sectorIntegral]
    have hq0 : q = 0 := by rcases abs_cases q with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    simp [hq0, W.pos 0]
  | k + 2 =>
    simp only [sectorIntegral]
    apply mul_pos (by positivity)
    let S : Set (Fin (k + 1) → ℝ) := Set.univ.pi (fun _ => Set.Ioc (-Real.pi) Real.pi)
    let f : (Fin (k + 1) → ℝ) → ℝ := fun φ =>
      if -Real.pi < 2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ∧
          2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ≤ Real.pi then
        (∏ j : Fin (k + 1), W.w (φ j)) * W.w (2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j)
      else 0
    have hPpos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    let c : ℝ := 2 * Real.pi * (q : ℝ) / ((k + 2 : ℕ) : ℝ)
    have hqR : 2 * |(q : ℝ)| < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hq
    have hc_abs : |c| < Real.pi := by
      dsimp only [c]
      rw [abs_div, abs_of_pos hPpos, div_lt_iff₀ hPpos, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    let ε : ℝ := (Real.pi - |c|) / (2 * ((k + 2 : ℕ) : ℝ))
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    let B : Set (Fin (k + 1) → ℝ) := Set.univ.pi (fun _ => Set.Icc (c - ε) (c + ε))
    have hB_sub_S : B ⊆ S := by
      intro φ hφ j _
      have ⟨h1, h2⟩ := hφ j (Set.mem_univ j)
      have hε_le : ε < Real.pi - |c| := by
        dsimp only [ε]
        have hden : (1 : ℝ) < 2 * ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact div_lt_self (by linarith) hden
      have hc1 : -Real.pi < c - ε := by linarith [(abs_lt.mp hc_abs).1, neg_abs_le c]
      have hc2 : c + ε ≤ Real.pi := by linarith [(abs_lt.mp hc_abs).2, le_abs_self c]
      exact ⟨by linarith, by linarith⟩
    have hB_in_good : ∀ φ ∈ B,
        -Real.pi < 2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ∧
          2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ≤ Real.pi := by
      intro φ hφ
      have hsum_lo : ((k + 1 : ℕ) : ℝ) * (c - ε) ≤ ∑ j : Fin (k + 1), φ j := by
        have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hφ j (Set.mem_univ j)).1)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
        linarith
      have hsum_hi : (∑ j : Fin (k + 1), φ j) ≤ ((k + 1 : ℕ) : ℝ) * (c + ε) := by
        have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hφ j (Set.mem_univ j)).2)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
        linarith
      have hrem : 2 * Real.pi * (q : ℝ) - ((k + 1 : ℕ) : ℝ) * c = c := by
        dsimp only [c]; push_cast; field_simp [hPpos.ne']; ring
      have hε_mul : ((k + 1 : ℕ) : ℝ) * ε < Real.pi - |c| := by
        dsimp only [ε]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * ((k + 2 : ℕ) : ℝ))]
        have : ((k + 1 : ℕ) : ℝ) < 2 * ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith [sub_pos.mpr hc_abs]
      constructor
      · linarith [neg_abs_le c]
      · linarith [le_abs_self c]
    -- Continuous positive lower bound `δ > 0` on compact box `B`
    have hW_cont : ContinuousOn (fun φ : Fin (k + 1) → ℝ =>
        (∏ j : Fin (k + 1), W.w (φ j)) * W.w (2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j)) B := by
      have hw := W.cont
      refine Continuous.continuousOn (by fun_prop)
    have hB_compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
    have hB_nonempty : B.Nonempty := ⟨fun _ => c, fun _ _ => ⟨by linarith, by linarith⟩⟩
    obtain ⟨φmin, hφminB, hmin⟩ := hB_compact.exists_isMinOn hB_nonempty hW_cont
    let δ : ℝ := (∏ j : Fin (k + 1), W.w (φmin j)) *
      W.w (2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φmin j)
    have hδ : 0 < δ := mul_pos (Finset.prod_pos fun j _ => W.pos _) (W.pos _)
    -- Upper bound `M` on `f` over `S` to prove `IntegrableOn f S`
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (W.cont.continuousOn (s := Set.Icc (-Real.pi) Real.pi))
    have hW_le : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, W.w t ≤ max M 1 := fun t ht => by
      have := hM t ht; rw [Real.norm_of_nonneg (W.pos t).le] at this
      exact le_trans this (le_max_left _ _)
    let C : ℝ := (max M 1) ^ (k + 2)
    have hC : 0 ≤ C := by positivity
    have hf_meas : AEStronglyMeasurable f (volume.restrict S) := by
      have hw := W.cont
      have hcond : MeasurableSet {φ : Fin (k + 1) → ℝ |
          -Real.pi < 2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ∧
            2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ≤ Real.pi} := by
        have hsum_c : Continuous (fun φ : Fin (k + 1) → ℝ =>
            2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j) := by fun_prop
        exact hsum_c.measurable measurableSet_Ioc
      have hprod_c : Continuous (fun φ : Fin (k + 1) → ℝ =>
          (∏ j : Fin (k + 1), W.w (φ j)) * W.w (2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j)) := by
        fun_prop
      exact (Measurable.ite hcond hprod_c.measurable measurable_const).aestronglyMeasurable
    have hS_fin : volume S < ⊤ := by
      dsimp only [S]
      change Measure.pi (fun _ : Fin (k + 1) => (volume : Measure ℝ)) _ < ⊤
      rw [Measure.pi_pi]
      refine ENNReal.prod_lt_top fun _ _ => ?_
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hf_int : IntegrableOn f S volume := by
      refine (integrableOn_const (C := C) (hs := hS_fin.ne)).mono' hf_meas ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with φ hφ
      dsimp only [f]
      split_ifs with hgood
      · rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ => (W.pos _).le) (W.pos _).le)]
        have h1 : (∏ j : Fin (k + 1), W.w (φ j)) ≤ (max M 1) ^ (k + 1) := by
          calc (∏ j : Fin (k + 1), W.w (φ j))
              ≤ ∏ _j : Fin (k + 1), max M 1 := by
                refine Finset.prod_le_prod₀ (fun j _ => (W.pos _).le) (fun j _ =>
                  hW_le (φ j) ⟨(hφ j (Set.mem_univ j)).1.le, (hφ j (Set.mem_univ j)).2⟩)
            _ = (max M 1) ^ (k + 1) := by simp
        have h2 : W.w (2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j) ≤ max M 1 :=
          hW_le _ ⟨hgood.1.le, hgood.2⟩
        calc (∏ j : Fin (k + 1), W.w (φ j)) * W.w (2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j)
            ≤ (max M 1) ^ (k + 1) * max M 1 :=
              mul_le_mul h1 h2 (W.pos _).le (by positivity)
          _ = C := by dsimp [C]; ring
      · simp [hC]
    have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hB_vol : 0 < (volume B).toReal := by
      dsimp only [B]
      change 0 < (Measure.pi (fun _ : Fin (k + 1) => (volume : Measure ℝ)) _).toReal
      rw [Measure.pi_pi]
      simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hlen : 0 < c + ε - (c - ε) := by linarith [hε]
      rw [← ENNReal.ofReal_pow hlen.le, ENNReal.toReal_ofReal (pow_nonneg hlen.le _)]
      exact pow_pos hlen _
    have hB_fin : volume B < ⊤ := lt_of_le_of_lt (measure_mono hB_sub_S) hS_fin
    have hstep1 : ∫ φ in B, δ ≤ ∫ φ in B, f φ := by
      refine setIntegral_mono_on (integrableOn_const (hs := hB_fin.ne))
        (hf_int.mono_set hB_sub_S) hB_meas fun φ hφ => ?_
      dsimp only [f]
      rw [ite_eq_left_iff.mpr (fun hnot => absurd (hB_in_good φ hφ) hnot)]
      exact hmin hφ
    have hstep2 : ∫ φ in B, f φ ≤ ∫ φ in S, f φ :=
      setIntegral_mono_set hf_int (Filter.Eventually.of_forall fun φ => by
        dsimp only [f]; split_ifs
        · exact mul_nonneg (Finset.prod_nonneg fun j _ => (W.pos _).le) (W.pos _).le
        · exact le_rfl) (Filter.Eventually.of_forall hB_sub_S)
    have hconst : ∫ φ in B, δ = (volume B).toReal * δ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    linarith [mul_pos hB_vol hδ]

/-- Exact parity `sectorIntegral W P (-q) = sectorIntegral W P q` for all `P ≥ 1, q : ℤ`
and any positive even `2π`-periodic continuous weight `W`. -/
theorem sectorIntegral_even (W : PlaquetteWeight) (P : ℕ) (q : ℤ) :
    sectorIntegral W P (-q) = sectorIntegral W P q := by
  match P with
  | 0 => simp only [sectorIntegral]; simp
  | 1 => simp only [sectorIntegral]; simp
  | k + 2 =>
    simp only [sectorIntegral]
    congr 1
    let S : Set (Fin (k + 1) → ℝ) := Set.univ.pi (fun _ => Set.Ioc (-Real.pi) Real.pi)
    let O : Set (Fin (k + 1) → ℝ) := Set.univ.pi (fun _ => Set.Ioo (-Real.pi) Real.pi)
    have hnull_S : (volume : Measure (Fin (k + 1) → ℝ)) (S \ O) = 0 := by
      have hsub : S \ O ⊆ ⋃ i : Fin (k + 1), {φ : Fin (k + 1) → ℝ | φ i = Real.pi} := by
        intro φ ⟨hIoc, hnotIoo⟩
        simp only [S, O, Set.mem_univ_pi, Set.mem_Ioc, Set.mem_Ioo, not_forall] at hIoc hnotIoo
        obtain ⟨i, hi⟩ := hnotIoo
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        have ⟨h1, h2⟩ := hIoc i
        have hnotlt : ¬ φ i < Real.pi := fun hlt => hi ⟨h1, hlt⟩
        exact le_antisymm h2 (not_lt.mp hnotlt)
      refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
      have hslice : {φ : Fin (k + 1) → ℝ | φ i = Real.pi} =
          Set.univ.pi (fun j : Fin (k + 1) => if j = i then ({Real.pi} : Set ℝ) else Set.univ) := by
        ext φ; simp
      rw [hslice]
      change Measure.pi (fun _ : Fin (k + 1) => (volume : Measure ℝ)) _ = 0
      rw [Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp
    have hO_sub_S : O ⊆ S := fun φ hφ j _ => ⟨(hφ j (Set.mem_univ j)).1, (hφ j (Set.mem_univ j)).2.le⟩
    have hS_ae_O : S =ᵐ[volume] O :=
      MeasureTheory.ae_eq_set.mpr ⟨hnull_S, by rw [Set.sdiff_eq_empty.mpr hO_sub_S, measure_empty]⟩
    change ∫ φ in S, _ = ∫ φ in S, _
    rw [setIntegral_congr_set hS_ae_O, setIntegral_congr_set hS_ae_O]
    -- Change of variables `φ ↦ -φ` preserves `volume` and maps `O` onto `O`
    have hO_neg : Neg.neg ⁻¹' O = O := by
      ext φ
      simp only [Set.mem_preimage, O, Set.mem_univ_pi, Pi.neg_apply, Set.mem_Ioo]
      constructor <;> intro h j <;> have := h j <;> constructor <;> linarith
    have hchange : ∀ (g : (Fin (k + 1) → ℝ) → ℝ),
        ∫ φ in O, g (-φ) = ∫ φ in O, g φ := by
      intro g
      have h := MeasureTheory.integral_neg_eq_self (f := O.indicator g) (μ := volume)
      have hind : ∀ φ, (O.indicator g) (-φ) = O.indicator (fun ψ => g (-ψ)) φ := by
        intro φ
        by_cases hφ : φ ∈ O
        · have hneg : -φ ∈ O := by rwa [← hO_neg] at hφ
          simp [Set.indicator_of_mem hφ, Set.indicator_of_mem hneg]
        · have hneg : -φ ∉ O := by rwa [← hO_neg] at hφ
          simp [Set.indicator_of_notMem hφ, Set.indicator_of_notMem hneg]
      simp_rw [hind] at h
      have hOm : MeasurableSet O := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
      rwa [MeasureTheory.integral_indicator hOm, MeasureTheory.integral_indicator hOm] at h
    rw [← hchange]
    -- Now the two integrands agree everywhere except on the null hyperplane `∑ φ_j = 2πq ± π`
    have hhyp_null : ∀ c : ℝ,
        (volume : Measure (Fin (k + 1) → ℝ)) {φ : Fin (k + 1) → ℝ | ∑ j : Fin (k + 1), φ j = c} = 0 := by
      intro c
      have hlin : LinearMap.ker (LinearMap.proj (0 : Fin (k + 1)) : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ) ≠ ⊤ := by
        intro htop
        have h1 : (1 : Fin (k + 1) → ℝ) ∈ (⊤ : Submodule ℝ (Fin (k + 1) → ℝ)) := trivial
        rw [← htop] at h1
        simp at h1
      let L : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun φ => ∑ j : Fin (k + 1), φ j
          map_add' := fun x y => by simp [Finset.sum_add_distrib]
          map_smul' := fun r x => by simp [Finset.mul_sum] }
      have hker : LinearMap.ker L ≠ ⊤ := by
        intro htop
        have hmem : (Pi.single (0 : Fin (k + 1)) (1 : ℝ)) ∈ LinearMap.ker L := by
          rw [htop]; trivial
        have h0 : L (Pi.single 0 1) = 0 := hmem
        simp [L] at h0
      have htrans : {φ : Fin (k + 1) → ℝ | ∑ j : Fin (k + 1), φ j = c} =
          (fun φ => φ + Pi.single 0 c) '' (LinearMap.ker L : Set (Fin (k + 1) → ℝ)) := by
        ext φ
        simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, L,
          LinearMap.coe_mk, AddHom.coe_mk]
        constructor
        · intro h
          refine ⟨φ - Pi.single 0 c, ?_, by simp⟩
          simp [Finset.sum_sub_distrib, h]
        · rintro ⟨ψ, hψ, rfl⟩
          simp [Finset.sum_add_distrib, hψ]
      rw [htrans]
      have himg : volume ((fun φ : Fin (k + 1) → ℝ => φ + Pi.single 0 c) '' (LinearMap.ker L : Set _)) =
          volume (LinearMap.ker L : Set (Fin (k + 1) → ℝ)) := by
        rw [Set.image_add_right, measure_preimage_add_right]
      rw [himg]
      exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker L) hker
    refine setIntegral_congr_ae (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) ?_
    have hbad : volume ({φ : Fin (k + 1) → ℝ | ∑ j : Fin (k + 1), φ j = 2 * Real.pi * (q : ℝ) - Real.pi} ∪
        {φ : Fin (k + 1) → ℝ | ∑ j : Fin (k + 1), φ j = 2 * Real.pi * (q : ℝ) + Real.pi}) = 0 :=
      measure_union_null (hhyp_null _) (hhyp_null _)
    have hgood : ∀ᵐ (φ : Fin (k + 1) → ℝ) ∂volume,
        ∑ j : Fin (k + 1), φ j ≠ 2 * Real.pi * (q : ℝ) - Real.pi ∧
          ∑ j : Fin (k + 1), φ j ≠ 2 * Real.pi * (q : ℝ) + Real.pi := by
      rw [ae_iff]
      have hset : {φ : Fin (k + 1) → ℝ |
          ¬ (∑ j : Fin (k + 1), φ j ≠ 2 * Real.pi * (q : ℝ) - Real.pi ∧
              ∑ j : Fin (k + 1), φ j ≠ 2 * Real.pi * (q : ℝ) + Real.pi)} =
          {φ : Fin (k + 1) → ℝ | ∑ j : Fin (k + 1), φ j = 2 * Real.pi * (q : ℝ) - Real.pi} ∪
          {φ : Fin (k + 1) → ℝ | ∑ j : Fin (k + 1), φ j = 2 * Real.pi * (q : ℝ) + Real.pi} := by
        ext φ; simp only [Set.mem_ofPred_eq, Set.mem_union, not_and_or, not_ne_iff]
      rw [hset]; exact hbad
    filter_upwards [hgood] with φ ⟨hne1, hne2⟩ _
    have hsum_neg : (∑ j : Fin (k + 1), (-φ) j) = -∑ j : Fin (k + 1), φ j := by
      simp [Finset.sum_neg_distrib]
    have harg : 2 * Real.pi * ((-q : ℤ) : ℝ) - ∑ j : Fin (k + 1), (-φ) j =
        -(2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j) := by
      rw [hsum_neg]; push_cast; ring
    rw [harg]
    have hiff : (-Real.pi < -(2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j) ∧
          -(2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j) ≤ Real.pi) ↔
        (-Real.pi < 2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ∧
          2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ≤ Real.pi) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · by_contra hle; push Not at hle
          have heq : ∑ j : Fin (k + 1), φ j = 2 * Real.pi * (q : ℝ) + Real.pi := by linarith
          exact hne2 heq
        · linarith
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · by_contra hle; push Not at hle
          have heq : ∑ j : Fin (k + 1), φ j = 2 * Real.pi * (q : ℝ) - Real.pi := by linarith
          exact hne1 heq
        · linarith
    by_cases ha : -Real.pi < -(2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j) ∧
        -(2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j) ≤ Real.pi
    · have hb := hiff.mp ha
      rw [ite_eq_left_iff.mpr (fun h => absurd ha h), ite_eq_left_iff.mpr (fun h => absurd hb h), W.even]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      exact W.even (φ j)
    · have hb : ¬ (-Real.pi < 2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ∧
          2 * Real.pi * (q : ℝ) - ∑ j : Fin (k + 1), φ j ≤ Real.pi) := mt hiff.mpr ha
      rw [ite_eq_right_iff.mpr (fun h => absurd h ha), ite_eq_right_iff.mpr (fun h => absurd h hb)]

/-! ## Part 2: Failure of Discrete Subregion Convolution vs. Interface Decoupling -/

/-- **Universal failure of discrete subregion convolution for `sectorIntegral` (`P1 = P2 = 2, q = 1`)**:
for EVERY positive even `2π`-periodic continuous plaquette weight `W` (including Wilson and
literal Villain), `∑' q1, g_{q1}(2) g_{1 - q1}(2) = 0`, whereas `g_1(4) > 0` strictly! -/
theorem sectorIntegral_convolution_fails_two_two (W : PlaquetteWeight) :
    (∑' q1 : ℤ, sectorIntegral W 2 q1 * sectorIntegral W 2 (1 - q1)) = 0 ∧
      0 < sectorIntegral W 4 1 ∧
      (∑' q1 : ℤ, sectorIntegral W 2 q1 * sectorIntegral W 2 (1 - q1)) ≠ sectorIntegral W 4 1 := by
  have hterm : ∀ q1 : ℤ, sectorIntegral W 2 q1 * sectorIntegral W 2 (1 - q1) = 0 := by
    intro q1
    by_cases h0 : q1 = 0
    · subst h0
      rw [sub_zero, sectorIntegral_eq_zero_of_two_mul_abs_ge W (P := 2) (q := 1) (by norm_num) (by norm_num), mul_zero]
    · have hge : ((2 : ℕ) : ℤ) ≤ 2 * |q1| := by rcases abs_cases q1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      rw [sectorIntegral_eq_zero_of_two_mul_abs_ge W (P := 2) (q := q1) (by norm_num) hge, zero_mul]
  have hlhs : (∑' q1 : ℤ, sectorIntegral W 2 q1 * sectorIntegral W 2 (1 - q1)) = 0 := by
    simp [hterm]
  have hrhs : 0 < sectorIntegral W 4 1 :=
    sectorIntegral_pos_of_two_mul_abs_lt W (P := 4) (q := 1) (by norm_num) (by norm_num)
  exact ⟨hlhs, hrhs, by linarith⟩

/-- Explicit Wilson failure of discrete convolution at `P1 = P2 = 1, q = 0` for any `β > 0`:
`g_0(2) < ∑' q1, g_{q1}(1) g_{-q1}(1)` (where the convolution sum evaluates internally to `exp(2 β)`). -/
theorem sectorIntegral_convolution_fails_one_one_wilson (β : ℝ) (hβ : 0 < β) :
    sectorIntegral (wilsonWeight β) 2 0 <
      ∑' q1 : ℤ, sectorIntegral (wilsonWeight β) 1 q1 * sectorIntegral (wilsonWeight β) 1 (0 - q1) := by
  have hlhs_eq : (∑' q1 : ℤ, sectorIntegral (wilsonWeight β) 1 q1 *
      sectorIntegral (wilsonWeight β) 1 (0 - q1)) = Real.exp (2 * β) := by
    have hterm : ∀ q1 : ℤ,
        sectorIntegral (wilsonWeight β) 1 q1 * sectorIntegral (wilsonWeight β) 1 (0 - q1) =
          if q1 = 0 then Real.exp (2 * β) else 0 := by
      intro q1
      by_cases h1 : q1 = 0
      · subst h1
        simp only [sectorIntegral, wilsonWeight, sub_zero, ite_true, Real.cos_zero, mul_one, ← Real.exp_add]
        congr 1; ring
      · simp only [sectorIntegral, h1, ite_false, zero_mul]
    simp_rw [hterm]
    rw [tsum_ite_eq]
  rw [hlhs_eq]
  simp only [sectorIntegral]
  have h2pi_inv : (2 * Real.pi : ℝ) ^ (-((0 : ℕ) + 1 : ℤ)) = (2 * Real.pi)⁻¹ := by norm_num
  rw [h2pi_inv]
  -- Reduce the 1D `Fin 1 → ℝ` integral to an interval integral over `(-π, π]`
  have hlt : ∫ φ : Fin 1 → ℝ in Set.univ.pi (fun _ => Set.Ioc (-Real.pi) Real.pi),
      (if -Real.pi < 2 * Real.pi * ((0 : ℤ) : ℝ) - ∑ j : Fin 1, φ j ∧
          2 * Real.pi * ((0 : ℤ) : ℝ) - ∑ j : Fin 1, φ j ≤ Real.pi then
        (∏ j : Fin 1, (wilsonWeight β).w (φ j)) *
          (wilsonWeight β).w (2 * Real.pi * ((0 : ℤ) : ℝ) - ∑ j : Fin 1, φ j)
      else 0) < (2 * Real.pi) * Real.exp (2 * β) := by
    let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hpre : e ⁻¹' Set.Ioc (-Real.pi) Real.pi =
        Set.univ.pi (fun _ : Fin 1 => Set.Ioc (-Real.pi) Real.pi) := by
      ext φ; simp [e, MeasurableEquiv.funUnique]
    let g : ℝ → ℝ := fun t =>
      if -Real.pi < -t ∧ -t ≤ Real.pi then Real.exp (2 * β * Real.cos t) else 0
    have hcomp : ∀ φ : Fin 1 → ℝ,
        (if -Real.pi < 2 * Real.pi * ((0 : ℤ) : ℝ) - ∑ j : Fin 1, φ j ∧
            2 * Real.pi * ((0 : ℤ) : ℝ) - ∑ j : Fin 1, φ j ≤ Real.pi then
          (∏ j : Fin 1, (wilsonWeight β).w (φ j)) *
            (wilsonWeight β).w (2 * Real.pi * ((0 : ℤ) : ℝ) - ∑ j : Fin 1, φ j)
        else 0) = g (e φ) := by
      intro φ
      dsimp only [g, e, MeasurableEquiv.funUnique, wilsonWeight]
      simp only [Int.cast_zero, mul_zero, zero_sub, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Finset.prod_singleton, Real.cos_neg, ← Real.exp_add,
        MeasurableEquiv.piUnique_apply]
      congr 1; ring_nf
    simp_rw [hcomp, ← hpre]
    rw [hmp.setIntegral_preimage_emb e.measurableEmbedding g (Set.Ioc (-Real.pi) Real.pi)]
    -- Now `∫ t in Ioc (-π) π, g t = ∫ t in (-π)..π, exp(2 β cos t) < 2 π exp(2 β)`
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        g t = Real.exp (2 * β * Real.cos t) := by
      have hne : ∀ᵐ t ∂volume, t ≠ Real.pi := by
        rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ⟨ht1, ht2⟩ htne
      dsimp only [g]
      have hlt : t < Real.pi := lt_of_le_of_ne ht2 htne
      rw [ite_eq_left_iff.mpr (fun hnot => absurd ⟨by linarith, by linarith⟩ hnot)]
    rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hsub : 0 < ∫ t in (-Real.pi)..Real.pi, (Real.exp (2 * β) - Real.exp (2 * β * Real.cos t)) := by
      refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
        (by fun_prop : Continuous fun t => Real.exp (2 * β) - Real.exp (2 * β * Real.cos t)).continuousOn
        (fun t _ => sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one t])))
        ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      rw [Real.cos_pi_div_two, mul_zero, Real.exp_zero]
      linarith [Real.one_lt_exp_iff.mpr (by linarith : (0 : ℝ) < 2 * β)]
    have h1 : IntervalIntegrable (fun _ : ℝ => Real.exp (2 * β)) volume (-Real.pi) Real.pi :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun t : ℝ => Real.exp (2 * β * Real.cos t)) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun t => Real.exp (2 * β * Real.cos t)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul] at hsub
    linarith
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * _ < (2 * Real.pi)⁻¹ * ((2 * Real.pi) * Real.exp (2 * β)) :=
        mul_lt_mul_of_pos_left hlt (inv_pos.mpr h2pi_pos)
    _ = Real.exp (2 * β) := by field_simp [Real.pi_ne_zero]

/-! ## Part 3: Villain-Shifted Heat-Kernel Model, Poisson Duality, Parity, and Gaussian vs. Bessel -/

/-- Exact Fourier mode of the Villain-shifted heat-kernel model (`β > 0`):
`c̃_n(θ) = (1 / √(2 π β)) exp(-(1 / (2 β)) (n - θ / (2 π))²)`. -/
def villainMode (β : ℝ) (n : ℤ) (θ : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * β)) *
    Real.exp (-(1 / (2 * β)) * ((n : ℝ) - θ / (2 * Real.pi)) ^ 2)

theorem villainMode_pos {β : ℝ} (hβ : 0 < β) (n : ℤ) (θ : ℝ) : 0 < villainMode β n θ :=
  mul_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

/-- Exact Gaussian Fourier-transform derivation of `villainMode β n θ` from the unwrapped
heat kernel `exp(-(β / 2) u²)` on `ℝ` (`β > 0`). -/
theorem villainMode_eq_integral {β : ℝ} (hβ : 0 < β) (n : ℤ) (θ : ℝ) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ u : ℝ, (Real.exp (-(β / 2) * u ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((θ / (2 * Real.pi) - (n : ℝ)) : ℂ) * (u : ℂ)) =
      (villainMode β n θ : ℂ) := by
  let s : ℝ := θ / (2 * Real.pi) - (n : ℝ)
  have hb : 0 < ((β / 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hrew_int :
      ∫ u : ℝ, (Real.exp (-(β / 2) * u ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((θ / (2 * Real.pi) - (n : ℝ)) : ℂ) * (u : ℂ)) =
      ∫ u : ℝ, Complex.exp (Complex.I * (s : ℂ) * (u : ℂ)) *
        Complex.exp (-((β / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [mul_comm, Complex.ofReal_exp]
    have h1 : ((θ / (2 * Real.pi) - (n : ℝ)) : ℂ) = (s : ℂ) := by dsimp only [s]; push_cast; rfl
    have h2 : ((-(β / 2) * u ^ 2 : ℝ) : ℂ) = -((β / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2 := by push_cast; ring
    rw [h1, h2]
  rw [hrew_int, fourierIntegral_gaussian hb (s : ℂ)]
  have hpow : ((Real.pi : ℂ) / ((β / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi / β) : ℝ) : ℂ) := by
    have hpos : 0 ≤ 2 * Real.pi / β := by positivity
    rw [show ((Real.pi : ℂ) / ((β / 2 : ℝ) : ℂ)) = ((2 * Real.pi / β : ℝ) : ℂ) by
          push_cast; field_simp [hβ.ne'],
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hpos, ← Real.sqrt_eq_rpow]
  have hexp_s : Complex.exp (-(s : ℂ) ^ 2 / (4 * ((β / 2 : ℝ) : ℂ))) =
      ((Real.exp (-(s ^ 2 / (2 * β))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have hβne : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    field_simp [hβne]
    ring
  rw [hpow, hexp_s]
  unfold villainMode
  have hreal : (1 / (2 * Real.pi)) * (Real.sqrt (2 * Real.pi / β) * Real.exp (-(s ^ 2 / (2 * β)))) =
      (1 / Real.sqrt (2 * Real.pi * β)) *
        Real.exp (-(1 / (2 * β)) * ((n : ℝ) - θ / (2 * Real.pi)) ^ 2) := by
    have hs2 : -(s ^ 2 / (2 * β)) = -(1 / (2 * β)) * ((n : ℝ) - θ / (2 * Real.pi)) ^ 2 := by
      dsimp only [s]; ring
    rw [hs2]
    have hsqrt : (1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / β) =
        1 / Real.sqrt (2 * Real.pi * β) := by
      have h1 : 0 < Real.sqrt (2 * Real.pi * β) := Real.sqrt_pos.mpr (by positivity)
      rw [eq_div_iff h1.ne', mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi / β)]
      have hprod : 2 * Real.pi / β * (2 * Real.pi * β) = (2 * Real.pi) ^ 2 := by
        field_simp [hβ.ne']
      rw [hprod, Real.sqrt_sq (by positivity)]
      field_simp [Real.pi_ne_zero]
    rw [← mul_assoc, hsqrt]
  have hcast : (1 / (2 * Real.pi : ℂ)) *
      ((Real.sqrt (2 * Real.pi / β) : ℝ) * (Real.exp (-(s ^ 2 / (2 * β))) : ℝ)) =
      (((1 / (2 * Real.pi)) * (Real.sqrt (2 * Real.pi / β) * Real.exp (-(s ^ 2 / (2 * β)))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, hreal]

/-- Shifted fundamental interval `((2k - 1)π, (2k + 1)π]` for periodized Villain integrals. -/
def villainShiftInterval (k : ℤ) : Set ℝ :=
  Set.Ioc ((2 * (k : ℝ) - 1) * Real.pi) ((2 * (k : ℝ) + 1) * Real.pi)

lemma villainShiftInterval_measurable (k : ℤ) : MeasurableSet (villainShiftInterval k) :=
  measurableSet_Ioc

lemma villainShiftInterval_disjoint : Pairwise (Function.onFun Disjoint villainShiftInterval) := by
  intro k1 k2 hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk : (k1 : ℝ) + 1 ≤ (k2 : ℝ) := by exact_mod_cast hlt
    nlinarith [hx1.2, hx2.1, Real.pi_pos]
  · have hk : (k2 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast hgt
    nlinarith [hx1.1, hx2.2, Real.pi_pos]

lemma villainShiftInterval_iUnion : (⋃ k : ℤ, villainShiftInterval k) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, villainShiftInterval, Set.mem_Ioc]
  refine ⟨⌈(x - Real.pi) / (2 * Real.pi)⌉, ?_, ?_⟩
  · have hlt := Int.ceil_lt_add_one ((x - Real.pi) / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * Real.pi)
    have hsimp : 2 * Real.pi * ((x - Real.pi) / (2 * Real.pi) + 1) = x + Real.pi := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  · have hle := Int.le_ceil ((x - Real.pi) / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * Real.pi)
    have hsimp : 2 * Real.pi * ((x - Real.pi) / (2 * Real.pi)) = x - Real.pi := by
      field_simp [Real.pi_ne_zero]
    linarith

lemma villainShiftInterval_preimage (k : ℤ) :
    (fun φ : ℝ => φ + 2 * Real.pi * (k : ℝ)) ⁻¹' villainShiftInterval k =
      Set.Ioc (-Real.pi) Real.pi := by
  ext φ; simp only [Set.mem_preimage, villainShiftInterval, Set.mem_Ioc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma integrable_gaussian_mul_cexp {β : ℝ} (hβ : 0 < β) (s : ℝ) :
    Integrable (fun u : ℝ => (Real.exp (-(β / 2) * u ^ 2) : ℂ) *
      Complex.exp (Complex.I * (s : ℂ) * (u : ℂ))) volume := by
  have hcont : Continuous (fun u : ℝ => (Real.exp (-(β / 2) * u ^ 2) : ℂ) *
      Complex.exp (Complex.I * (s : ℂ) * (u : ℂ))) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine (integrable_exp_neg_mul_sq (by positivity : 0 < β / 2)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with u
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    show Complex.I * (s : ℂ) * (u : ℂ) = ((s * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Literal principal-angle Villain mode agrees with `villainMode` at `θ = 2 π r` (`r : ℤ`, `β > 0`),
i.e. whenever `θ ∈ 2 π ℤ` (`n = 0` gives `modeCoeff (villainWeight β hβ) r = villainMode β r 0`). -/
theorem villain_principal_eq_shifted_at_int {β : ℝ} (hβ : 0 < β) (r : ℤ) :
    modeCoeff (villainWeight β hβ) (r : ℝ) = villainMode β r 0 := by
  suffices hC : (modeCoeff (villainWeight β hβ) (r : ℝ) : ℂ) = (villainMode β r 0 : ℂ) by
    exact Complex.ofReal_injective hC
  rw [← complex_modeCoeff_eq, ← villainMode_eq_integral hβ r 0]
  congr 1
  have heq_neg : ∫ u : ℝ, (Real.exp (-(β / 2) * u ^ 2) : ℂ) *
      Complex.exp (Complex.I * (((0 : ℝ) : ℂ) / (2 * Real.pi) - (r : ℝ)) * (u : ℂ)) =
      ∫ u : ℝ, (Real.exp (-(β / 2) * u ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((r : ℝ) : ℂ) * (u : ℂ)) := by
    have h := MeasureTheory.integral_neg_eq_self (μ := volume)
      (f := fun u : ℝ => (Real.exp (-(β / 2) * u ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((r : ℝ) : ℂ) * (u : ℂ)))
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    have h1 : -(β / 2) * u ^ 2 = -(β / 2) * (-u) ^ 2 := by ring
    have h2 : Complex.I * (((0 : ℝ) : ℂ) / (2 * Real.pi) - (r : ℝ)) * (u : ℂ) =
        Complex.I * ((r : ℝ) : ℂ) * ((-u : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2]
  rw [heq_neg]
  let g : ℝ → ℂ := fun u => (Real.exp (-(β / 2) * u ^ 2) : ℂ) *
    Complex.exp (Complex.I * ((r : ℝ) : ℂ) * (u : ℂ))
  have hg_int : Integrable g volume := integrable_gaussian_mul_cexp hβ (r : ℝ)
  have htsum_int : ∫ u : ℝ, g u = ∑' k : ℤ, ∫ u in villainShiftInterval k, g u := by
    rw [← MeasureTheory.setIntegral_univ, ← villainShiftInterval_iUnion,
      MeasureTheory.integral_iUnion villainShiftInterval_measurable villainShiftInterval_disjoint
        hg_int.integrableOn]
  change ∫ φ in (-Real.pi)..Real.pi, ((villainWeight β hβ).w φ : ℂ) *
      Complex.exp (Complex.I * ((r : ℝ) : ℂ) * (φ : ℂ)) = ∫ u : ℝ, g u
  rw [htsum_int]
  have hshift : ∀ k : ℤ, ∫ u in villainShiftInterval k, g u =
      ∫ φ in Set.Ioc (-Real.pi) Real.pi,
        (Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((r : ℝ) : ℂ) * (φ : ℂ)) := by
    intro k
    have hmp := MeasureTheory.measurePreserving_add_right volume (2 * Real.pi * (k : ℝ))
    have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight _) g (villainShiftInterval k)
    rw [villainShiftInterval_preimage k] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
    dsimp only [g]
    congr 1
    have hexp : Complex.I * ((r : ℝ) : ℂ) * ((φ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
        Complex.I * ((r : ℝ) : ℂ) * (φ : ℂ) + ((r * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hshift]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hswap : ∫ φ in Set.Ioc (-Real.pi) Real.pi,
      ∑' k : ℤ, (Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((r : ℝ) : ℂ) * (φ : ℂ)) =
      ∑' k : ℤ, ∫ φ in Set.Ioc (-Real.pi) Real.pi,
        (Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((r : ℝ) : ℂ) * (φ : ℂ)) := by
    refine MeasureTheory.integral_tsum (fun k => ?_) ?_
    · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_id.add continuous_const).pow 2)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · have hnorm_eq : ∀ k : ℤ,
          ∫⁻ φ in Set.Ioc (-Real.pi) Real.pi,
              ‖(Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2) : ℂ) *
                Complex.exp (Complex.I * ((r : ℝ) : ℂ) * (φ : ℂ))‖ₑ =
            ∫⁻ u in villainShiftInterval k, ‖g u‖ₑ := by
        intro k
        have hmp := MeasureTheory.measurePreserving_add_right volume (2 * Real.pi * (k : ℝ))
        have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)
          (fun u => ‖g u‖ₑ) (villainShiftInterval k)
        rw [villainShiftInterval_preimage k] at h1
        rw [← h1]
        refine setLIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
        dsimp only [g]
        have he1 : ‖Complex.exp (Complex.I * ((r : ℝ) : ℂ) * (φ : ℂ))‖ = 1 := by
          rw [show Complex.I * ((r : ℝ) : ℂ) * (φ : ℂ) = (((r : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have he2 : ‖Complex.exp (Complex.I * ((r : ℝ) : ℂ) * ((φ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ))‖ = 1 := by
          rw [show Complex.I * ((r : ℝ) : ℂ) * ((φ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
              (((r : ℝ) * (φ + 2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul, he1, he2, mul_one]
      simp_rw [hnorm_eq]
      rw [← MeasureTheory.lintegral_iUnion villainShiftInterval_measurable villainShiftInterval_disjoint,
        villainShiftInterval_iUnion, MeasureTheory.Measure.restrict_univ]
      exact hg_int.2.ne
  rw [← hswap]
  refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
  dsimp only [villainWeight]
  rw [Complex.ofReal_tsum, tsum_mul_right]

/-- Uniform error bound between the literal principal-angle Villain mode coefficient and the
shifted Gaussian `villainMode β n θ` (`β > 0`): the difference is bounded by the Gaussian tail
`(2 / π) ∫_{π}^{∞} exp(-(β / 2) u²) du ≤ (2 / (π² β)) exp(-(β / 2) π²)`, exponentially small as `β → ∞`. -/
theorem villain_principal_sub_shifted_bound {β : ℝ} (hβ : 0 < β) (n : ℤ) (θ : ℝ) :
    |modeCoeff (villainWeight β hβ) (θ / (2 * Real.pi) - (n : ℝ)) - villainMode β n θ| ≤
      (2 / (Real.pi ^ 2 * β)) * Real.exp (-(β / 2) * Real.pi ^ 2) := by
  let s : ℝ := θ / (2 * Real.pi) - (n : ℝ)
  let g : ℝ → ℂ := fun u => (Real.exp (-(β / 2) * u ^ 2) : ℂ) *
    Complex.exp (Complex.I * (s : ℂ) * (u : ℂ))
  have hdiffC : ((modeCoeff (villainWeight β hβ) s - villainMode β n θ : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        (∑' k : ℤ, (Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ)) - 1) *
          ∫ u in villainShiftInterval k, g u) := by
    rw [Complex.ofReal_sub, ← complex_modeCoeff_eq, ← villainMode_eq_integral hβ n θ, ← mul_sub]
    congr 1
    have hg_int : Integrable g volume := integrable_gaussian_mul_cexp hβ s
    have htsum2 : ∫ u : ℝ, g u = ∑' k : ℤ, ∫ u in villainShiftInterval k, g u := by
      rw [← MeasureTheory.setIntegral_univ, ← villainShiftInterval_iUnion,
        MeasureTheory.integral_iUnion villainShiftInterval_measurable villainShiftInterval_disjoint
          hg_int.integrableOn]
    have hsum_norm : Summable (fun k : ℤ => ‖∫ u in villainShiftInterval k, g u‖) := by
      have h1 : Summable (fun k : ℤ => ∫ u in villainShiftInterval k, ‖g u‖) :=
        (MeasureTheory.hasSum_integral_iUnion villainShiftInterval_measurable
          villainShiftInterval_disjoint hg_int.norm.integrableOn).summable
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => MeasureTheory.norm_integral_le_integral_norm _) h1
    have htsum1 : ∫ φ in (-Real.pi)..Real.pi, ((villainWeight β hβ).w φ : ℂ) *
          Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) =
        ∑' k : ℤ, Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ)) *
          ∫ u in villainShiftInterval k, g u := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hrew_w : ∀ φ : ℝ,
          ((villainWeight β hβ).w φ : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) =
            ∑' k : ℤ, (Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2) : ℂ) *
              Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) := by
        intro φ; dsimp only [villainWeight]; rw [Complex.ofReal_tsum, tsum_mul_right]
      simp_rw [hrew_w]
      have hswap : ∫ φ in Set.Ioc (-Real.pi) Real.pi,
          ∑' k : ℤ, (Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2) : ℂ) *
            Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) =
          ∑' k : ℤ, ∫ φ in Set.Ioc (-Real.pi) Real.pi,
            (Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2) : ℂ) *
              Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) := by
        refine MeasureTheory.integral_tsum (fun k => ?_) ?_
        · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul ((continuous_id.add continuous_const).pow 2)))).mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
        · have hnorm_eq : ∀ k : ℤ,
              ∫⁻ φ in Set.Ioc (-Real.pi) Real.pi,
                  ‖(Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2) : ℂ) *
                    Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ))‖ₑ =
                ∫⁻ u in villainShiftInterval k, ‖g u‖ₑ := by
            intro k
            have hmp := MeasureTheory.measurePreserving_add_right volume (2 * Real.pi * (k : ℝ))
            have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)
              (fun u => ‖g u‖ₑ) (villainShiftInterval k)
            rw [villainShiftInterval_preimage k] at h1
            rw [← h1]
            refine setLIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
            dsimp only [g]
            have he1 : ‖Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ))‖ = 1 := by
              rw [show Complex.I * (s : ℂ) * (φ : ℂ) = ((s * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            have he2 : ‖Complex.exp (Complex.I * (s : ℂ) * ((φ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ))‖ = 1 := by
              rw [show Complex.I * (s : ℂ) * ((φ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
                  ((s * (φ + 2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul, he1, he2, mul_one]
          simp_rw [hnorm_eq]
          rw [← MeasureTheory.lintegral_iUnion villainShiftInterval_measurable
            villainShiftInterval_disjoint, villainShiftInterval_iUnion,
            MeasureTheory.Measure.restrict_univ]
          exact hg_int.2.ne
      rw [hswap]
      congr 1; ext k
      have hmp := MeasureTheory.measurePreserving_add_right volume (2 * Real.pi * (k : ℝ))
      have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight _) g (villainShiftInterval k)
      rw [villainShiftInterval_preimage k] at h1
      rw [← h1, ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
      dsimp only [g]
      have hphase : Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ)) *
          Complex.exp (Complex.I * (s : ℂ) * ((φ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) := by
        rw [← Complex.exp_add]
        have harg : -Complex.I * (θ : ℂ) * (k : ℂ) +
            Complex.I * (s : ℂ) * ((φ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
            Complex.I * (s : ℂ) * (φ : ℂ) + ((-n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [s]; push_cast; field_simp [Real.pi_ne_zero]; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      calc (Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2) : ℂ) *
            Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ))
          = (Real.exp (-(β / 2) * (φ + 2 * Real.pi * (k : ℝ)) ^ 2) : ℂ) *
              (Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ)) *
                Complex.exp (Complex.I * (s : ℂ) * ((φ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ))) := by
            rw [hphase]
        _ = _ := by ring
    have hmatch : ∫ u : ℝ, (Real.exp (-(β / 2) * u ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((θ / (2 * Real.pi) - (n : ℝ)) : ℂ) * (u : ℂ)) =
        ∫ u : ℝ, g u := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only [g, s]; push_cast; rfl
    rw [hmatch, htsum1, htsum2]
    have hs1 : Summable (fun k : ℤ => Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ)) *
        ∫ u in villainShiftInterval k, g u) := by
      refine Summable.of_norm ?_
      refine hsum_norm.congr fun k => ?_
      rw [norm_mul, show -Complex.I * (θ : ℂ) * (k : ℂ) = ((-(θ * (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hs2 : Summable (fun k : ℤ => ∫ u in villainShiftInterval k, g u) := Summable.of_norm hsum_norm
    rw [← hs1.tsum_sub hs2]
    congr 1; ext k; ring
  have habs_eq : |modeCoeff (villainWeight β hβ) s - villainMode β n θ| =
      ‖((modeCoeff (villainWeight β hβ) s - villainMode β n θ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq, hdiffC, norm_mul,
    show ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
      rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  have htail_int : Integrable (fun u : ℝ => Real.exp (-(β / 2) * u ^ 2)) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (by positivity : 0 < β / 2)
  have hsum_tail : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else
      2 * ∫ u in villainShiftInterval k, Real.exp (-(β / 2) * u ^ 2)) := by
    have hfull : Summable (fun k : ℤ => ∫ u in villainShiftInterval k, Real.exp (-(β / 2) * u ^ 2)) :=
      (MeasureTheory.hasSum_integral_iUnion villainShiftInterval_measurable
        villainShiftInterval_disjoint htail_int.integrableOn).summable
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hfull.mul_left 2)
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (by norm_num) (setIntegral_nonneg (villainShiftInterval_measurable k) fun _ _ => (Real.exp_pos _).le)
    · split_ifs
      · exact mul_nonneg (by norm_num) (setIntegral_nonneg (villainShiftInterval_measurable k) fun _ _ => (Real.exp_pos _).le)
      · exact le_rfl
  have hterm_le : ∀ k : ℤ,
      ‖(Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ)) - 1) * ∫ u in villainShiftInterval k, g u‖ ≤
        if k = 0 then 0 else 2 * ∫ u in villainShiftInterval k, Real.exp (-(β / 2) * u ^ 2) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), norm_mul]
      have hph : ‖Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ)) - 1‖ ≤ 2 := by
        calc ‖Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ)) - 1‖
            ≤ ‖Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by
            rw [show -Complex.I * (θ : ℂ) * (k : ℂ) = ((-(θ * (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      have hint_le : ‖∫ u in villainShiftInterval k, g u‖ ≤
          ∫ u in villainShiftInterval k, Real.exp (-(β / 2) * u ^ 2) := by
        calc _ ≤ ∫ u in villainShiftInterval k, ‖g u‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
          _ = ∫ u in villainShiftInterval k, Real.exp (-(β / 2) * u ^ 2) := by
            refine setIntegral_congr_fun (villainShiftInterval_measurable k) fun u _ => ?_
            dsimp only [g]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
              show Complex.I * (s : ℂ) * (u : ℂ) = ((s * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul hph hint_le (norm_nonneg _) (by norm_num)
  have hnorm_sum : ‖∑' k : ℤ, (Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ)) - 1) *
        ∫ u in villainShiftInterval k, g u‖ ≤
      ∑' k : ℤ, if k = 0 then (0 : ℝ) else 2 * ∫ u in villainShiftInterval k, Real.exp (-(β / 2) * u ^ 2) :=
    norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_tail) |>.trans
      (Summable.tsum_le_tsum hterm_le (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_tail) hsum_tail)
  -- Evaluate `∑'_{k ≠ 0} 2 ∫_{S k} exp(-(β/2) u²) = 4 ∫_{Ioi π} exp(-(β/2) u²)` using `tsum_int_split`
  have hS_pos : (⋃ m : ℕ, villainShiftInterval ((m + 1 : ℕ) : ℤ)) = Set.Ioi Real.pi := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioi, villainShiftInterval, Set.mem_Ioc]
    constructor
    · rintro ⟨m, h1, _⟩
      have hm : (1 : ℝ) ≤ (((m + 1 : ℕ) : ℤ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith [Real.pi_pos]
    · intro hgt
      let k : ℤ := ⌈(x - Real.pi) / (2 * Real.pi)⌉
      have hk_pos : 1 ≤ k := by
        have : (0 : ℝ) < (x - Real.pi) / (2 * Real.pi) := div_pos (by linarith) (by positivity)
        have := Int.lt_ceil.mpr this
        omega
      refine ⟨(k - 1).toNat, ?_, ?_⟩
      · have hcast : ((((k - 1).toNat + 1 : ℕ) : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast (by omega : ((k - 1).toNat + 1 : ℤ) = k)
        rw [hcast]
        have hlt := Int.ceil_lt_add_one ((x - Real.pi) / (2 * Real.pi))
        have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * Real.pi)
        have hsimp : 2 * Real.pi * ((x - Real.pi) / (2 * Real.pi) + 1) = x + Real.pi := by
          field_simp [Real.pi_ne_zero]; ring
        linarith
      · have hcast : ((((k - 1).toNat + 1 : ℕ) : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast (by omega : ((k - 1).toNat + 1 : ℤ) = k)
        rw [hcast]
        have hle' := Int.le_ceil ((x - Real.pi) / (2 * Real.pi))
        have hmul := mul_le_mul_of_nonneg_left hle' (by positivity : 0 ≤ 2 * Real.pi)
        have hsimp : 2 * Real.pi * ((x - Real.pi) / (2 * Real.pi)) = x - Real.pi := by
          field_simp [Real.pi_ne_zero]
        linarith
  have hS_neg : (⋃ m : ℕ, villainShiftInterval (-((m + 1 : ℕ) : ℤ))) = Set.Iic (-Real.pi) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, villainShiftInterval, Set.mem_Ioc]
    constructor
    · rintro ⟨m, _, h2⟩
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      push_cast at h2
      nlinarith [Real.pi_pos]
    · intro hle
      let k : ℤ := ⌈(x - Real.pi) / (2 * Real.pi)⌉
      have hk_neg : k ≤ -1 := by
        rw [Int.ceil_le, div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
        push_cast; linarith
      refine ⟨(-k - 1).toNat, ?_, ?_⟩
      · have hcast : -(((((-k - 1).toNat + 1 : ℕ) : ℤ)) : ℝ) = (k : ℝ) := by
          exact_mod_cast (by omega : -(((-k - 1).toNat + 1 : ℕ) : ℤ) = k)
        rw [Int.cast_neg, hcast]
        have hlt := Int.ceil_lt_add_one ((x - Real.pi) / (2 * Real.pi))
        have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * Real.pi)
        have hsimp : 2 * Real.pi * ((x - Real.pi) / (2 * Real.pi) + 1) = x + Real.pi := by
          field_simp [Real.pi_ne_zero]; ring
        linarith
      · have hcast : -(((((-k - 1).toNat + 1 : ℕ) : ℤ)) : ℝ) = (k : ℝ) := by
          exact_mod_cast (by omega : -(((-k - 1).toNat + 1 : ℕ) : ℤ) = k)
        rw [Int.cast_neg, hcast]
        have hle' := Int.le_ceil ((x - Real.pi) / (2 * Real.pi))
        have hmul := mul_le_mul_of_nonneg_left hle' (by positivity : 0 ≤ 2 * Real.pi)
        have hsimp : 2 * Real.pi * ((x - Real.pi) / (2 * Real.pi)) = x - Real.pi := by
          field_simp [Real.pi_ne_zero]
        linarith
  have htsum_ne_eq : (∑' k : ℤ, if k = 0 then (0 : ℝ) else
        2 * ∫ u in villainShiftInterval k, Real.exp (-(β / 2) * u ^ 2)) =
      4 * ∫ u in Set.Ioi Real.pi, Real.exp (-(β / 2) * u ^ 2) := by
    rw [tsum_int_split hsum_tail]
    simp only [ite_true, zero_add]
    have hpos_eq : (∑' m : ℕ, if ((m + 1 : ℕ) : ℤ) = 0 then (0 : ℝ) else
          2 * ∫ u in villainShiftInterval ((m + 1 : ℕ) : ℤ), Real.exp (-(β / 2) * u ^ 2)) =
        2 * ∫ u in Set.Ioi Real.pi, Real.exp (-(β / 2) * u ^ 2) := by
      have hrew : ∀ m : ℕ, (if ((m + 1 : ℕ) : ℤ) = 0 then (0 : ℝ) else
          2 * ∫ u in villainShiftInterval ((m + 1 : ℕ) : ℤ), Real.exp (-(β / 2) * u ^ 2)) =
          2 * ∫ u in villainShiftInterval ((m + 1 : ℕ) : ℤ), Real.exp (-(β / 2) * u ^ 2) := by
        intro m
        exact ite_eq_right_iff.mpr (fun h => absurd h (by omega : ((m + 1 : ℕ) : ℤ) ≠ 0))
      simp_rw [hrew, tsum_mul_left]
      congr 1
      have hdisj : Pairwise (Function.onFun Disjoint (fun m : ℕ => villainShiftInterval ((m + 1 : ℕ) : ℤ))) :=
        fun a b hab => villainShiftInterval_disjoint (by omega)
      rw [← hS_pos, MeasureTheory.integral_iUnion (fun m => villainShiftInterval_measurable _)
        hdisj htail_int.integrableOn]
    have hneg_eq : (∑' m : ℕ, if -((m + 1 : ℕ) : ℤ) = 0 then (0 : ℝ) else
          2 * ∫ u in villainShiftInterval (-((m + 1 : ℕ) : ℤ)), Real.exp (-(β / 2) * u ^ 2)) =
        2 * ∫ u in Set.Iic (-Real.pi), Real.exp (-(β / 2) * u ^ 2) := by
      have hrew : ∀ m : ℕ, (if -((m + 1 : ℕ) : ℤ) = 0 then (0 : ℝ) else
          2 * ∫ u in villainShiftInterval (-((m + 1 : ℕ) : ℤ)), Real.exp (-(β / 2) * u ^ 2)) =
          2 * ∫ u in villainShiftInterval (-((m + 1 : ℕ) : ℤ)), Real.exp (-(β / 2) * u ^ 2) := by
        intro m
        exact ite_eq_right_iff.mpr (fun h => absurd h (by omega : -((m + 1 : ℕ) : ℤ) ≠ 0))
      simp_rw [hrew, tsum_mul_left]
      congr 1
      have hdisj : Pairwise (Function.onFun Disjoint (fun m : ℕ => villainShiftInterval (-((m + 1 : ℕ) : ℤ)))) :=
        fun a b hab => villainShiftInterval_disjoint (by omega)
      rw [← hS_neg, MeasureTheory.integral_iUnion (fun m => villainShiftInterval_measurable _)
        hdisj htail_int.integrableOn]
    have hsym : ∫ u in Set.Iic (-Real.pi), Real.exp (-(β / 2) * u ^ 2) =
        ∫ u in Set.Ioi Real.pi, Real.exp (-(β / 2) * u ^ 2) := by
      have hsame : Set.Iic (-Real.pi) =ᵐ[volume] Set.Iio (-Real.pi) := Iio_ae_eq_Iic.symm
      rw [setIntegral_congr_set hsame, ← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      have hneg := MeasureTheory.integral_neg_eq_self (μ := volume)
        (f := (Set.Ioi Real.pi).indicator (fun u : ℝ => Real.exp (-(β / 2) * u ^ 2)))
      rw [← hneg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      by_cases hu : u < -Real.pi
      · have h1 : u ∈ Set.Iio (-Real.pi) := hu
        have h2 : -u ∈ Set.Ioi Real.pi := by show Real.pi < -u; linarith
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        congr 1; ring
      · have h1 : u ∉ Set.Iio (-Real.pi) := hu
        have h2 : -u ∉ Set.Ioi Real.pi := by show ¬ (Real.pi < -u); linarith
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hpos_eq, hneg_eq, hsym]; ring
  -- Elementary upper bound: `∫_{π}^∞ exp(-(β/2) u²) du ≤ (1 / (π β)) exp(-(β/2) π²)`
  have htail_le : ∫ u in Set.Ioi Real.pi, Real.exp (-(β / 2) * u ^ 2) ≤
      (1 / (Real.pi * β)) * Real.exp (-(β / 2) * Real.pi ^ 2) := by
    let F : ℝ → ℝ := fun u => -(1 / (Real.pi * β)) * Real.exp (-(β / 2) * u ^ 2)
    have hF_deriv : ∀ u ∈ Set.Ici Real.pi,
        HasDerivAt F ((u / Real.pi) * Real.exp (-(β / 2) * u ^ 2)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => -(β / 2) * t ^ 2) (-(β / 2) * (2 * u)) u := by
        convert (hasDerivAt_pow 2 u).const_mul (-(β / 2)) using 1
        norm_num
      have h2 := (h1.exp).const_mul (-(1 / (Real.pi * β)))
      convert h2 using 1
      field_simp [Real.pi_ne_zero, hβ.ne']
    have hF_tendsto : Tendsto F atTop (𝓝 0) := by
      have hlin : Tendsto (fun u : ℝ => -(β / 2) * u ^ 2) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_pow_atTop (by decide : 2 ≠ 0))
      have hexp : Tendsto (fun u : ℝ => Real.exp (-(β / 2) * u ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa [F] using hexp.const_mul (-(1 / (Real.pi * β)))
    have hint_dom : ∫ u in Set.Ioi Real.pi, (u / Real.pi) * Real.exp (-(β / 2) * u ^ 2) =
        (1 / (Real.pi * β)) * Real.exp (-(β / 2) * Real.pi ^ 2) := by
      have h := integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv
        (fun u hu => mul_nonneg (div_nonneg (le_trans Real.pi_pos.le hu.le) Real.pi_pos.le) (Real.exp_pos _).le)
        hF_tendsto
      rw [h]; dsimp only [F]; ring
    have hint_u : IntegrableOn (fun u : ℝ => (u / Real.pi) * Real.exp (-(β / 2) * u ^ 2))
        (Set.Ioi Real.pi) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hF_deriv
        (fun u hu => mul_nonneg (div_nonneg (le_trans Real.pi_pos.le hu.le) Real.pi_pos.le) (Real.exp_pos _).le)
        hF_tendsto
    rw [← hint_dom]
    refine setIntegral_mono_on htail_int.integrableOn hint_u measurableSet_Ioi fun u hu => ?_
    have h1 : (1 : ℝ) ≤ u / Real.pi := (one_le_div Real.pi_pos).mpr hu.le
    nlinarith [Real.exp_pos (-(β / 2) * u ^ 2)]
  calc (1 / (2 * Real.pi)) * ‖∑' k : ℤ, (Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ)) - 1) *
          ∫ u in villainShiftInterval k, g u‖
      ≤ (1 / (2 * Real.pi)) * (4 * ∫ u in Set.Ioi Real.pi, Real.exp (-(β / 2) * u ^ 2)) := by
        gcongr; rw [← htsum_ne_eq]; exact hnorm_sum
    _ ≤ (1 / (2 * Real.pi)) * (4 * ((1 / (Real.pi * β)) * Real.exp (-(β / 2) * Real.pi ^ 2))) := by
        gcongr
    _ = (2 / (Real.pi ^ 2 * β)) * Real.exp (-(β / 2) * Real.pi ^ 2) := by
        field_simp [Real.pi_ne_zero, hβ.ne']; ring

/-- Exact periodic partition function of the Villain-shifted heat-kernel model (`P ≥ 1, β > 0`):
`Z̃_P(β, θ) = ∑' n : ℤ, (villainMode β n θ)^P`. -/
def ZVillainPer (P : ℕ) (β θ : ℝ) : ℝ :=
  ∑' n : ℤ, (villainMode β n θ) ^ P

/-- Exact fixed-charge sector weight of the Villain-shifted model (`P ≥ 1, β > 0`):
a pure Gaussian `g̃_q(P, β) = (2 π β)^(-(P - 1)/2) / √P · exp(-(2 π² β / P) q²)`. -/
def gVillainPer (P : ℕ) (β : ℝ) (q : ℤ) : ℝ :=
  (2 * Real.pi * β) ^ (-(((P : ℝ) - 1) / 2)) / Real.sqrt (P : ℝ) *
    Real.exp (-(2 * Real.pi ^ 2 * β / (P : ℝ)) * (q : ℝ) ^ 2)

/-- Complex fixed-charge sector weight with exact topological phase `exp(i θ q)`. -/
def ZVillainSector (P : ℕ) (β θ : ℝ) (q : ℤ) : ℂ :=
  (gVillainPer P β q : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ))

theorem gVillainPer_pos {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    0 < gVillainPer P β q := by
  unfold gVillainPer
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  exact mul_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hPpos))
    (Real.exp_pos _)

theorem gVillainPer_even (P : ℕ) (β : ℝ) (q : ℤ) :
    gVillainPer P β (-q) = gVillainPer P β q := by
  unfold gVillainPer
  simp

theorem summable_gVillainPer {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) :
    Summable (fun q : ℤ => gVillainPer P β q) := by
  unfold gVillainPer
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  exact (summable_exp_neg_mul_int_sq (by positivity : 0 < 2 * Real.pi ^ 2 * β / (P : ℝ))).mul_left _

theorem summable_villainMode_pow {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    Summable (fun n : ℤ => (villainMode β n θ) ^ P) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hrew : ∀ n : ℤ, (villainMode β n θ) ^ P =
      (1 / Real.sqrt (2 * Real.pi * β)) ^ P *
        Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - θ / (2 * Real.pi)) ^ 2) := by
    intro n
    unfold villainMode
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2; ring
  simp_rw [hrew]
  refine Summable.mul_left _ ?_
  -- Bound `-((P / (2 β)) * (n - a)²) ≤ (P / (2 β)) * a² - (P / (4 β)) * n²`
  let a : ℝ := θ / (2 * Real.pi)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    ((summable_exp_neg_mul_int_sq (by positivity : 0 < (P : ℝ) / (4 * β))).mul_left
      (Real.exp ((P : ℝ) / (2 * β) * a ^ 2)))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ ((n : ℝ) - 2 * a) ^ 2 := sq_nonneg _
  have hkey : ((n : ℝ) - a) ^ 2 ≥ (n : ℝ) ^ 2 / 2 - a ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ (P : ℝ) / (2 * β))
  have h4 : (P : ℝ) / (2 * β) * ((n : ℝ) ^ 2 / 2) = (P : ℝ) / (4 * β) * (n : ℝ) ^ 2 := by ring
  dsimp only [a] at hmul ⊢
  linarith

theorem ZVillainPer_pos {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    0 < ZVillainPer P β θ := by
  unfold ZVillainPer
  have h0 : 0 < (villainMode β 0 θ) ^ P := pow_pos (villainMode_pos hβ 0 θ) P
  exact lt_of_lt_of_le h0
    ((summable_villainMode_pow hP hβ θ).le_tsum 0 (fun n _ => pow_nonneg (villainMode_pos hβ n θ).le P))

/-- **Exact Poisson-summation duality** in the Villain-shifted model (`P ≥ 1, β > 0, θ : ℝ`):
`Z̃_P(β, θ) = ∑' q : ℤ, g̃_q(P, β) e^{i θ q}`. -/
theorem ZVillainPer_eq_tsum_gVillainPer {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    (ZVillainPer P β θ : ℂ) = ∑' q : ℤ, ZVillainSector P β θ q := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  let aR : ℝ := 2 * Real.pi * β / (P : ℝ)
  have haR : 0 < aR := by positivity
  have ha : 0 < (aR : ℂ).re := by rw [Complex.ofReal_re]; exact haR
  have hpois := Complex.tsum_exp_neg_quadratic ha (Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ))
  -- Simplify LHS of `hpois` to `∑' q, exp(-(2π²β/P) q² + i θ q)`
  have hL : ∀ q : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (aR : ℂ) * (q : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * (Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ)) * (q : ℂ)) =
        (Real.exp (-(2 * Real.pi ^ 2 * β / (P : ℝ)) * (q : ℝ) ^ 2) : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ)) := by
    intro q
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; dsimp only [aR]; push_cast; field_simp [Real.pi_ne_zero, hPpos.ne']
  -- Simplify RHS of `hpois` to `(1 / √aR) * ∑' n, exp(-(P/(2β)) (n - θ/(2π))²)`
  have hR : ∀ n : ℤ,
      Complex.exp (-(Real.pi : ℂ) / (aR : ℂ) *
          ((n : ℂ) + Complex.I * (Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ))) ^ 2) =
        (Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - θ / (2 * Real.pi)) ^ 2) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1; dsimp only [aR]
    have hI2 : Complex.I * (Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ)) =
        -((θ / (2 * Real.pi) : ℝ) : ℂ) := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [hI2]
    push_cast
    field_simp [Real.pi_ne_zero, hβ.ne', hPpos.ne']
    ring
  simp_rw [hL, hR] at hpois
  have hpow : (1 : ℂ) / (aR : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (P : ℝ) / Real.sqrt (2 * Real.pi * β) : ℝ) : ℂ) := by
    have h1 : (aR : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (2 * Real.pi * β) / Real.sqrt (P : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity)]
    have h2 : (aR : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi * β) / Real.sqrt (P : ℝ) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow haR.le, h1]
    rw [h2]
    push_cast
    field_simp [(Real.sqrt_pos.mpr hPpos).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * β)).ne']
  rw [hpow] at hpois
  -- Multiply both sides by `(2 π β)^(-(P-1)/2) / √P`
  let pre : ℝ := (2 * Real.pi * β) ^ (-(((P : ℝ) - 1) / 2)) / Real.sqrt (P : ℝ)
  have hmul := congrArg ((pre : ℂ) * ·) hpois
  rw [← tsum_mul_left, ← mul_assoc, ← tsum_mul_left] at hmul
  have hlhs_match : (∑' q : ℤ, (pre : ℂ) *
      ((Real.exp (-(2 * Real.pi ^ 2 * β / (P : ℝ)) * (q : ℝ) ^ 2) : ℂ) *
        Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ)))) = ∑' q : ℤ, ZVillainSector P β θ q := by
    congr 1; ext q; unfold ZVillainSector gVillainPer; dsimp only [pre]; push_cast; ring
  have hpre_prod : pre * (Real.sqrt (P : ℝ) / Real.sqrt (2 * Real.pi * β)) =
      (1 / Real.sqrt (2 * Real.pi * β)) ^ P := by
    dsimp only [pre]
    have hsqrtP : Real.sqrt (P : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
    have h2piβ : 0 < 2 * Real.pi * β := by positivity
    rw [div_mul_div_cancel₀ hsqrtP, div_eq_mul_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_neg h2piβ.le, ← Real.rpow_add h2piβ]
    simp only [one_div]
    rw [inv_pow, ← Real.rpow_natCast _ P, ← Real.rpow_mul h2piβ.le, ← Real.rpow_neg h2piβ.le]
    congr 1; ring
  have hrhs_match : (∑' n : ℤ, (pre : ℂ) * ((Real.sqrt (P : ℝ) / Real.sqrt (2 * Real.pi * β) : ℝ) : ℂ) *
      (Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - θ / (2 * Real.pi)) ^ 2) : ℂ)) =
      (ZVillainPer P β θ : ℂ) := by
    have hpreC : (pre : ℂ) * ((Real.sqrt (P : ℝ) / Real.sqrt (2 * Real.pi * β) : ℝ) : ℂ) =
        (((1 / Real.sqrt (2 * Real.pi * β)) ^ P : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hpre_prod]
    simp_rw [hpreC]
    unfold ZVillainPer
    rw [Complex.ofReal_tsum]
    congr 1; ext n
    unfold villainMode
    rw [mul_pow, ← Real.exp_natCast_mul, ← Complex.ofReal_mul]
    congr 2; congr 1; ring
  rw [hlhs_match, hrhs_match] at hmul
  exact hmul.symm

theorem ZVillainPer_even (P : ℕ) (β θ : ℝ) :
    ZVillainPer P β (-θ) = ZVillainPer P β θ := by
  unfold ZVillainPer
  have hrew : ∀ n : ℤ, (villainMode β n (-θ)) ^ P = (villainMode β (-n) θ) ^ P := by
    intro n; congr 1; unfold villainMode; congr 2; push_cast; ring
  simp_rw [hrew]
  exact Equiv.tsum_eq (Equiv.neg ℤ) (fun n : ℤ => (villainMode β n θ) ^ P)

theorem ZVillainPer_periodic (P : ℕ) (β θ : ℝ) :
    ZVillainPer P β (θ + 2 * Real.pi) = ZVillainPer P β θ := by
  unfold ZVillainPer
  have hrew : ∀ n : ℤ, (villainMode β n (θ + 2 * Real.pi)) ^ P = (villainMode β (n - 1) θ) ^ P := by
    intro n; congr 1; unfold villainMode; congr 2; push_cast; field_simp [Real.pi_ne_zero]; ring
  simp_rw [hrew]
  exact Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) (fun n : ℤ => (villainMode β n θ) ^ P)

/-! ### Exact interface-holonomy projection and failure of discrete convolution in Model Ṽ -/

/-- Decoupled partition function for two subregions of `P1, P2` plaquettes when the shared
interface holonomy is frozen to `ψ = 0` (forcing integer charge separately on each subregion). -/
def ZVillainDecoupled (P1 P2 : ℕ) (β θ : ℝ) : ℝ :=
  ZVillainPer P1 β θ * ZVillainPer P2 β θ

/-- **Strict inequality between unconstrained and interface-frozen partition functions**
(`P1, P2 ≥ 1, β > 0, θ : ℝ`): freezing the interface adds the strictly positive off-diagonal
Fourier sum `∑_{n ≠ m} c̃_n^{P1} c̃_m^{P2} > 0`. -/
theorem ZVillainPer_lt_decoupled {P1 P2 : ℕ} (h1 : 1 ≤ P1) (h2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    ZVillainPer (P1 + P2) β θ < ZVillainDecoupled P1 P2 β θ := by
  unfold ZVillainDecoupled ZVillainPer
  have hs1 := summable_villainMode_pow h1 hβ θ
  have hs2 := summable_villainMode_pow h2 hβ θ
  have hs12 := summable_villainMode_pow (by omega : 1 ≤ P1 + P2) hβ θ
  have hprod : (∑' n : ℤ, (villainMode β n θ) ^ P1) * (∑' m : ℤ, (villainMode β m θ) ^ P2) =
      ∑' n : ℤ, (villainMode β n θ) ^ P1 * (∑' m : ℤ, (villainMode β m θ) ^ P2) :=
    (tsum_mul_right).symm
  rw [hprod]
  have hle : ∀ n : ℤ, (villainMode β n θ) ^ (P1 + P2) ≤
      (villainMode β n θ) ^ P1 * (∑' m : ℤ, (villainMode β m θ) ^ P2) := by
    intro n
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left
      (hs2.le_tsum n (fun m _ => pow_nonneg (villainMode_pos hβ m θ).le P2))
      (pow_nonneg (villainMode_pos hβ n θ).le P1)
  have hstrict0 : (villainMode β 0 θ) ^ (P1 + P2) <
      (villainMode β 0 θ) ^ P1 * (∑' m : ℤ, (villainMode β m θ) ^ P2) := by
    rw [pow_add]
    refine mul_lt_mul_of_pos_left ?_ (pow_pos (villainMode_pos hβ 0 θ) P1)
    have hpair : (villainMode β 0 θ) ^ P2 + (villainMode β 1 θ) ^ P2 ≤
        ∑' m : ℤ, (villainMode β m θ) ^ P2 := by
      have hfin := hs2.sum_le_tsum ({0, 1} : Finset ℤ)
        (fun m _ => pow_nonneg (villainMode_pos hβ m θ).le P2)
      simpa using hfin
    linarith [pow_pos (villainMode_pos hβ 1 θ) P2]
  exact hs12.tsum_lt_tsum (i := 0) hle hstrict0 (hs1.mul_right _)

/-- **Interface holonomy integral projects onto the diagonal `n = m`**: integrating the product of
fixed-holonomy subregion partition functions over the interface holonomy `ψ ∈ (-π, π]` recovers
`ZVillainPer (P1 + P2) β θ` (`P1, P2 ≥ 1, β > 0`). -/
theorem ZVillainPer_interface_projection {P1 P2 : ℕ} (h1 : 1 ≤ P1) (h2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ ψ in (-Real.pi)..Real.pi,
          (∑' n : ℤ, ((villainMode β n θ) ^ P1 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (ψ : ℂ))) *
          (∑' m : ℤ, ((villainMode β m θ) ^ P2 : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (ψ : ℂ))) =
      (ZVillainPer (P1 + P2) β θ : ℂ) := by
  have hs1 := summable_villainMode_pow h1 hβ θ
  have hs2 := summable_villainMode_pow h2 hβ θ
  have hortho : ∀ n m : ℤ,
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ψ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (ψ : ℂ)) =
        if n = m then 1 else 0 := by
    intro n m
    by_cases hnm : n = m
    · subst hnm
      simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.real_smul, mul_one, ite_true]
      push_cast; field_simp [Real.pi_ne_zero]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hnm)]
      let k : ℤ := n - m
      have hk : k ≠ 0 := sub_ne_zero.mpr hnm
      have hkC : (Complex.I * (k : ℂ)) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
      have hderiv : ∀ ψ ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (Complex.I * (k : ℂ)))
            (Complex.exp (Complex.I * (k : ℂ) * (ψ : ℂ))) ψ := by
        intro ψ _
        have h1 : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) ψ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := ψ)).const_mul (Complex.I * (k : ℂ))
        have h2 := (h1.cexp).div_const (Complex.I * (k : ℂ))
        convert h2 using 1
        field_simp [hkC]
      have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      have hper : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
        have harg : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
            Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hper, sub_self, mul_zero]
  -- Expand product as a double sum over `ℤ × ℤ` and swap with `∫`
  have hprod_sum : ∀ ψ : ℝ,
      (∑' n : ℤ, ((villainMode β n θ) ^ P1 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (ψ : ℂ))) *
      (∑' m : ℤ, ((villainMode β m θ) ^ P2 : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (ψ : ℂ))) =
      ∑' p : ℤ × ℤ, ((villainMode β p.1 θ) ^ P1 * (villainMode β p.2 θ) ^ P2 : ℂ) *
        Complex.exp (Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (ψ : ℂ)) := by
    intro ψ
    have ha1 : Summable (fun n : ℤ => ((villainMode β n θ) ^ P1 : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (ψ : ℂ))) := by
      refine Summable.of_norm ?_
      refine hs1.congr fun n => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (villainMode_pos hβ n θ).le,
        show Complex.I * (n : ℂ) * (ψ : ℂ) = (((n : ℝ) * ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have ha2 : Summable (fun m : ℤ => ((villainMode β m θ) ^ P2 : ℂ) *
        Complex.exp (-Complex.I * (m : ℂ) * (ψ : ℂ))) := by
      refine Summable.of_norm ?_
      refine hs2.congr fun m => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (villainMode_pos hβ m θ).le,
        show -Complex.I * (m : ℂ) * (ψ : ℂ) = ((-((m : ℝ) * ψ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [tsum_mul_tsum_of_summable_norm ha1.norm ha2.norm]
    congr 1; ext ⟨n, m⟩
    rw [show (((villainMode β n θ) ^ P1 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (ψ : ℂ))) *
        (((villainMode β m θ) ^ P2 : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (ψ : ℂ))) =
        ((villainMode β n θ) ^ P1 * (villainMode β m θ) ^ P2 : ℂ) *
          (Complex.exp (Complex.I * (n : ℂ) * (ψ : ℂ)) * Complex.exp (-Complex.I * (m : ℂ) * (ψ : ℂ))) by
      ring]
    rw [← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hprod_sum]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hswap : ∫ ψ in Set.Ioc (-Real.pi) Real.pi,
      ∑' p : ℤ × ℤ, ((villainMode β p.1 θ) ^ P1 * (villainMode β p.2 θ) ^ P2 : ℂ) *
        Complex.exp (Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (ψ : ℂ)) =
      ∑' p : ℤ × ℤ, ∫ ψ in Set.Ioc (-Real.pi) Real.pi,
        ((villainMode β p.1 θ) ^ P1 * (villainMode β p.2 θ) ^ P2 : ℂ) *
          Complex.exp (Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (ψ : ℂ)) := by
    refine MeasureTheory.integral_tsum (fun p =>
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable) ?_
    have hnorm : ∀ p : ℤ × ℤ,
        ∫⁻ ψ in Set.Ioc (-Real.pi) Real.pi,
            ‖((villainMode β p.1 θ) ^ P1 * (villainMode β p.2 θ) ^ P2 : ℂ) *
              Complex.exp (Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (ψ : ℂ))‖ₑ =
          ENNReal.ofReal ((2 * Real.pi) * ((villainMode β p.1 θ) ^ P1 * (villainMode β p.2 θ) ^ P2)) := by
      intro p
      have hconst : ∀ ψ : ℝ,
          ‖((villainMode β p.1 θ) ^ P1 * (villainMode β p.2 θ) ^ P2 : ℂ) *
            Complex.exp (Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (ψ : ℂ))‖ₑ =
          ENNReal.ofReal ((villainMode β p.1 θ) ^ P1 * (villainMode β p.2 θ) ^ P2) := by
        intro ψ
        rw [← ofReal_norm, norm_mul, norm_mul, norm_pow, norm_pow,
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (villainMode_pos hβ p.1 θ).le,
          Real.norm_of_nonneg (villainMode_pos hβ p.2 θ).le,
          show Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (ψ : ℂ) =
            ((((p.1 - p.2 : ℤ) : ℝ) * ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      simp_rw [hconst, MeasureTheory.setLIntegral_const, Real.volume_Ioc]
      rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (villainMode_pos hβ p.1 θ).le P1)
        (pow_nonneg (villainMode_pos hβ p.2 θ).le P2))]
      congr 1; ring
    simp_rw [hnorm]
    let u : ℤ × ℤ → ℝ := fun p =>
      (2 * Real.pi) * ((villainMode β p.1 θ) ^ P1 * (villainMode β p.2 θ) ^ P2)
    have hu_nonneg : ∀ p : ℤ × ℤ, 0 ≤ u p := fun p =>
      mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (villainMode_pos hβ p.1 θ).le P1)
        (pow_nonneg (villainMode_pos hβ p.2 θ).le P2))
    have hsum_pair : Summable u :=
      (hs1.mul_of_nonneg hs2 (fun _ => pow_nonneg (villainMode_pos hβ _ θ).le P1)
        (fun _ => pow_nonneg (villainMode_pos hβ _ θ).le P2)).mul_left (2 * Real.pi)
    change (∑' p : ℤ × ℤ, ENNReal.ofReal (u p)) ≠ ⊤
    rw [← ENNReal.ofReal_tsum_of_nonneg hu_nonneg hsum_pair]
    exact ENNReal.ofReal_ne_top
  rw [hswap, ← tsum_mul_left]
  have hterm : ∀ p : ℤ × ℤ,
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ψ in Set.Ioc (-Real.pi) Real.pi,
          ((villainMode β p.1 θ) ^ P1 * (villainMode β p.2 θ) ^ P2 : ℂ) *
            Complex.exp (Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (ψ : ℂ)) =
        if p.1 = p.2 then ((villainMode β p.1 θ) ^ (P1 + P2) : ℂ) else 0 := by
    intro ⟨n, m⟩
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      mul_left_comm, hortho n m]
    split_ifs with hnm
    · subst hnm; simp [pow_add]
    · simp
  simp_rw [hterm]
  have hsum_diag_C : Summable (fun p : ℤ × ℤ =>
      if p.1 = p.2 then ((villainMode β p.1 θ) ^ (P1 + P2) : ℂ) else 0) := by
    refine Summable.of_norm ?_
    have hdiag : Summable (fun p : ℤ × ℤ =>
        if p.1 = p.2 then (villainMode β p.1 θ) ^ (P1 + P2) else 0) := by
      have hs12 := summable_villainMode_pow (by omega : 1 ≤ P1 + P2) hβ θ
      rw [← (Equiv.sigmaEquivProd ℤ ℤ).summable_iff]
      refine (summable_sigma_of_nonneg (fun p => by
        dsimp only [Function.comp_def, Equiv.sigmaEquivProd_apply]
        split_ifs
        · exact pow_nonneg (villainMode_pos hβ _ θ).le _
        · exact le_rfl)).mpr ⟨?_, ?_⟩
      · intro n; exact summable_of_ne_finset_zero (s := {n}) (fun m hm => by simp [Ne.symm (Finset.mem_singleton.not.mp hm)])
      · simpa [tsum_ite_eq] using hs12
    refine hdiag.congr fun ⟨n, m⟩ => ?_
    split_ifs <;> simp [abs_of_pos (villainMode_pos hβ _ θ)]
  rw [hsum_diag_C.tsum_prod]
  dsimp only
  simp_rw [tsum_ite_eq']
  unfold ZVillainPer
  rw [Complex.ofReal_tsum]
  congr 1; ext n; push_cast; rfl

/-- For `P1, P2 ≥ 1` and `β > 0`, the decoupled (interface-frozen) Villain-shifted partition
function equals the Fourier series of the discrete convolution of `gVillainPer P1 β` and
`gVillainPer P2 β`. -/
theorem ZVillainDecoupled_eq_convolution {P1 P2 : ℕ} (h1 : 1 ≤ P1) (h2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    (ZVillainDecoupled P1 P2 β θ : ℂ) =
      ∑' q : ℤ, ((∑' q1 : ℤ, gVillainPer P1 β q1 * gVillainPer P2 β (q - q1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ)) := by
  unfold ZVillainDecoupled
  rw [Complex.ofReal_mul, ZVillainPer_eq_tsum_gVillainPer h1 hβ θ,
    ZVillainPer_eq_tsum_gVillainPer h2 hβ θ]
  have hs1 : Summable (fun q : ℤ => ‖ZVillainSector P1 β θ q‖) := by
    refine (summable_gVillainPer h1 hβ).congr fun q => ?_
    unfold ZVillainSector
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gVillainPer_pos h1 hβ q).le,
      show Complex.I * (θ : ℂ) * (q : ℂ) = ((θ * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hs2 : Summable (fun q : ℤ => ‖ZVillainSector P2 β θ q‖) := by
    refine (summable_gVillainPer h2 hβ).congr fun q => ?_
    unfold ZVillainSector
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gVillainPer_pos h2 hβ q).le,
      show Complex.I * (θ : ℂ) * (q : ℂ) = ((θ * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [tsum_mul_tsum_of_summable_norm hs1 hs2]
  -- Shear bijection `(q1, q2) ↦ (q1 + q2, q1)`
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun p => (p.2, p.1 - p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨q, a⟩ => by simp }
  rw [← Equiv.tsum_eq e.symm]
  dsimp only [e, Equiv.coe_fn_symm_mk]
  have hsum_pair : Summable (fun p : ℤ × ℤ => ZVillainSector P1 β θ p.2 * ZVillainSector P2 β θ (p.1 - p.2)) := by
    have h0 : Summable (fun p : ℤ × ℤ => ZVillainSector P1 β θ p.1 * ZVillainSector P2 β θ p.2) :=
      Summable.of_norm ((hs1.mul_of_nonneg hs2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
        fun p => (norm_mul _ _).symm)
    exact (Equiv.summable_iff e.symm).mpr h0
  rw [hsum_pair.tsum_prod]
  congr 1; ext q
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  congr 1; ext q1
  unfold ZVillainSector
  rw [show ((gVillainPer P1 β q1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (q1 : ℂ))) *
      ((gVillainPer P2 β (q - q1) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * ((q - q1 : ℤ) : ℂ))) =
      ((gVillainPer P1 β q1 * gVillainPer P2 β (q - q1) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (θ : ℂ) * (q1 : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ) * ((q - q1 : ℤ) : ℂ))) by push_cast; ring]
  rw [← Complex.exp_add]
  congr 2; push_cast; ring

/-- **Discrete convolution fails for `gVillainPer` for EVERY `P1, P2 ≥ 1` and `β > 0`**
(since summing over `q` gives `ZVillainDecoupled P1 P2 β 0 > ZVillainPer (P1 + P2) β 0`). -/
theorem gVillainPer_convolution_fails {P1 P2 : ℕ} (h1 : 1 ≤ P1) (h2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) :
    ∃ q : ℤ, (∑' q1 : ℤ, gVillainPer P1 β q1 * gVillainPer P2 β (q - q1)) ≠
      gVillainPer (P1 + P2) β q := by
  by_contra hall
  push Not at hall
  have hdec := ZVillainDecoupled_eq_convolution h1 h2 hβ 0
  have hper := ZVillainPer_eq_tsum_gVillainPer (by omega : 1 ≤ P1 + P2) hβ 0
  simp_rw [hall] at hdec
  have heq : (ZVillainDecoupled P1 P2 β 0 : ℂ) = (ZVillainPer (P1 + P2) β 0 : ℂ) := by
    rw [hdec, hper]; rfl
  exact (ZVillainPer_lt_decoupled h1 h2 hβ 0).ne' (Complex.ofReal_injective heq)

/-- Explicit closed-form `P1 = P2 = 1, q = 0` strict inequality for `gVillainPer` (`β > 0`):
`∑' q1, g̃_{q1}(1, β) g̃_{-q1}(1, β) > g̃_0(2, β)`. -/
theorem gVillainPer_convolution_gt_one_one {β : ℝ} (hβ : 0 < β) :
    gVillainPer 2 β 0 < ∑' q1 : ℤ, gVillainPer 1 β q1 * gVillainPer 1 β (0 - q1) := by
  have h1 : ∀ q1 : ℤ, gVillainPer 1 β q1 * gVillainPer 1 β (0 - q1) =
      Real.exp (-(4 * Real.pi ^ 2 * β) * (q1 : ℝ) ^ 2) := by
    intro q1
    unfold gVillainPer
    simp only [Nat.cast_one, sub_self, zero_div, neg_zero, Real.rpow_zero, Real.sqrt_one, div_one,
      one_mul, zero_sub, Int.cast_neg, neg_sq, ← Real.exp_add]
    congr 1; ring
  simp_rw [h1]
  have hpois := Real.tsum_exp_neg_mul_int_sq (a := 4 * Real.pi * β) (by positivity)
  have hrew : ∀ q1 : ℤ, Real.exp (-(4 * Real.pi ^ 2 * β) * (q1 : ℝ) ^ 2) =
      Real.exp (-Real.pi * (4 * Real.pi * β) * (q1 : ℝ) ^ 2) := by
    intro q1; congr 1; ring
  simp_rw [hrew]
  rw [hpois]
  have hg2 : gVillainPer 2 β 0 = 1 / (4 * Real.pi * β) ^ (1 / 2 : ℝ) := by
    unfold gVillainPer
    simp only [Nat.cast_ofNat, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      Real.exp_zero, mul_one]
    have h2piβ : 0 < 2 * Real.pi * β := by positivity
    rw [show -(((2 : ℝ) - 1) / 2) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h2piβ.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_eq_mul_inv, ← mul_inv,
      ← Real.sqrt_mul h2piβ.le, show 2 * Real.pi * β * 2 = 4 * Real.pi * β by ring, one_div]
  rw [hg2]
  have hsum_gt_one : 1 < ∑' n : ℤ, Real.exp (-Real.pi / (4 * Real.pi * β) * (n : ℝ) ^ 2) := by
    have hs := summable_exp_neg_mul_int_sq (c := Real.pi / (4 * Real.pi * β)) (by positivity)
    have hrew2 : ∀ n : ℤ, Real.exp (-Real.pi / (4 * Real.pi * β) * (n : ℝ) ^ 2) =
        Real.exp (-(Real.pi / (4 * Real.pi * β)) * (n : ℝ) ^ 2) := by intro n; congr 1; ring
    simp_rw [hrew2]
    have hfin := hs.sum_le_tsum ({0, 1} : Finset ℤ) (fun _ _ => (Real.exp_pos _).le)
    simp only [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), Int.cast_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, Real.exp_zero] at hfin
    linarith [Real.exp_pos (-(Real.pi / (4 * Real.pi * β)) * ((1 : ℤ) : ℝ) ^ 2)]
  have hpos : 0 < (1 : ℝ) / (4 * Real.pi * β) ^ (1 / 2 : ℝ) :=
    div_pos one_pos (Real.rpow_pos_of_pos (by positivity) _)
  nlinarith

/-! ### Continuum Gaussian scaling vs. modified Bessel obstruction -/

/-- Normalized Villain-shifted sector ratios depend ONLY on the continuum area `A = P / β`
as a pure Gaussian `exp(-2 π² q² / A)` (`P ≥ 1, β > 0`). -/
theorem gVillainPer_ratio_eq_gaussian {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    gVillainPer P β q / gVillainPer P β 0 =
      Real.exp (-(2 * Real.pi ^ 2 / ((P : ℝ) / β)) * (q : ℝ) ^ 2) := by
  unfold gVillainPer
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hpre_ne : (2 * Real.pi * β) ^ (-(((P : ℝ) - 1) / 2)) / Real.sqrt (P : ℝ) ≠ 0 :=
    (div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hPpos)).ne'
  simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one]
  rw [mul_div_cancel_left₀ _ hpre_ne]
  congr 1
  field_simp [hPpos.ne', hβ.ne']

/-- Exact fourth-power ratio identity of the Gaussian sector weights:
`g̃_2(P, β) / g̃_0(P, β) = (g̃_1(P, β) / g̃_0(P, β)) ^ 4` for ALL `P ≥ 1, β > 0`. -/
theorem gVillainPer_ratio_two_eq_pow_four {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) :
    gVillainPer P β 2 / gVillainPer P β 0 = (gVillainPer P β 1 / gVillainPer P β 0) ^ 4 := by
  rw [gVillainPer_ratio_eq_gaussian hP hβ 2, gVillainPer_ratio_eq_gaussian hP hβ 1,
    ← Real.exp_natCast_mul]
  congr 1; push_cast; ring

/-- Standard modified Bessel function of the first kind `I_n(x) = ∑_{k=0}^∞ (x/2)^{2k+n} / (k! (k+n)!)`. -/
def besselINat (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (x / 2) ^ (2 * k + n) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + n) : ℝ))

theorem besselINat_summable (n : ℕ) (x : ℝ) :
    Summable (fun k : ℕ => (x / 2) ^ (2 * k + n) /
      ((Nat.factorial k : ℝ) * (Nat.factorial (k + n) : ℝ))) := by
  have hexp : Summable (fun k : ℕ => (|x / 2| ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
    simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial (|x / 2| ^ 2)
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hexp.mul_left (|x / 2| ^ n))
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ) * (Nat.factorial (k + n) : ℝ))]
  have hfac : (1 : ℝ) ≤ (Nat.factorial (k + n) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + n)
  have hpow : |x / 2| ^ (2 * k + n) = |x / 2| ^ n * (|x / 2| ^ 2) ^ k := by
    rw [pow_add, pow_mul, mul_comm]
  rw [hpow, mul_div_assoc]
  gcongr
  exact le_mul_of_one_le_right (by positivity) hfac

/-- **Gaussian vs. Bessel obstruction:** for `0 < x ≤ 1`, the modified Bessel ratio strictly
violates the Gaussian fourth-power law (`I_2(x)/I_0(x) > (I_1(x)/I_0(x))^4`), proving that the
2D `U(1)` continuum Gaussian sector distribution is NOT a small-argument Bessel distribution. -/
theorem besselINat_ratio_gt_pow_four {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (besselINat 1 x / besselINat 0 x) ^ 4 < besselINat 2 x / besselINat 0 x := by
  have h0_ge_one : 1 ≤ besselINat 0 x := by
    unfold besselINat
    have h := (besselINat_summable 0 x).le_tsum 0 (fun k _ => by positivity)
    simpa using h
  have h0_pos : 0 < besselINat 0 x := by linarith
  have h2_lb : x ^ 2 / 8 ≤ besselINat 2 x := by
    unfold besselINat
    have h := (besselINat_summable 2 x).le_tsum 0 (fun k _ => by positivity)
    have hsimp : (x / 2) ^ (2 * 0 + 2) / ((Nat.factorial 0 : ℝ) * (Nat.factorial (0 + 2) : ℝ)) =
        x ^ 2 / 8 := by norm_num [Nat.factorial]; ring
    linarith
  have h1_47 : besselINat 1 x ≤ (4 / 7 : ℝ) * x := by
    have hfac_ge : ∀ k : ℕ, (2 : ℝ) ^ k ≤ (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have h1 : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
        have h2 : Nat.factorial (m + 2) = (m + 2) * Nat.factorial (m + 1) := Nat.factorial_succ (m + 1)
        rw [h1, h2]
        push_cast
        rw [pow_succ]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have h12 : (2 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by nlinarith
        have hpos : 0 ≤ (Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ) := by positivity
        have hprod : ((m : ℝ) + 1) * (Nat.factorial m : ℝ) * (((m : ℝ) + 2) * (Nat.factorial (m + 1) : ℝ)) =
            (((m : ℝ) + 1) * ((m : ℝ) + 2)) * ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) := by ring
        rw [hprod]
        nlinarith
    have h1_split := (besselINat_summable 1 x).tsum_eq_zero_add
    rw [besselINat, h1_split]
    have h0term : (x / 2) ^ (2 * 0 + 1) / ((Nat.factorial 0 : ℝ) * (Nat.factorial (0 + 1) : ℝ)) = x / 2 := by
      norm_num [Nat.factorial]
    rw [h0term]
    have htail_sum : Summable (fun m : ℕ => (x / 2) * (1 / 8 : ℝ) ^ (m + 1)) := by
      have h := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left ((x / 2) * (1 / 8 : ℝ))
      refine h.congr fun m => by ring
    have htail_le : ∑' m : ℕ, (x / 2) ^ (2 * (m + 1) + 1) /
          ((Nat.factorial (m + 1) : ℝ) * (Nat.factorial (m + 1 + 1) : ℝ)) ≤
        ∑' m : ℕ, (x / 2) * (1 / 8 : ℝ) ^ (m + 1) := by
      refine ((besselINat_summable 1 x).comp_injective Nat.succ_injective).tsum_le_tsum (fun m => ?_) htail_sum
      have hf := hfac_ge (m + 1)
      have hx2 : (x / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      have hpow : (x / 2) ^ (2 * (m + 1) + 1) = (x / 2) * ((x / 2) ^ 2) ^ (m + 1) := by
        rw [pow_add, pow_one, pow_mul, mul_comm]
      calc (x / 2) ^ (2 * (m + 1) + 1) /
            ((Nat.factorial (m + 1) : ℝ) * (Nat.factorial (m + 1 + 1) : ℝ))
          ≤ (x / 2) ^ (2 * (m + 1) + 1) / (2 : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hf
        _ = (x / 2) * (((x / 2) ^ 2) ^ (m + 1) / (2 : ℝ) ^ (m + 1)) := by rw [hpow, mul_div_assoc]
        _ ≤ (x / 2) * ((1 / 4 : ℝ) ^ (m + 1) / (2 : ℝ) ^ (m + 1)) := by
            gcongr
        _ = (x / 2) * (1 / 8 : ℝ) ^ (m + 1) := by
            rw [← div_pow]; norm_num
    have hgeom_val : ∑' m : ℕ, (x / 2) * (1 / 8 : ℝ) ^ (m + 1) = x / 14 := by
      have hrew : ∀ m : ℕ, (x / 2) * (1 / 8 : ℝ) ^ (m + 1) = (x / 16) * (1 / 8 : ℝ) ^ m := by
        intro m; rw [pow_succ]; ring
      simp_rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)]
      ring
    linarith
  have h1_nonneg : 0 ≤ besselINat 1 x := tsum_nonneg fun _ => by positivity
  rw [div_pow, div_lt_div_iff₀ (pow_pos h0_pos 4) h0_pos]
  have hpow4 : (besselINat 1 x) ^ 4 ≤ ((4 / 7 : ℝ) * x) ^ 4 :=
    pow_le_pow_left₀ h1_nonneg h1_47 4
  have hx2_le : x ^ 2 ≤ 1 := by nlinarith
  have hx4 : x ^ 4 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  have h0_pow3 : 1 ≤ (besselINat 0 x) ^ 3 := one_le_pow₀ h0_ge_one
  have h0_pow4 : (besselINat 0 x) ^ 4 = besselINat 0 x * (besselINat 0 x) ^ 3 := by ring
  have hstrict : ((4 / 7 : ℝ) * x) ^ 4 < x ^ 2 / 8 := by
    have : ((4 / 7 : ℝ) * x) ^ 4 = (256 / 2401 : ℝ) * x ^ 4 := by ring
    nlinarith [sq_pos_of_pos hx0]
  have hstep : (besselINat 1 x) ^ 4 < besselINat 2 x * (besselINat 0 x) ^ 3 := by
    nlinarith [hpow4, hstrict, h2_lb, h0_pow3]
  have hmul := mul_lt_mul_of_pos_right hstep h0_pos
  linarith

/-! ## Part 4: Non-Commutativity of Volume (`P → ∞`) and Sector-Cutoff (`N → ∞`) Limits -/

/-- Truncated partition sum over integer charges `q ∈ [-N, N]` in the Villain-shifted model. -/
def ZTrunc (P N : ℕ) (β θ : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ZVillainSector P β θ q

/-- Truncated first charge moment `∑_{q = -N}^{N} q · g̃_q(P, β) e^{i θ q}`. -/
def QNumTrunc (P N : ℕ) (β θ : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (q : ℂ) * ZVillainSector P β θ q

/-- Truncated normalized charge density `R_{P,N}(θ) = (1 / P) · QNumTrunc / ZTrunc`. -/
def RTrunc (P N : ℕ) (β θ : ℝ) : ℂ :=
  (1 / (P : ℂ)) * (QNumTrunc P N β θ / ZTrunc P N β θ)

/-- Full (`N = ∞`) normalized charge density `R_{P,∞}(θ)` in the Villain-shifted model. -/
def RFull (P : ℕ) (β θ : ℝ) : ℂ :=
  (1 / (P : ℂ)) * ((∑' q : ℤ, (q : ℂ) * ZVillainSector P β θ q) / (ZVillainPer P β θ : ℂ))

/-- Dirichlet kernel `D_N(θ) = ∑_{q = -N}^{N} e^{i θ q}`. -/
def dirichletKernel (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ))

/-- Helper: symmetric partial sums `∑_{q ∈ [-N, N]} f q` of a summable sequence on `ℤ` converge to `∑' q, f q`. -/
lemma tendsto_sum_Icc_of_summable {f : ℤ → ℂ} (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f q) atTop (𝓝 (∑' q : ℤ, f q)) := by
  have hhas : HasSum f (∑' q : ℤ, f q) := hf.hasSum
  change Tendsto (fun s : Finset ℤ => ∑ q ∈ s, f q) atTop (𝓝 (∑' q : ℤ, f q)) at hhas
  refine hhas.comp ?_
  rw [Filter.tendsto_atTop_atTop]
  intro s
  by_cases hs : s.Nonempty
  · let M : ℕ := s.sup (fun q : ℤ => q.natAbs)
    refine ⟨M, fun N hN q hq => ?_⟩
    rw [Finset.mem_Icc]
    have hle : q.natAbs ≤ M := Finset.le_sup (f := fun q : ℤ => q.natAbs) hq
    have hleN : q.natAbs ≤ N := le_trans hle hN
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    exact ⟨0, fun _ _ => Finset.empty_subset _⟩

theorem summable_ZVillainSector {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    Summable (fun q : ℤ => ZVillainSector P β θ q) := by
  refine Summable.of_norm ?_
  refine (summable_gVillainPer hP hβ).congr fun q => ?_
  unfold ZVillainSector
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gVillainPer_pos hP hβ q).le,
    show Complex.I * (θ : ℂ) * (q : ℂ) = ((θ * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem summable_mul_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun q : ℤ => |(q : ℝ)| * Real.exp (-c * (q : ℝ) ^ 2)) := by
  have h1 : Summable (fun q : ℤ => Real.exp (-(c / 2) * (q : ℝ) ^ 2)) :=
    summable_exp_neg_mul_int_sq (by positivity)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun q => ?_)
    (h1.mul_left (1 / Real.sqrt c))
  have hexp_le : |(q : ℝ)| * Real.sqrt c ≤ Real.exp ((c / 2) * (q : ℝ) ^ 2) := by
    have hquad : |(q : ℝ)| * Real.sqrt c ≤ (c / 2) * (q : ℝ) ^ 2 + 1 := by
      have hsq : 0 ≤ (|(q : ℝ)| * Real.sqrt c - 1) ^ 2 := sq_nonneg _
      have hsc : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
      nlinarith [sq_abs (q : ℝ)]
    exact le_trans hquad (Real.add_one_le_exp _)
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hstep : |(q : ℝ)| ≤ (1 / Real.sqrt c) * Real.exp ((c / 2) * (q : ℝ) ^ 2) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hsc_pos]
    exact hexp_le
  calc |(q : ℝ)| * Real.exp (-c * (q : ℝ) ^ 2)
      ≤ ((1 / Real.sqrt c) * Real.exp ((c / 2) * (q : ℝ) ^ 2)) * Real.exp (-c * (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
    _ = (1 / Real.sqrt c) * Real.exp (-(c / 2) * (q : ℝ) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem summable_q_mul_ZVillainSector {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    Summable (fun q : ℤ => (q : ℂ) * ZVillainSector P β θ q) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  refine Summable.of_norm ?_
  have hbase := (summable_mul_exp_neg_mul_int_sq (by positivity : 0 < 2 * Real.pi ^ 2 * β / (P : ℝ))).mul_left
    ((2 * Real.pi * β) ^ (-(((P : ℝ) - 1) / 2)) / Real.sqrt (P : ℝ))
  refine hbase.congr fun q => ?_
  unfold ZVillainSector gVillainPer
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)) (Real.exp_pos _).le),
    show Complex.I * (θ : ℂ) * (q : ℂ) = ((θ * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  ring

/-! ### Order 1: `N → ∞` first at fixed `P ≥ 1`, then `P → ∞` -/

theorem tendsto_ZTrunc_atTop_N {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    Tendsto (fun N : ℕ => ZTrunc P N β θ) atTop (𝓝 (ZVillainPer P β θ : ℂ)) := by
  rw [ZVillainPer_eq_tsum_gVillainPer hP hβ θ]
  exact tendsto_sum_Icc_of_summable (summable_ZVillainSector hP hβ θ)

theorem tendsto_RTrunc_atTop_N {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    Tendsto (fun N : ℕ => RTrunc P N β θ) atTop (𝓝 (RFull P β θ)) := by
  unfold RTrunc RFull
  have hnum := tendsto_sum_Icc_of_summable (summable_q_mul_ZVillainSector hP hβ θ)
  have hden := tendsto_ZTrunc_atTop_N hP hβ θ
  have hne : (ZVillainPer P β θ : ℂ) ≠ 0 := by
    exact_mod_cast (ZVillainPer_pos hP hβ θ).ne'
  exact (hnum.div hden hne).const_mul (1 / (P : ℂ))

/-- Exact dual-mode formula for `RFull P β θ` (`P ≥ 1, β > 0`), obtained by differentiating
the Poisson-summation identity `ZVillainPer_eq_tsum_gVillainPer` with respect to `θ`. -/
theorem RFull_eq_dual {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    RFull P β θ =
      (Complex.I / (2 * Real.pi * β : ℂ)) *
        ((∑' n : ℤ, (((θ / (2 * Real.pi) - (n : ℝ)) : ℝ) : ℂ) * ((villainMode β n θ) ^ P : ℂ)) /
          (ZVillainPer P β θ : ℂ)) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hPneC : (P : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
  -- Differentiate LHS `∑' q, ZVillainSector P β t q` at `t = θ`
  have hderiv_L : HasDerivAt (fun t : ℝ => (ZVillainPer P β t : ℂ))
      (∑' q : ℤ, Complex.I * (q : ℂ) * ZVillainSector P β θ q) θ := by
    have heq : (fun t : ℝ => (ZVillainPer P β t : ℂ)) =
        fun t => ∑' q : ℤ, ZVillainSector P β t q :=
      funext (ZVillainPer_eq_tsum_gVillainPer hP hβ)
    rw [heq]
    have hbd : ∀ q : ℤ, ∀ t : ℝ,
        ‖Complex.I * (q : ℂ) * ZVillainSector P β t q‖ ≤
          ((2 * Real.pi * β) ^ (-(((P : ℝ) - 1) / 2)) / Real.sqrt (P : ℝ)) *
            (|(q : ℝ)| * Real.exp (-(2 * Real.pi ^ 2 * β / (P : ℝ)) * (q : ℝ) ^ 2)) := by
      intro q t
      unfold ZVillainSector gVillainPer
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)) (Real.exp_pos _).le),
        show Complex.I * (t : ℂ) * (q : ℂ) = ((t * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact le_of_eq (by ring)
    have hsum_u : Summable (fun q : ℤ =>
        ((2 * Real.pi * β) ^ (-(((P : ℝ) - 1) / 2)) / Real.sqrt (P : ℝ)) *
          (|(q : ℝ)| * Real.exp (-(2 * Real.pi ^ 2 * β / (P : ℝ)) * (q : ℝ) ^ 2))) :=
      (summable_mul_exp_neg_mul_int_sq (by positivity)).mul_left _
    refine hasDerivAt_tsum
      (g := fun q t => ZVillainSector P β t q)
      (g' := fun q t => Complex.I * (q : ℂ) * ZVillainSector P β t q)
      (y₀ := θ) hsum_u
      (fun q t => ?_) hbd (summable_ZVillainSector hP hβ θ) θ
    unfold ZVillainSector
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) * (q : ℂ)) (Complex.I * (q : ℂ)) t := by
      have h2 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I |>.mul_const (q : ℂ)
      simpa using h2
    have h3 := (h1.cexp).const_mul (gVillainPer P β q : ℂ)
    convert h3 using 1
    ring
  -- Differentiate RHS `∑' n, (villainMode β n t)^P` at `t = θ` on `(θ - 1, θ + 1)`
  have hderiv_R : HasDerivAt (fun t : ℝ => (ZVillainPer P β t : ℂ))
      (∑' n : ℤ, (((P : ℝ) / (2 * Real.pi * β)) * ((n : ℝ) - θ / (2 * Real.pi)) *
        (villainMode β n θ) ^ P : ℝ) : ℂ) θ := by
    have hreal : HasDerivAt (fun t : ℝ => ZVillainPer P β t)
        (∑' n : ℤ, ((P : ℝ) / (2 * Real.pi * β)) * ((n : ℝ) - θ / (2 * Real.pi)) *
          (villainMode β n θ) ^ P) θ := by
      let R : ℝ := |θ| + 1
      let S : Set ℝ := Set.Ioo (θ - 1) (θ + 1)
      have hS_open : IsOpen S := isOpen_Ioo
      have hS_conn : IsPreconnected S := isPreconnected_Ioo
      have hθS : θ ∈ S := ⟨by linarith, by linarith⟩
      let aMax : ℝ := R / (2 * Real.pi)
      have hbd : ∀ n : ℤ, ∀ t ∈ S,
          ‖((P : ℝ) / (2 * Real.pi * β)) * ((n : ℝ) - t / (2 * Real.pi)) *
            (villainMode β n t) ^ P‖ ≤
          ((P : ℝ) / (2 * Real.pi * β)) * (1 / Real.sqrt (2 * Real.pi * β)) ^ P *
            Real.exp ((P : ℝ) / (2 * β) * aMax ^ 2) *
            ((|(n : ℝ)| + aMax) * Real.exp (-((P : ℝ) / (4 * β)) * (n : ℝ) ^ 2)) := by
        intro n t ht
        have ht_abs : |t| ≤ R := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2, neg_abs_le θ, le_abs_self θ]
        have ha_le : |t / (2 * Real.pi)| ≤ aMax := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          exact div_le_div_of_nonneg_right ht_abs (by positivity)
        have hdiff_le : |(n : ℝ) - t / (2 * Real.pi)| ≤ |(n : ℝ)| + aMax :=
          le_trans (abs_sub _ _) (by linarith)
        have hexp_le : (villainMode β n t) ^ P ≤
            (1 / Real.sqrt (2 * Real.pi * β)) ^ P *
              (Real.exp ((P : ℝ) / (2 * β) * aMax ^ 2) *
                Real.exp (-((P : ℝ) / (4 * β)) * (n : ℝ) ^ 2)) := by
          unfold villainMode
          rw [mul_pow, ← Real.exp_natCast_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsq : 0 ≤ ((n : ℝ) - 2 * (t / (2 * Real.pi))) ^ 2 := sq_nonneg _
          have ha2 : (t / (2 * Real.pi)) ^ 2 ≤ aMax ^ 2 := by
            nlinarith [sq_abs (t / (2 * Real.pi)), abs_nonneg (t / (2 * Real.pi)), ha_le]
          have hkey : ((n : ℝ) - t / (2 * Real.pi)) ^ 2 ≥ (n : ℝ) ^ 2 / 2 - aMax ^ 2 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ (P : ℝ) / (2 * β))
          have h4 : (P : ℝ) / (2 * β) * ((n : ℝ) ^ 2 / 2) = (P : ℝ) / (4 * β) * (n : ℝ) ^ 2 := by ring
          have h5 : (P : ℝ) * (-(1 / (2 * β)) * ((n : ℝ) - t / (2 * Real.pi)) ^ 2) =
              -((P : ℝ) / (2 * β) * ((n : ℝ) - t / (2 * Real.pi)) ^ 2) := by ring
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < (P : ℝ) / (2 * Real.pi * β)),
          abs_of_pos (pow_pos (villainMode_pos hβ n t) P)]
        calc ((P : ℝ) / (2 * Real.pi * β)) * |(n : ℝ) - t / (2 * Real.pi)| * (villainMode β n t) ^ P
            ≤ ((P : ℝ) / (2 * Real.pi * β)) * (|(n : ℝ)| + aMax) *
                ((1 / Real.sqrt (2 * Real.pi * β)) ^ P *
                  (Real.exp ((P : ℝ) / (2 * β) * aMax ^ 2) *
                    Real.exp (-((P : ℝ) / (4 * β)) * (n : ℝ) ^ 2))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
                hexp_le (pow_nonneg (villainMode_pos hβ n t).le P) (by positivity)
          _ = _ := by ring
      have hsum_u : Summable (fun n : ℤ =>
          ((P : ℝ) / (2 * Real.pi * β)) * (1 / Real.sqrt (2 * Real.pi * β)) ^ P *
            Real.exp ((P : ℝ) / (2 * β) * aMax ^ 2) *
            ((|(n : ℝ)| + aMax) * Real.exp (-((P : ℝ) / (4 * β)) * (n : ℝ) ^ 2))) := by
        have h1 := summable_mul_exp_neg_mul_int_sq (by positivity : 0 < (P : ℝ) / (4 * β))
        have h2 := (summable_exp_neg_mul_int_sq (by positivity : 0 < (P : ℝ) / (4 * β))).mul_left aMax
        have h3 : Summable (fun n : ℤ => (|(n : ℝ)| + aMax) * Real.exp (-((P : ℝ) / (4 * β)) * (n : ℝ) ^ 2)) := by
          refine (h1.add h2).congr fun n => by ring
        exact h3.mul_left _
      refine hasDerivAt_tsum_of_isPreconnected
        (g := fun n t => (villainMode β n t) ^ P)
        (g' := fun n t => ((P : ℝ) / (2 * Real.pi * β)) * ((n : ℝ) - t / (2 * Real.pi)) *
          (villainMode β n t) ^ P)
        hsum_u hS_open hS_conn (fun n t _ => ?_) hbd
        hθS (summable_villainMode_pow hP hβ θ) hθS
      have hrew_fn : (fun x : ℝ => (villainMode β n x) ^ P) =
          fun x => (1 / Real.sqrt (2 * Real.pi * β)) ^ P *
            Real.exp (-((P : ℝ) / (2 * β)) * ((n : ℝ) - x / (2 * Real.pi)) ^ 2) := by
        ext x; unfold villainMode; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
      rw [hrew_fn]
      have hlin : HasDerivAt (fun x : ℝ => (n : ℝ) - x / (2 * Real.pi)) (-(1 / (2 * Real.pi))) t := by
        simpa using ((hasDerivAt_id t).div_const (2 * Real.pi)).const_sub (n : ℝ)
      have hquad := (hlin.pow 2).const_mul (-((P : ℝ) / (2 * β)))
      have hexp := (hquad.exp).const_mul ((1 / Real.sqrt (2 * Real.pi * β)) ^ P)
      convert hexp using 1
      dsimp only [Pi.pow_apply]
      unfold villainMode
      rw [mul_pow, ← Real.exp_natCast_mul]
      norm_num
      field_simp [Real.pi_ne_zero, hβ.ne']
    simpa [Complex.ofReal_tsum] using hreal.ofReal_comp
  have huniq := hderiv_L.unique hderiv_R
  simp_rw [mul_assoc Complex.I] at huniq
  rw [tsum_mul_left] at huniq
  unfold RFull
  have hsum_q : (∑' q : ℤ, (q : ℂ) * ZVillainSector P β θ q) =
      (-Complex.I) * (∑' n : ℤ, ((((P : ℝ) / (2 * Real.pi * β)) * ((n : ℝ) - θ / (2 * Real.pi)) *
        (villainMode β n θ) ^ P : ℝ) : ℂ)) := by
    have hmul := congrArg ((-Complex.I) * ·) huniq
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at hmul
    exact hmul
  rw [hsum_q]
  have hpull : (-Complex.I) * (∑' n : ℤ, ((((P : ℝ) / (2 * Real.pi * β)) * ((n : ℝ) - θ / (2 * Real.pi)) *
        (villainMode β n θ) ^ P : ℝ) : ℂ)) =
      (Complex.I * ((P : ℂ) / (2 * Real.pi * β : ℂ))) *
        (∑' n : ℤ, (((θ / (2 * Real.pi) - (n : ℝ)) : ℝ) : ℂ) * ((villainMode β n θ) ^ P : ℂ)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext n; push_cast; ring
  rw [hpull]
  field_simp [hPneC, Real.pi_ne_zero, hβ.ne']

/-- At `θ = π`, exact parity cancellation gives `RFull P β π = 0` identically for all `P ≥ 1, β > 0`. -/
theorem RFull_at_pi (P : ℕ) (β : ℝ) :
    RFull P β Real.pi = 0 := by
  unfold RFull
  suffices hnum : (∑' q : ℤ, (q : ℂ) * ZVillainSector P β Real.pi q) = 0 by
    rw [hnum, zero_div, mul_zero]
  have hneg : ∀ q : ℤ, (q : ℂ) * ZVillainSector P β Real.pi q =
      -((-q : ℤ) : ℂ) * ZVillainSector P β Real.pi (-q) := by
    intro q
    unfold ZVillainSector
    rw [gVillainPer_even]
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ) * ((-q : ℤ) : ℂ)) =
        Complex.exp (Complex.I * (Real.pi : ℂ) * (q : ℂ)) := by
      have harg : Complex.I * (Real.pi : ℂ) * (q : ℂ) =
          Complex.I * (Real.pi : ℂ) * ((-q : ℤ) : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp]; push_cast; ring
  have hsym := Equiv.tsum_eq (Equiv.neg ℤ) (fun q : ℤ => (q : ℂ) * ZVillainSector P β Real.pi q)
  have hrew : (∑' q : ℤ, ((-q : ℤ) : ℂ) * ZVillainSector P β Real.pi (-q)) =
      -(∑' q : ℤ, (q : ℂ) * ZVillainSector P β Real.pi q) := by
    rw [← tsum_neg]
    congr 1; ext q
    have := hneg q
    linear_combination this
  -- `hsym` says `∑' q, (-q) * Z(-q) = ∑' q, q * Z(q)`
  have heq : -(∑' q : ℤ, (q : ℂ) * ZVillainSector P β Real.pi q) =
      ∑' q : ℤ, (q : ℂ) * ZVillainSector P β Real.pi q := by
    rw [← hrew]; exact hsym
  linear_combination (1 / 2 : ℂ) * heq.symm

/-- **Order-1 limit (`N → ∞` first, then `P → ∞`) of the charge density `RFull P β θ`**:
for `β > 0` and `θ ∈ (-π, π)`, `RFull P β θ → i θ / (4 π² β)` (strictly nonzero and
`θ`-dependent for `θ ≠ 0`). -/
theorem tendsto_RFull_atTop_P {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hlo : -Real.pi < θ) (hhi : θ < Real.pi) :
    Tendsto (fun P : ℕ => RFull P β θ) atTop (𝓝 (Complex.I * (θ : ℂ) / (4 * Real.pi ^ 2 * β : ℂ))) := by
  let a : ℝ := θ / (2 * Real.pi)
  have ha_abs : |a| < 1 / 2 := by
    dsimp only [a]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_lt_iff₀ (by positivity)]
    rw [abs_lt]; constructor <;> linarith
  let gap : ℝ := (1 - 2 * |a|) / (2 * β)
  have hgap : 0 < gap := div_pos (by linarith) (by positivity)
  -- For `n ≠ 0`, `((n - a)² - a²) / (2 β) ≥ |n| * gap`
  have hgap_bound : ∀ n : ℤ, n ≠ 0 →
      |(n : ℝ)| * gap ≤ (((n : ℝ) - a) ^ 2 - a ^ 2) / (2 * β) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have htri : ((n : ℝ) - a) ^ 2 - a ^ 2 ≥ |(n : ℝ)| * (1 - 2 * |a|) := by
      have h1 : (n : ℝ) ^ 2 - 2 * (n : ℝ) * a ≥ |(n : ℝ)| ^ 2 - 2 * |(n : ℝ)| * |a| := by
        have := le_abs_self ((n : ℝ) * a)
        rw [abs_mul] at this
        nlinarith [sq_abs (n : ℝ)]
      have h2 : |(n : ℝ)| ^ 2 ≥ |(n : ℝ)| := by nlinarith
      nlinarith
    dsimp only [gap]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right htri (by positivity)
  -- Ratio of mode `n` to mode `0`: `(villainMode β n θ / villainMode β 0 θ)^P = exp(-(P / (2 β)) ((n - a)² - a²))`
  let r : ℕ → ℤ → ℝ := fun P n => Real.exp (-((P : ℝ) / (2 * β)) * (((n : ℝ) - a) ^ 2 - a ^ 2))
  have hr_eq : ∀ P : ℕ, ∀ n : ℤ, (villainMode β n θ) ^ P = (villainMode β 0 θ) ^ P * r P n := by
    intro P n
    unfold villainMode
    dsimp only [r, a]
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
      mul_assoc ((1 / Real.sqrt (2 * Real.pi * β)) ^ P), ← Real.exp_add]
    congr 2; ring
  -- Bound the tail sums `∑'_{n ≠ 0} r P n → 0` and `∑'_{n ≠ 0} |n| * r P n → 0`
  have htail_0 : Tendsto (fun P : ℕ => ∑' n : ℤ, if n = 0 then (0 : ℝ) else r P n) atTop (𝓝 0) := by
    have hdom : ∀ P : ℕ, 1 ≤ P →
        0 ≤ (∑' n : ℤ, if n = 0 then (0 : ℝ) else r P n) ∧
        (∑' n : ℤ, if n = 0 then (0 : ℝ) else r P n) ≤
          2 * (Real.exp (-((P : ℝ) * gap)) / (1 - Real.exp (-gap))) := by
      intro P hP
      have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
      have hgeom_lt : Real.exp (-gap) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hle_n : ∀ n : ℤ, (if n = 0 then (0 : ℝ) else r P n) ≤
          if n = 0 then 0 else Real.exp (-((P : ℝ) * gap)) * (Real.exp (-gap)) ^ (n.natAbs - 1) := by
        intro n
        split_ifs with hn
        · exact le_rfl
        · have hbd := hgap_bound n hn
          have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have hn1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          dsimp only [r]
          apply Real.exp_le_exp.mpr
          have h1 : (P : ℝ) * (|(n : ℝ)| * gap) ≤ (P : ℝ) * (((n : ℝ) - a) ^ 2 - a ^ 2) / (2 * β) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left hbd hPpos.le
          have h2 : (P : ℝ) * gap + ((n.natAbs - 1 : ℕ) : ℝ) * gap ≤ (P : ℝ) * (|(n : ℝ)| * gap) := by
            rw [habs, Nat.cast_sub hn1, Nat.cast_one]
            have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
            have hna1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hn1
            have hmul_pos : 0 ≤ ((P : ℝ) - 1) * ((n.natAbs : ℝ) - 1) * gap := by
              exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hgap.le
            nlinarith
          have h3 : -((P : ℝ) / (2 * β)) * (((n : ℝ) - a) ^ 2 - a ^ 2) =
              -((P : ℝ) * (((n : ℝ) - a) ^ 2 - a ^ 2) / (2 * β)) := by ring
          linarith
      have hsum_dom : Summable (fun n : ℤ =>
          if n = 0 then (0 : ℝ) else Real.exp (-((P : ℝ) * gap)) * (Real.exp (-gap)) ^ (n.natAbs - 1)) := by
        rw [summable_int_iff_summable_nat_and_neg]
        have hpos_sum : Summable (fun k : ℕ =>
            if (k : ℤ) = 0 then (0 : ℝ) else Real.exp (-((P : ℝ) * gap)) * (Real.exp (-gap)) ^ (k - 1)) := by
          rw [← summable_nat_add_iff 1]
          refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt).mul_left
            (Real.exp (-((P : ℝ) * gap)))).congr fun k => ?_
          have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hk), Nat.add_sub_cancel]
        refine ⟨hpos_sum, ?_⟩
        refine hpos_sum.congr fun k => ?_
        simp
      have htsum_dom : (∑' n : ℤ, if n = 0 then (0 : ℝ) else
          Real.exp (-((P : ℝ) * gap)) * (Real.exp (-gap)) ^ (n.natAbs - 1)) =
          2 * (Real.exp (-((P : ℝ) * gap)) / (1 - Real.exp (-gap))) := by
        rw [tsum_int_split hsum_dom]
        simp only [ite_true, zero_add]
        have hpos_eval : (∑' k : ℕ, if ((k + 1 : ℕ) : ℤ) = 0 then (0 : ℝ) else
            Real.exp (-((P : ℝ) * gap)) * (Real.exp (-gap)) ^ (((k + 1 : ℕ) : ℤ).natAbs - 1)) =
            Real.exp (-((P : ℝ) * gap)) / (1 - Real.exp (-gap)) := by
          have hrew : ∀ k : ℕ, (if ((k + 1 : ℕ) : ℤ) = 0 then (0 : ℝ) else
              Real.exp (-((P : ℝ) * gap)) * (Real.exp (-gap)) ^ (((k + 1 : ℕ) : ℤ).natAbs - 1)) =
              Real.exp (-((P : ℝ) * gap)) * (Real.exp (-gap)) ^ k := by
            intro k
            have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
            have hna : (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hk), hna, Nat.add_sub_cancel]
          simp_rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt]
          ring
        have hneg_eval : (∑' k : ℕ, if (-((k + 1 : ℕ) : ℤ)) = 0 then (0 : ℝ) else
            Real.exp (-((P : ℝ) * gap)) * (Real.exp (-gap)) ^ ((-((k + 1 : ℕ) : ℤ)).natAbs - 1)) =
            Real.exp (-((P : ℝ) * gap)) / (1 - Real.exp (-gap)) := by
          have hrew : ∀ k : ℕ, (if (-((k + 1 : ℕ) : ℤ)) = 0 then (0 : ℝ) else
              Real.exp (-((P : ℝ) * gap)) * (Real.exp (-gap)) ^ ((-((k + 1 : ℕ) : ℤ)).natAbs - 1)) =
              Real.exp (-((P : ℝ) * gap)) * (Real.exp (-gap)) ^ k := by
            intro k
            have hk : -((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
            have hna : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hk), hna, Nat.add_sub_cancel]
          simp_rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt]
          ring
        rw [hpos_eval, hneg_eval]; ring
      have hsum_r : Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else r P n) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          hle_n hsum_dom
      refine ⟨tsum_nonneg fun n => by split_ifs <;> positivity, ?_⟩
      rw [← htsum_dom]
      exact hsum_r.tsum_le_tsum hle_n hsum_dom
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun P hP => (hdom P hP).1⟩)
      (eventually_atTop.mpr ⟨1, fun P hP => (hdom P hP).2⟩) ?_
    have hexp : Tendsto (fun P : ℕ => Real.exp (-((P : ℝ) * gap))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun P : ℕ => -((P : ℝ) * gap)) atTop atBot := by
        have h1 : Tendsto (fun P : ℕ => (P : ℝ) * gap) atTop atTop :=
          Tendsto.atTop_mul_const hgap tendsto_natCast_atTop_atTop
        exact tendsto_neg_atTop_atBot.comp h1
      exact Real.tendsto_exp_atBot.comp hlin
    simpa using (hexp.div_const (1 - Real.exp (-gap))).const_mul 2
  have htail_1 : Tendsto (fun P : ℕ => ∑' n : ℤ, if n = 0 then (0 : ℝ) else |(n : ℝ)| * r P n) atTop (𝓝 0) := by
    have hdom : ∀ P : ℕ, 1 ≤ P →
        0 ≤ (∑' n : ℤ, if n = 0 then (0 : ℝ) else |(n : ℝ)| * r P n) ∧
        (∑' n : ℤ, if n = 0 then (0 : ℝ) else |(n : ℝ)| * r P n) ≤
          2 * Real.exp (-((P : ℝ) * gap)) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (Real.exp (-gap)) ^ k) := by
      intro P hP
      have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
      have hgeom_lt : Real.exp (-gap) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hle_n : ∀ n : ℤ, (if n = 0 then (0 : ℝ) else |(n : ℝ)| * r P n) ≤
          if n = 0 then 0 else Real.exp (-((P : ℝ) * gap)) * ((n.natAbs : ℝ) * (Real.exp (-gap)) ^ (n.natAbs - 1)) := by
        intro n
        split_ifs with hn
        · exact le_rfl
        · have hbd := hgap_bound n hn
          have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have hn1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
          rw [habs]
          have hexp_le : r P n ≤ Real.exp (-((P : ℝ) * gap)) * (Real.exp (-gap)) ^ (n.natAbs - 1) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]
            dsimp only [r]
            apply Real.exp_le_exp.mpr
            have h1 : (P : ℝ) * (|(n : ℝ)| * gap) ≤ (P : ℝ) * (((n : ℝ) - a) ^ 2 - a ^ 2) / (2 * β) := by
              rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hbd hPpos.le
            have h2 : (P : ℝ) * gap + ((n.natAbs - 1 : ℕ) : ℝ) * gap ≤ (P : ℝ) * (|(n : ℝ)| * gap) := by
              rw [habs, Nat.cast_sub hn1, Nat.cast_one]
              have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
              have hna1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hn1
              have hmul_pos : 0 ≤ ((P : ℝ) - 1) * ((n.natAbs : ℝ) - 1) * gap := by
                exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hgap.le
              nlinarith
            have h3 : -((P : ℝ) / (2 * β)) * (((n : ℝ) - a) ^ 2 - a ^ 2) =
                -((P : ℝ) * (((n : ℝ) - a) ^ 2 - a ^ 2) / (2 * β)) := by ring
            linarith
          have := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ n.natAbs)
          linarith
      have hnat_k : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (Real.exp (-gap)) ^ k) := by
        have hnorm_lt : ‖Real.exp (-gap)‖ < 1 := by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hgeom_lt
        have h1 : Summable (fun k : ℕ => (k : ℝ) * (Real.exp (-gap)) ^ k) := by
          simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_lt
        have h0 := summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt
        refine (h1.add h0).congr fun k => by push_cast; ring
      have hsum_dom : Summable (fun n : ℤ =>
          if n = 0 then (0 : ℝ) else Real.exp (-((P : ℝ) * gap)) * ((n.natAbs : ℝ) * (Real.exp (-gap)) ^ (n.natAbs - 1))) := by
        rw [summable_int_iff_summable_nat_and_neg]
        have hpos_sum : Summable (fun k : ℕ =>
            if (k : ℤ) = 0 then (0 : ℝ) else Real.exp (-((P : ℝ) * gap)) * ((k : ℝ) * (Real.exp (-gap)) ^ (k - 1))) := by
          rw [← summable_nat_add_iff 1]
          refine (hnat_k.mul_left (Real.exp (-((P : ℝ) * gap)))).congr fun k => ?_
          have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hk), Nat.add_sub_cancel]
        refine ⟨hpos_sum, ?_⟩
        refine hpos_sum.congr fun k => by simp
      have htsum_dom : (∑' n : ℤ, if n = 0 then (0 : ℝ) else
          Real.exp (-((P : ℝ) * gap)) * ((n.natAbs : ℝ) * (Real.exp (-gap)) ^ (n.natAbs - 1))) =
          2 * Real.exp (-((P : ℝ) * gap)) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (Real.exp (-gap)) ^ k) := by
        rw [tsum_int_split hsum_dom]
        simp only [ite_true, zero_add]
        have h1 : (∑' k : ℕ, if ((k + 1 : ℕ) : ℤ) = 0 then (0 : ℝ) else
            Real.exp (-((P : ℝ) * gap)) * ((((k + 1 : ℕ) : ℤ).natAbs : ℝ) * (Real.exp (-gap)) ^ (((k + 1 : ℕ) : ℤ).natAbs - 1))) =
            Real.exp (-((P : ℝ) * gap)) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (Real.exp (-gap)) ^ k) := by
          rw [← tsum_mul_left]; rfl
        have h2 : (∑' k : ℕ, if (-((k + 1 : ℕ) : ℤ)) = 0 then (0 : ℝ) else
            Real.exp (-((P : ℝ) * gap)) * (((-((k + 1 : ℕ) : ℤ)).natAbs : ℝ) * (Real.exp (-gap)) ^ ((-((k + 1 : ℕ) : ℤ)).natAbs - 1))) =
            Real.exp (-((P : ℝ) * gap)) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (Real.exp (-gap)) ^ k) := by
          rw [← tsum_mul_left]; rfl
        rw [h1, h2]; ring
      have hsum_r : Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else |(n : ℝ)| * r P n) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          hle_n hsum_dom
      refine ⟨tsum_nonneg fun n => by split_ifs <;> positivity, ?_⟩
      rw [← htsum_dom]
      exact hsum_r.tsum_le_tsum hle_n hsum_dom
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun P hP => (hdom P hP).1⟩)
      (eventually_atTop.mpr ⟨1, fun P hP => (hdom P hP).2⟩) ?_
    have hexp : Tendsto (fun P : ℕ => Real.exp (-((P : ℝ) * gap))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun P : ℕ => (P : ℝ) * gap) atTop atTop :=
        Tendsto.atTop_mul_const hgap tendsto_natCast_atTop_atTop
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    have hlim := (hexp.const_mul 2).mul_const (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (Real.exp (-gap)) ^ k)
    have hzero : 2 * (0 : ℝ) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (Real.exp (-gap)) ^ k) = 0 := by ring
    rw [hzero] at hlim
    exact hlim
  -- Rewrite `RFull P β θ` using `RFull_eq_dual` and cancel `(villainMode β 0 θ)^P`
  have hrew : ∀ᶠ P : ℕ in atTop,
      RFull P β θ = (Complex.I / (2 * Real.pi * β : ℂ)) *
        (((a + ∑' n : ℤ, if n = 0 then (0 : ℝ) else (a - (n : ℝ)) * r P n : ℝ) : ℂ) /
          ((1 + ∑' n : ℤ, if n = 0 then (0 : ℝ) else r P n : ℝ) : ℂ)) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    rw [RFull_eq_dual hP hβ θ]
    congr 1
    have hc0 : (villainMode β 0 θ) ^ P ≠ 0 := (pow_pos (villainMode_pos hβ 0 θ) P).ne'
    have hden_eq : ZVillainPer P β θ = (villainMode β 0 θ) ^ P *
        (1 + ∑' n : ℤ, if n = 0 then (0 : ℝ) else r P n) := by
      unfold ZVillainPer
      have hsum_eq : (∑' n : ℤ, (villainMode β n θ) ^ P) =
          ∑' n : ℤ, (villainMode β 0 θ) ^ P * r P n := tsum_congr (hr_eq P)
      rw [hsum_eq, tsum_mul_left]
      congr 1
      have hsum_r : Summable (fun n : ℤ => r P n) := by
        have hs := (summable_villainMode_pow hP hβ θ).mul_left (((villainMode β 0 θ) ^ P)⁻¹)
        refine hs.congr fun n => ?_
        rw [hr_eq P n, inv_mul_cancel_left₀ hc0]
      have hsplit : (∑' n : ℤ, r P n) = r P 0 + ∑' n : ℤ, if n = 0 then (0 : ℝ) else r P n := by
        have hs_ne : Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else r P n) :=
          Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
            (fun n => by
              split_ifs
              · exact (Real.exp_pos _).le
              · exact le_rfl) hsum_r
        have h0 : Summable (fun n : ℤ => if n = 0 then r P 0 else (0 : ℝ)) :=
          summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp [Finset.mem_singleton.not.mp hn])
        have hadd := h0.tsum_add hs_ne
        rw [tsum_ite_eq] at hadd
        rw [← hadd]
        congr 1; ext n; split_ifs with hn <;> simp [hn]
      rw [hsplit]
      have hr0 : r P 0 = 1 := by dsimp only [r]; simp
      rw [hr0]
    have hnum_eq : (∑' n : ℤ, (((θ / (2 * Real.pi) - (n : ℝ)) : ℝ) : ℂ) * ((villainMode β n θ) ^ P : ℂ)) =
        (((villainMode β 0 θ) ^ P : ℝ) : ℂ) *
          ((a + ∑' n : ℤ, if n = 0 then (0 : ℝ) else (a - (n : ℝ)) * r P n : ℝ) : ℂ) := by
      have hrew_c : ∀ n : ℤ,
          (((θ / (2 * Real.pi) - (n : ℝ)) : ℝ) : ℂ) * ((villainMode β n θ) ^ P : ℂ) =
            (((villainMode β 0 θ) ^ P : ℝ) : ℂ) * (((a - (n : ℝ)) * r P n : ℝ) : ℂ) := by
        intro n
        rw [← Complex.ofReal_pow, hr_eq P n]
        dsimp only [a]; push_cast; ring
      simp_rw [hrew_c, tsum_mul_left, ← Complex.ofReal_tsum]
      congr 1
      have hsum_ar : Summable (fun n : ℤ => (a - (n : ℝ)) * r P n) := by
        have h1 : Summable (fun n : ℤ => r P n) := by
          have hs := (summable_villainMode_pow hP hβ θ).mul_left (((villainMode β 0 θ) ^ P)⁻¹)
          refine hs.congr fun n => by rw [hr_eq P n, inv_mul_cancel_left₀ hc0]
        have h2 : Summable (fun n : ℤ => |(n : ℝ)| * r P n) := by
          have hgap_s : Summable (fun n : ℤ => |(n : ℝ)| * Real.exp (-((P : ℝ) / (4 * β)) * (n : ℝ) ^ 2)) :=
            summable_mul_exp_neg_mul_int_sq (by positivity)
          have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
          refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
            (fun n => ?_) (hgap_s.mul_left (Real.exp ((P : ℝ) / (2 * β) * (2 * a ^ 2))))
          dsimp only [r]
          rw [mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
          have hkey : ((n : ℝ) - a) ^ 2 - a ^ 2 ≥ (n : ℝ) ^ 2 / 2 - 2 * a ^ 2 := by
            nlinarith [sq_nonneg ((n : ℝ) - 2 * a)]
          have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ (P : ℝ) / (2 * β))
          have h4 : (P : ℝ) / (2 * β) * ((n : ℝ) ^ 2 / 2) = (P : ℝ) / (4 * β) * (n : ℝ) ^ 2 := by ring
          linarith
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ((h1.mul_left |a|).add h2)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have htri : |a - (n : ℝ)| ≤ |a| + |(n : ℝ)| := abs_sub _ _
        nlinarith [Real.exp_pos (-((P : ℝ) / (2 * β)) * (((n : ℝ) - a) ^ 2 - a ^ 2))]
      have hsplit : (∑' n : ℤ, (a - (n : ℝ)) * r P n) =
          (a - (0 : ℝ)) * r P 0 + ∑' n : ℤ, if n = 0 then (0 : ℝ) else (a - (n : ℝ)) * r P n := by
        have hs_ne : Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else (a - (n : ℝ)) * r P n) := by
          refine Summable.of_norm ?_
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_ar.norm
          split_ifs
          · rw [norm_zero]; exact norm_nonneg _
          · exact le_rfl
        have h0 : Summable (fun n : ℤ => if n = 0 then (a - (0 : ℝ)) * r P 0 else (0 : ℝ)) :=
          summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp [Finset.mem_singleton.not.mp hn])
        have hadd := h0.tsum_add hs_ne
        rw [tsum_ite_eq] at hadd
        rw [← hadd]
        congr 1; ext n; split_ifs with hn <;> simp [hn]
      have hr0 : r P 0 = 1 := by dsimp only [r]; simp
      rw [hsplit, hr0, sub_zero, mul_one]
    rw [hnum_eq, hden_eq, Complex.ofReal_mul]
    have hc0C : (((villainMode β 0 θ) ^ P : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc0
    rw [mul_div_mul_left _ _ hc0C]
  rw [tendsto_congr' hrew]
  -- Show the numerator tail `∑'_{n ≠ 0} (a - n) * r P n → 0`
  have hnum_tail : Tendsto (fun P : ℕ => ∑' n : ℤ, if n = 0 then (0 : ℝ) else (a - (n : ℝ)) * r P n)
      atTop (𝓝 0) := by
    have hnorm_le : ∀ P : ℕ, 1 ≤ P →
        ‖∑' n : ℤ, if n = 0 then (0 : ℝ) else (a - (n : ℝ)) * r P n‖ ≤
          |a| * (∑' n : ℤ, if n = 0 then (0 : ℝ) else r P n) +
            (∑' n : ℤ, if n = 0 then (0 : ℝ) else |(n : ℝ)| * r P n) := by
      intro P hP
      have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
      have hs0 : Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else r P n) := by
        have hc0 : (villainMode β 0 θ) ^ P ≠ 0 := (pow_pos (villainMode_pos hβ 0 θ) P).ne'
        have hs := (summable_villainMode_pow hP hβ θ).mul_left (((villainMode β 0 θ) ^ P)⁻¹)
        have hsr : Summable (fun n : ℤ => r P n) := hs.congr fun n => by rw [hr_eq P n, inv_mul_cancel_left₀ hc0]
        refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) hsr
        split_ifs
        · exact (Real.exp_pos _).le
        · exact le_rfl
      have hs1 : Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else |(n : ℝ)| * r P n) := by
        have hgap_s := summable_mul_exp_neg_mul_int_sq (by positivity : 0 < (P : ℝ) / (4 * β))
        refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => ?_) (hgap_s.mul_left (Real.exp ((P : ℝ) / (2 * β) * (2 * a ^ 2))))
        split_ifs
        · positivity
        · dsimp only [r]
          rw [mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
          have hkey : ((n : ℝ) - a) ^ 2 - a ^ 2 ≥ (n : ℝ) ^ 2 / 2 - 2 * a ^ 2 := by
            nlinarith [sq_nonneg ((n : ℝ) - 2 * a)]
          have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ (P : ℝ) / (2 * β))
          have h4 : (P : ℝ) / (2 * β) * ((n : ℝ) ^ 2 / 2) = (P : ℝ) / (4 * β) * (n : ℝ) ^ 2 := by ring
          linarith
      have hterm : ∀ n : ℤ, ‖if n = 0 then (0 : ℝ) else (a - (n : ℝ)) * r P n‖ ≤
          |a| * (if n = 0 then (0 : ℝ) else r P n) + (if n = 0 then (0 : ℝ) else |(n : ℝ)| * r P n) := by
        intro n
        split_ifs
        · simp
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          nlinarith [abs_sub a (n : ℝ), Real.exp_pos (-((P : ℝ) / (2 * β)) * (((n : ℝ) - a) ^ 2 - a ^ 2))]
      have hs_norm : Summable (fun n : ℤ => ‖if n = 0 then (0 : ℝ) else (a - (n : ℝ)) * r P n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm ((hs0.mul_left |a|).add hs1)
      calc ‖∑' n : ℤ, if n = 0 then (0 : ℝ) else (a - (n : ℝ)) * r P n‖
          ≤ ∑' n : ℤ, ‖if n = 0 then (0 : ℝ) else (a - (n : ℝ)) * r P n‖ :=
            norm_tsum_le_tsum_norm hs_norm
        _ ≤ ∑' n : ℤ, (|a| * (if n = 0 then (0 : ℝ) else r P n) +
              (if n = 0 then (0 : ℝ) else |(n : ℝ)| * r P n)) :=
            hs_norm.tsum_le_tsum hterm ((hs0.mul_left |a|).add hs1)
        _ = |a| * (∑' n : ℤ, if n = 0 then (0 : ℝ) else r P n) +
              (∑' n : ℤ, if n = 0 then (0 : ℝ) else |(n : ℝ)| * r P n) := by
            rw [(hs0.mul_left |a|).tsum_add hs1, tsum_mul_left]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_atTop.mpr ⟨1, hnorm_le⟩) ?_
    simpa using (htail_0.const_mul |a|).add htail_1
  have hlim_num : Tendsto (fun P : ℕ =>
      ((a + ∑' n : ℤ, if n = 0 then (0 : ℝ) else (a - (n : ℝ)) * r P n : ℝ) : ℂ)) atTop (𝓝 (a : ℂ)) := by
    have hR : Tendsto (fun P : ℕ => a + ∑' n : ℤ, if n = 0 then (0 : ℝ) else (a - (n : ℝ)) * r P n)
        atTop (𝓝 a) := by simpa using tendsto_const_nhds.add hnum_tail
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hR
  have hlim_den : Tendsto (fun P : ℕ =>
      ((1 + ∑' n : ℤ, if n = 0 then (0 : ℝ) else r P n : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have hR : Tendsto (fun P : ℕ => 1 + ∑' n : ℤ, if n = 0 then (0 : ℝ) else r P n)
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.add htail_0
    have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hR
    simpa [Function.comp_def] using hC
  have hlim := (hlim_num.div hlim_den one_ne_zero).const_mul (Complex.I / (2 * Real.pi * β : ℂ))
  convert hlim using 1
  dsimp only [a]
  push_cast
  field_simp [Real.pi_ne_zero, hβ.ne']
  ring

/-- **Order-1 thermodynamic free-energy density** in the Villain-shifted model (`β > 0`):
for `θ ∈ (-π, π)`, `-(1/P) log Z̃_P(β, θ) → (1/2) log(2 π β) + θ² / (8 π² β)` (quadratic in `θ`,
not `-κ cos θ`). -/
theorem tendsto_freeEnergy_order1 {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hlo : -Real.pi < θ) (hhi : θ < Real.pi) :
    Tendsto (fun P : ℕ => -(1 / (P : ℝ)) * Real.log (ZVillainPer P β θ)) atTop
      (𝓝 ((1 / 2) * Real.log (2 * Real.pi * β) + θ ^ 2 / (8 * Real.pi ^ 2 * β))) := by
  let a : ℝ := θ / (2 * Real.pi)
  have ha_abs : |a| < 1 / 2 := by
    dsimp only [a]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_lt_iff₀ (by positivity)]
    rw [abs_lt]; constructor <;> linarith
  have h0_le : ∀ P : ℕ, 1 ≤ P → (villainMode β 0 θ) ^ P ≤ ZVillainPer P β θ := fun P hP =>
    (summable_villainMode_pow hP hβ θ).le_tsum 0 (fun n _ => pow_nonneg (villainMode_pos hβ n θ).le P)
  have hupper : ∀ P : ℕ, 1 ≤ P →
      ZVillainPer P β θ ≤ (villainMode β 0 θ) ^ P * (1 + 2 / (1 - Real.exp (-((1 - 2 * |a|) / (2 * β))))) := by
    intro P hP
    let gap : ℝ := (1 - 2 * |a|) / (2 * β)
    have hgap : 0 < gap := div_pos (by linarith) (by positivity)
    have hgeom_lt : Real.exp (-gap) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    unfold ZVillainPer
    have hle_n : ∀ n : ℤ, (villainMode β n θ) ^ P ≤
        (villainMode β 0 θ) ^ P * (if n = 0 then (1 : ℝ) else (Real.exp (-gap)) ^ (n.natAbs - 1)) := by
      intro n
      split_ifs with hn
      · subst hn; simp
      · unfold villainMode
        rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
          mul_assoc ((1 / Real.sqrt (2 * Real.pi * β)) ^ P), ← Real.exp_natCast_mul, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hn1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
        have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have htri : ((n : ℝ) - a) ^ 2 - a ^ 2 ≥ |(n : ℝ)| * (1 - 2 * |a|) := by
          have h1 : (n : ℝ) ^ 2 - 2 * (n : ℝ) * a ≥ |(n : ℝ)| ^ 2 - 2 * |(n : ℝ)| * |a| := by
            have := le_abs_self ((n : ℝ) * a); rw [abs_mul] at this; nlinarith [sq_abs (n : ℝ)]
          have h2 : |(n : ℝ)| ^ 2 ≥ |(n : ℝ)| := by rw [habs]; nlinarith
          nlinarith
        have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
        have hsub : ((n.natAbs - 1 : ℕ) : ℝ) ≤ |(n : ℝ)| := by
          rw [habs, Nat.cast_sub (Int.natAbs_pos.mpr hn), Nat.cast_one]; linarith
        have hkey : ((n.natAbs - 1 : ℕ) : ℝ) * gap ≤ (P : ℝ) * ((((n : ℝ) - a) ^ 2 - a ^ 2) / (2 * β)) := by
          have h1 : ((n.natAbs - 1 : ℕ) : ℝ) * gap ≤ |(n : ℝ)| * gap :=
            mul_le_mul_of_nonneg_right hsub hgap.le
          have h2 : |(n : ℝ)| * gap ≤ (((n : ℝ) - a) ^ 2 - a ^ 2) / (2 * β) := by
            dsimp only [gap]; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right htri (by positivity)
          have h3 : (((n : ℝ) - a) ^ 2 - a ^ 2) / (2 * β) ≤
              (P : ℝ) * ((((n : ℝ) - a) ^ 2 - a ^ 2) / (2 * β)) :=
            le_mul_of_one_le_left (le_trans (mul_nonneg (abs_nonneg _) hgap.le) h2) hP1
          linarith
        dsimp only [a] at hkey
        have hrew_exp : (P : ℝ) * (-(1 / (2 * β)) * ((n : ℝ) - θ / (2 * Real.pi)) ^ 2) -
            (P : ℝ) * (-(1 / (2 * β)) * (((0 : ℤ) : ℝ) - θ / (2 * Real.pi)) ^ 2) =
            -((P : ℝ) * ((((n : ℝ) - θ / (2 * Real.pi)) ^ 2 - (θ / (2 * Real.pi)) ^ 2) / (2 * β))) := by
          push_cast; ring
        linarith
    have hsum_dom : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else (Real.exp (-gap)) ^ (n.natAbs - 1)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hpos : Summable (fun k : ℕ => if (k : ℤ) = 0 then (1 : ℝ) else (Real.exp (-gap)) ^ (k - 1)) := by
        rw [← summable_nat_add_iff 1]
        refine (summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt).congr fun k => ?_
        have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hk), Nat.add_sub_cancel]
      exact ⟨hpos, hpos.congr fun k => by simp⟩
    have htsum_dom : (∑' n : ℤ, if n = 0 then (1 : ℝ) else (Real.exp (-gap)) ^ (n.natAbs - 1)) =
        1 + 2 / (1 - Real.exp (-gap)) := by
      rw [tsum_int_split hsum_dom]
      simp only [ite_true]
      have h1 : (∑' k : ℕ, if ((k + 1 : ℕ) : ℤ) = 0 then (1 : ℝ) else (Real.exp (-gap)) ^ (((k + 1 : ℕ) : ℤ).natAbs - 1)) =
          1 / (1 - Real.exp (-gap)) := by
        have hrew : ∀ k : ℕ, (if ((k + 1 : ℕ) : ℤ) = 0 then (1 : ℝ) else (Real.exp (-gap)) ^ (((k + 1 : ℕ) : ℤ).natAbs - 1)) =
            (Real.exp (-gap)) ^ k := fun k => by
          have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          have hna : (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hk), hna, Nat.add_sub_cancel]
        simp_rw [hrew, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt, one_div]
      have h2 : (∑' k : ℕ, if (-((k + 1 : ℕ) : ℤ)) = 0 then (1 : ℝ) else (Real.exp (-gap)) ^ ((-((k + 1 : ℕ) : ℤ)).natAbs - 1)) =
          1 / (1 - Real.exp (-gap)) := by
        have hrew : ∀ k : ℕ, (if (-((k + 1 : ℕ) : ℤ)) = 0 then (1 : ℝ) else (Real.exp (-gap)) ^ ((-((k + 1 : ℕ) : ℤ)).natAbs - 1)) =
            (Real.exp (-gap)) ^ k := fun k => by
          have hk : -((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          have hna : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hk), hna, Nat.add_sub_cancel]
        simp_rw [hrew, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt, one_div]
      rw [h1, h2]; ring
    rw [← htsum_dom, ← tsum_mul_left]
    exact (summable_villainMode_pow hP hβ θ).tsum_le_tsum hle_n (hsum_dom.mul_left _)
  let L : ℝ := (1 / 2) * Real.log (2 * Real.pi * β) + θ ^ 2 / (8 * Real.pi ^ 2 * β)
  have hlog0 : ∀ P : ℕ, 1 ≤ P → -(1 / (P : ℝ)) * Real.log ((villainMode β 0 θ) ^ P) = L := by
    intro P hP
    have hPne : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
    rw [Real.log_pow]
    unfold villainMode
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div one_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne', Real.log_one, zero_sub,
      Real.log_sqrt (by positivity)]
    dsimp only [L]
    field_simp [hPne, Real.pi_ne_zero, hβ.ne']
    ring
  let C : ℝ := 1 + 2 / (1 - Real.exp (-((1 - 2 * |a|) / (2 * β))))
  have hC : 0 < C := by
    have hpos_gap : 0 < (1 - 2 * |a|) / (2 * β) := div_pos (by linarith) (by positivity)
    have hlt : Real.exp (-((1 - 2 * |a|) / (2 * β))) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    dsimp only [C]; positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun P : ℕ => L - (1 / (P : ℝ)) * Real.log C)
    (h := fun _ : ℕ => L) ?_ tendsto_const_nhds ?_ ?_
  · have h0 : Tendsto (fun P : ℕ => (1 / (P : ℝ)) * Real.log C) atTop (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).mul_const (Real.log C)
      simpa using h1
    simpa [L] using (tendsto_const_nhds (x := L)).sub h0
  · filter_upwards [eventually_ge_atTop 1] with P hP
    have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    have hlog_le := Real.log_le_log (ZVillainPer_pos hP hβ θ) (hupper P hP)
    rw [Real.log_mul (pow_pos (villainMode_pos hβ 0 θ) P).ne' hC.ne'] at hlog_le
    have hpos : 0 ≤ 1 / (P : ℝ) := by positivity
    have hneg : -(1 / (P : ℝ)) ≤ 0 := by linarith
    have h1 := mul_le_mul_of_nonpos_left hlog_le hneg
    have h2 := hlog0 P hP
    linarith
  · filter_upwards [eventually_ge_atTop 1] with P hP
    have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    have hlog_le := Real.log_le_log (pow_pos (villainMode_pos hβ 0 θ) P) (h0_le P hP)
    have hpos : 0 ≤ 1 / (P : ℝ) := by positivity
    have hneg : -(1 / (P : ℝ)) ≤ 0 := by linarith
    have h1 := mul_le_mul_of_nonpos_left hlog_le hneg
    have h2 := hlog0 P hP
    linarith

/-- At `θ = π` (the cusp / first-order transition point), the Order-1 free-energy density
converges to `(1/2) log(2 π β) + 1 / (8 β)` (`β > 0`). -/
theorem tendsto_freeEnergy_order1_pi {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun P : ℕ => -(1 / (P : ℝ)) * Real.log (ZVillainPer P β Real.pi)) atTop
      (𝓝 ((1 / 2) * Real.log (2 * Real.pi * β) + 1 / (8 * β))) := by
  have hpi2 : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  have h0_le : ∀ P : ℕ, 1 ≤ P → (villainMode β 0 Real.pi) ^ P ≤ ZVillainPer P β Real.pi := fun P hP =>
    (summable_villainMode_pow hP hβ Real.pi).le_tsum 0 (fun n _ => pow_nonneg (villainMode_pos hβ n Real.pi).le P)
  have hupper : ∀ P : ℕ, 1 ≤ P →
      ZVillainPer P β Real.pi ≤ (villainMode β 0 Real.pi) ^ P * (2 / (1 - Real.exp (-(1 / (2 * β))))) := by
    intro P hP
    have hpos_b : 0 < 1 / (2 * β) := by positivity
    have hgeom_lt : Real.exp (-(1 / (2 * β))) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    let r : ℝ := Real.exp (-(1 / (2 * β)))
    let dom : ℤ → ℝ := fun n => if 1 ≤ n then r ^ (n - 1).toNat else r ^ (-n).toNat
    have hdom_sum : Summable dom := by
      have hpos : Summable (fun k : ℕ => dom (k + 1 : ℤ)) := by
        have hrew : ∀ k : ℕ, dom (k + 1 : ℤ) = r ^ k := by
          intro k; dsimp only [dom]
          have hk : (1 : ℤ) ≤ (k : ℤ) + 1 := by omega
          have ht : ((k : ℤ) + 1 - 1).toNat = k := by omega
          rw [ite_eq_left_iff.mpr (fun h => absurd hk h), ht]
        simp_rw [hrew]
        exact summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt
      have hneg : Summable (fun k : ℕ => dom (-(k : ℤ))) := by
        have hrew : ∀ k : ℕ, dom (-(k : ℤ)) = r ^ k := by
          intro k; dsimp only [dom]
          have hk : ¬ ((1 : ℤ) ≤ -(k : ℤ)) := by omega
          have ht : (-(-(k : ℤ))).toNat = k := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ht]
        simp_rw [hrew]
        exact summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨?_, hneg⟩
      rw [← summable_nat_add_iff 1]
      exact hpos
    have hdom_val : (∑' n : ℤ, dom n) = 2 / (1 - r) := by
      rw [tsum_int_split hdom_sum]
      have h0 : dom 0 = 1 := by dsimp only [dom]; simp
      have h1 : (∑' k : ℕ, dom ((k + 1 : ℕ) : ℤ)) = 1 / (1 - r) := by
        have hrew : ∀ k : ℕ, dom ((k + 1 : ℕ) : ℤ) = r ^ k := by
          intro k; dsimp only [dom]
          have hk : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
          have ht : (((k + 1 : ℕ) : ℤ) - 1).toNat = k := by omega
          rw [ite_eq_left_iff.mpr (fun h => absurd hk h), ht]
        simp_rw [hrew]
        rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt, ← one_div]
      have h2 : (∑' k : ℕ, dom (-((k + 1 : ℕ) : ℤ))) = r / (1 - r) := by
        have hrew : ∀ k : ℕ, dom (-((k + 1 : ℕ) : ℤ)) = r * r ^ k := by
          intro k; dsimp only [dom]
          have hk : ¬ ((1 : ℤ) ≤ -((k + 1 : ℕ) : ℤ)) := by omega
          have ht : (-(-((k + 1 : ℕ) : ℤ))).toNat = k + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ht, pow_succ, mul_comm]
        simp_rw [hrew]
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt]
        ring
      rw [h0, h1, h2]
      have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hgeom_lt.ne'
      field_simp [hne]; ring
    have hle_n : ∀ n : ℤ, (villainMode β n Real.pi) ^ P ≤ (villainMode β 0 Real.pi) ^ P * dom n := by
      intro n
      unfold villainMode
      rw [hpi2, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
        mul_assoc ((1 / Real.sqrt (2 * Real.pi * β)) ^ P)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp only [dom, r]
      have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
      split_ifs with hn
      · rw [← Real.exp_natCast_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hk_eq : ((n - 1).toNat : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ n - 1)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hquad : (n : ℝ) - 1 ≤ ((n : ℝ) - 1 / 2) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2 := by nlinarith
        have hdiv : ((n : ℝ) - 1) / (2 * β) ≤ (P : ℝ) * ((((n : ℝ) - 1 / 2) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2) / (2 * β)) := by
          have h1 : ((n : ℝ) - 1) / (2 * β) ≤ (((n : ℝ) - 1 / 2) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2) / (2 * β) :=
            div_le_div_of_nonneg_right hquad (by positivity)
          have h2 : 0 ≤ (((n : ℝ) - 1 / 2) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2) / (2 * β) := by
            apply div_nonneg (by nlinarith) (by positivity)
          exact le_trans h1 (le_mul_of_one_le_left h2 hP1)
        rw [hk_eq]
        have hrew : (P : ℝ) * (-(1 / (2 * β)) * ((n : ℝ) - 1 / 2) ^ 2) -
            (P : ℝ) * (-(1 / (2 * β)) * (((0 : ℤ) : ℝ) - 1 / 2) ^ 2) =
            -((P : ℝ) * ((((n : ℝ) - 1 / 2) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2) / (2 * β))) := by
          push_cast; ring
        have hrew2 : ((n : ℝ) - 1) * -(1 / (2 * β)) = -(((n : ℝ) - 1) / (2 * β)) := by ring
        linarith
      · rw [← Real.exp_natCast_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hk_eq : ((-n).toNat : ℝ) = -(n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -n)
        have hn0 : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
        have hquad : -(n : ℝ) ≤ ((n : ℝ) - 1 / 2) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2 := by nlinarith
        have hdiv : (-(n : ℝ)) / (2 * β) ≤ (P : ℝ) * ((((n : ℝ) - 1 / 2) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2) / (2 * β)) := by
          have h1 : (-(n : ℝ)) / (2 * β) ≤ (((n : ℝ) - 1 / 2) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2) / (2 * β) :=
            div_le_div_of_nonneg_right hquad (by positivity)
          have h2 : 0 ≤ (((n : ℝ) - 1 / 2) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2) / (2 * β) := by
            apply div_nonneg (by nlinarith) (by positivity)
          exact le_trans h1 (le_mul_of_one_le_left h2 hP1)
        rw [hk_eq]
        have hrew : (P : ℝ) * (-(1 / (2 * β)) * ((n : ℝ) - 1 / 2) ^ 2) -
            (P : ℝ) * (-(1 / (2 * β)) * (((0 : ℤ) : ℝ) - 1 / 2) ^ 2) =
            -((P : ℝ) * ((((n : ℝ) - 1 / 2) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2) / (2 * β))) := by
          push_cast; ring
        have hrew2 : -(n : ℝ) * -(1 / (2 * β)) = -((-(n : ℝ)) / (2 * β)) := by ring
        linarith
    unfold ZVillainPer
    rw [← hdom_val, ← tsum_mul_left]
    exact (summable_villainMode_pow hP hβ Real.pi).tsum_le_tsum hle_n (hdom_sum.mul_left _)
  let L : ℝ := (1 / 2) * Real.log (2 * Real.pi * β) + 1 / (8 * β)
  have hlog0 : ∀ P : ℕ, 1 ≤ P → -(1 / (P : ℝ)) * Real.log ((villainMode β 0 Real.pi) ^ P) = L := by
    intro P hP
    have hPne : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
    rw [Real.log_pow]
    unfold villainMode
    rw [hpi2, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div one_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne', Real.log_one, zero_sub,
      Real.log_sqrt (by positivity)]
    dsimp only [L]
    field_simp [hPne, Real.pi_ne_zero, hβ.ne']
    ring
  let C : ℝ := 2 / (1 - Real.exp (-(1 / (2 * β))))
  have hC : 0 < C := by
    have hpos_b : 0 < 1 / (2 * β) := by positivity
    have hlt : Real.exp (-(1 / (2 * β))) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    dsimp only [C]; positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun P : ℕ => L - (1 / (P : ℝ)) * Real.log C)
    (h := fun _ : ℕ => L) ?_ tendsto_const_nhds ?_ ?_
  · have h0 : Tendsto (fun P : ℕ => (1 / (P : ℝ)) * Real.log C) atTop (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).mul_const (Real.log C)
      simpa using h1
    simpa [L] using (tendsto_const_nhds (x := L)).sub h0
  · filter_upwards [eventually_ge_atTop 1] with P hP
    have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    have hlog_le := Real.log_le_log (ZVillainPer_pos hP hβ Real.pi) (hupper P hP)
    rw [Real.log_mul (pow_pos (villainMode_pos hβ 0 Real.pi) P).ne' hC.ne'] at hlog_le
    have hpos : 0 ≤ 1 / (P : ℝ) := by positivity
    have hneg : -(1 / (P : ℝ)) ≤ 0 := by linarith
    have h1 := mul_le_mul_of_nonpos_left hlog_le hneg
    have h2 := hlog0 P hP
    linarith
  · filter_upwards [eventually_ge_atTop 1] with P hP
    have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    have hlog_le := Real.log_le_log (pow_pos (villainMode_pos hβ 0 Real.pi) P) (h0_le P hP)
    have hpos : 0 ≤ 1 / (P : ℝ) := by positivity
    have hneg : -(1 / (P : ℝ)) ≤ 0 := by linarith
    have h1 := mul_le_mul_of_nonpos_left hlog_le hneg
    have h2 := hlog0 P hP
    linarith

/-! ### Order 2: `P → ∞` first at fixed `N : ℕ`, then `N → ∞` -/

/-- For every fixed `β > 0` and `q : ℤ`, `g̃_q(P, β) / g̃_0(P, β) → 1` as `P → ∞`. -/
theorem tendsto_gVillainPer_ratio_one {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    Tendsto (fun P : ℕ => gVillainPer P β q / gVillainPer P β 0) atTop (𝓝 1) := by
  have hrew : ∀ᶠ P : ℕ in atTop,
      gVillainPer P β q / gVillainPer P β 0 =
        Real.exp (-(2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2) / (P : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    rw [gVillainPer_ratio_eq_gaussian hP hβ q]
    congr 1; field_simp [hβ.ne']
  rw [tendsto_congr' hrew]
  have hzero : Tendsto (fun P : ℕ => -(2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2) / (P : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hzero

/-- For fixed `N : ℕ`, `β > 0`, `θ : ℝ`, `ZTrunc P N β θ / g̃_0(P, β) → dirichletKernel N θ` as `P → ∞`. -/
theorem tendsto_ZTrunc_div_g0 (N : ℕ) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    Tendsto (fun P : ℕ => ZTrunc P N β θ / (gVillainPer P β 0 : ℂ)) atTop (𝓝 (dirichletKernel N θ)) := by
  have hrew : ∀ᶠ P : ℕ in atTop,
      ZTrunc P N β θ / (gVillainPer P β 0 : ℂ) =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((gVillainPer P β q / gVillainPer P β 0 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ)) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    unfold ZTrunc ZVillainSector
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q _
    push_cast; ring
  rw [tendsto_congr' hrew]
  unfold dirichletKernel
  refine tendsto_finset_sum_complex _ fun q _ => ?_
  have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_gVillainPer_ratio_one hβ q)
  simpa [Function.comp_def] using h1.mul_const (Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ)))

/-- **Case 2A (`dirichletKernel N θ ≠ 0`, `β > 0`)**: in the volume-first order (`P → ∞` at fixed `N`),
the normalized charge density `RTrunc P N β θ → 0` (losing all `θ`-dependence!). -/
theorem tendsto_RTrunc_atTop_P_of_dirichlet_ne_zero (N : ℕ) {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hD : dirichletKernel N θ ≠ 0) :
    Tendsto (fun P : ℕ => RTrunc P N β θ) atTop (𝓝 0) := by
  have hnum : Tendsto (fun P : ℕ => QNumTrunc P N β θ / (gVillainPer P β 0 : ℂ)) atTop
      (𝓝 (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ)))) := by
    have hrew : ∀ᶠ P : ℕ in atTop,
        QNumTrunc P N β θ / (gVillainPer P β 0 : ℂ) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (q : ℂ) * ((gVillainPer P β q / gVillainPer P β 0 : ℝ) : ℂ) *
              Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ)) := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      unfold QNumTrunc ZVillainSector
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro q _
      push_cast; ring
    rw [tendsto_congr' hrew]
    refine tendsto_finset_sum_complex _ fun q _ => ?_
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_gVillainPer_ratio_one hβ q)
    simpa [Function.comp_def] using (h1.const_mul (q : ℂ)).mul_const (Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ)))
  have hden := tendsto_ZTrunc_div_g0 N hβ θ
  have hratio : Tendsto (fun P : ℕ => QNumTrunc P N β θ / ZTrunc P N β θ) atTop
      (𝓝 ((∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ))) /
        dirichletKernel N θ)) := by
    have hrew : ∀ᶠ P : ℕ in atTop,
        QNumTrunc P N β θ / ZTrunc P N β θ =
          (QNumTrunc P N β θ / (gVillainPer P β 0 : ℂ)) /
            (ZTrunc P N β θ / (gVillainPer P β 0 : ℂ)) := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      have hg0 : (gVillainPer P β 0 : ℂ) ≠ 0 := by exact_mod_cast (gVillainPer_pos hP hβ 0).ne'
      rw [div_div_div_cancel_right₀ hg0]
    rw [tendsto_congr' hrew]
    exact hnum.div hden hD
  have hinvP : Tendsto (fun P : ℕ => (1 / (P : ℂ))) atTop (𝓝 0) := by
    have hR : Tendsto (fun P : ℕ => (1 / (P : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hR
  simpa [RTrunc] using hinvP.mul hratio

/-- **Case 2A (`dirichletKernel N θ ≠ 0`, `β > 0`) free-energy density**:
`-(1/P) log ‖ZTrunc P N β θ‖ → (1/2) log(2 π β)`, completely independent of `θ` (using `‖ZTrunc‖`
because `ZTrunc` can have negative real part when `(dirichletKernel N θ).re < 0`). -/
theorem tendsto_freeEnergy_abs_order2 (N : ℕ) {β : ℝ} (hβ : 0 < β) {θ : ℝ}
    (hD : dirichletKernel N θ ≠ 0) :
    Tendsto (fun P : ℕ => -(1 / (P : ℝ)) * Real.log ‖ZTrunc P N β θ‖) atTop
      (𝓝 ((1 / 2) * Real.log (2 * Real.pi * β))) := by
  have hnorm_ratio : Tendsto (fun P : ℕ => ‖ZTrunc P N β θ / (gVillainPer P β 0 : ℂ)‖) atTop
      (𝓝 ‖dirichletKernel N θ‖) :=
    (tendsto_ZTrunc_div_g0 N hβ θ).norm
  have hlog_ratio : Tendsto (fun P : ℕ => Real.log ‖ZTrunc P N β θ / (gVillainPer P β 0 : ℂ)‖) atTop
      (𝓝 (Real.log ‖dirichletKernel N θ‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hD)).tendsto.comp hnorm_ratio
  have hlog_ratio_div : Tendsto (fun P : ℕ => -(1 / (P : ℝ)) * Real.log ‖ZTrunc P N β θ / (gVillainPer P β 0 : ℂ)‖)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun P : ℕ => -(1 / (P : ℝ))) atTop (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).neg
      simpa using h1
    simpa using hinv.mul hlog_ratio
  have hlog_g0 : Tendsto (fun P : ℕ => -(1 / (P : ℝ)) * Real.log (gVillainPer P β 0)) atTop
      (𝓝 ((1 / 2) * Real.log (2 * Real.pi * β))) := by
    have hrew : ∀ᶠ P : ℕ in atTop,
        -(1 / (P : ℝ)) * Real.log (gVillainPer P β 0) =
          (1 / 2) * Real.log (2 * Real.pi * β) -
            (1 / (2 * (P : ℝ))) * Real.log (2 * Real.pi * β) +
            (1 / (2 * (P : ℝ))) * Real.log (P : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
      unfold gVillainPer
      simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one]
      rw [Real.log_div (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.sqrt_pos.mpr hPpos).ne',
        Real.log_rpow (by positivity), Real.log_sqrt hPpos.le]
      field_simp [hPpos.ne']
      ring
    rw [tendsto_congr' hrew]
    have h1 : Tendsto (fun P : ℕ => (1 / (2 * (P : ℝ))) * Real.log (2 * Real.pi * β)) atTop (𝓝 0) := by
      have hden : Tendsto (fun P : ℕ => 2 * (P : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden).mul_const (Real.log (2 * Real.pi * β))
      simpa using hlim
    have h2 : Tendsto (fun P : ℕ => (1 / (2 * (P : ℝ))) * Real.log (P : ℝ)) atTop (𝓝 0) := by
      have hlo := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hnat : Tendsto (fun P : ℕ => Real.log (P : ℝ) / (P : ℝ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using hlo.comp tendsto_natCast_atTop_atTop
      have hrew2 : ∀ P : ℕ, (1 / (2 * (P : ℝ))) * Real.log (P : ℝ) = (1 / 2) * (Real.log (P : ℝ) / (P : ℝ)) := by
        intro P; ring
      simp_rw [hrew2]
      simpa using hnat.const_mul (1 / 2 : ℝ)
    simpa using (tendsto_const_nhds.sub h1).add h2
  have hrew_tot : ∀ᶠ P : ℕ in atTop,
      -(1 / (P : ℝ)) * Real.log ‖ZTrunc P N β θ‖ =
        -(1 / (P : ℝ)) * Real.log (gVillainPer P β 0) +
          -(1 / (P : ℝ)) * Real.log ‖ZTrunc P N β θ / (gVillainPer P β 0 : ℂ)‖ := by
    filter_upwards [eventually_ge_atTop 1,
      hnorm_ratio.eventually (eventually_gt_nhds (norm_pos_iff.mpr hD))] with P hP hpos
    have hg0 : 0 < gVillainPer P β 0 := gVillainPer_pos hP hβ 0
    have hprod : ‖ZTrunc P N β θ‖ = gVillainPer P β 0 * ‖ZTrunc P N β θ / (gVillainPer P β 0 : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hg0.le, mul_div_cancel₀ _ hg0.ne']
    rw [hprod, Real.log_mul hg0.ne' hpos.ne']
    ring
  rw [tendsto_congr' hrew_tot]
  simpa using hlog_g0.add hlog_ratio_div

/-- Sign-flip witness in Order 2: for `N = 1, θ = π, β > 0`, `dirichletKernel 1 π = -1 < 0`,
so `(ZTrunc P 1 β π).re < 0` eventually as `P → ∞`. -/
theorem ZTrunc_real_neg_at_N1_pi {β : ℝ} (hβ : 0 < β) :
    dirichletKernel 1 Real.pi = -1 ∧ ∀ᶠ P : ℕ in atTop, (ZTrunc P 1 β Real.pi).re < 0 := by
  have hD : dirichletKernel 1 Real.pi = -1 := by
    unfold dirichletKernel
    have hIcc : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
      Finset.sum_singleton, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_zero,
      Complex.exp_zero, mul_one, mul_neg]
    have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    have hnpi : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
      rw [Complex.exp_neg, hpi, inv_neg, inv_one]
    rw [hpi, hnpi]; ring
  refine ⟨hD, ?_⟩
  have hre := (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_ZTrunc_div_g0 1 hβ Real.pi))
  rw [hD, Complex.neg_re, Complex.one_re] at hre
  filter_upwards [eventually_ge_atTop 1, hre.eventually (eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0))]
    with P hP hlt
  have hg0 : 0 < gVillainPer P β 0 := gVillainPer_pos hP hβ 0
  have hdiv_re : (ZTrunc P 1 β Real.pi / (gVillainPer P β 0 : ℂ)).re =
      (ZTrunc P 1 β Real.pi).re / gVillainPer P β 0 := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, div_eq_mul_inv]
  dsimp only [Function.comp_def] at hlt
  rw [hdiv_re, div_lt_iff₀ hg0, zero_mul] at hlt
  exact hlt

/-- Exact trigonometric identity for the Dirichlet kernel:
`sin(θ / 2) · D_N(θ) = sin((N + 1 / 2) θ)` for all `N : ℕ` and `θ : ℝ`. -/
theorem sin_mul_dirichletKernel (N : ℕ) (θ : ℝ) :
    (Real.sin (θ / 2) : ℂ) * dirichletKernel N θ = (Real.sin (((N : ℝ) + 1 / 2) * θ) : ℂ) := by
  have hmul : (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) * dirichletKernel N θ =
      2 * Complex.I * (Real.sin (((N : ℝ) + 1 / 2) * θ) : ℂ) := by
    have hsin : ∀ x : ℝ, 2 * Complex.I * (Real.sin x : ℂ) =
        Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) := by
      intro x
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
      have h2 : -Complex.I * (x : ℂ) = -((x : ℂ) * Complex.I) := by ring
      rw [h1, h2]
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    rw [hsin (θ / 2), hsin (((N : ℝ) + 1 / 2) * θ)]
    unfold dirichletKernel
    rw [Finset.mul_sum]
    have htel : ∀ q : ℤ,
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ) * ((q : ℂ) + 1 / 2)) -
          Complex.exp (Complex.I * (θ : ℂ) * ((q : ℂ) - 1 / 2)) := by
      intro q
      rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1 <;> (congr 1; push_cast; ring)
    simp_rw [htel]
    induction N with
    | zero =>
      have hIcc : Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ) = {0} := by decide
      rw [hIcc, Finset.sum_singleton]
      congr 1 <;> (congr 1; push_cast; ring)
    | succ m ih =>
      have hIcc : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      have ha : Complex.I * (θ : ℂ) * (((-(m + 1 : ℕ) : ℤ) : ℂ) + 1 / 2) =
          -Complex.I * ((((m : ℝ) + 1 / 2) * θ : ℝ) : ℂ) := by push_cast; ring
      have hb : Complex.I * (θ : ℂ) * ((((m + 1 : ℕ) : ℤ) : ℂ) - 1 / 2) =
          Complex.I * ((((m : ℝ) + 1 / 2) * θ : ℝ) : ℂ) := by push_cast; ring
      have hc : Complex.I * (θ : ℂ) * ((((m + 1 : ℕ) : ℤ) : ℂ) + 1 / 2) =
          Complex.I * (((((m + 1 : ℕ) : ℝ) + 1 / 2) * θ : ℝ) : ℂ) := by push_cast; ring
      have hd : Complex.I * (θ : ℂ) * (((-(m + 1 : ℕ) : ℤ) : ℂ) - 1 / 2) =
          -Complex.I * (((((m + 1 : ℕ) : ℝ) + 1 / 2) * θ : ℝ) : ℂ) := by push_cast; ring
      rw [ha, hb, hc, hd]; ring
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [mul_assoc] at hmul
  exact mul_left_cancel₀ h2I hmul

/-- **Explicit non-commutativity of limits at `θ = π / 2`** (`β > 0`):
- `dirichletKernel N (π / 2)` is never `0` (for every `N : ℕ`);
- Order 2 gives `lim_{P→∞} RTrunc P N β (π / 2) = 0` for EVERY `N : ℕ`, so the outer `N → ∞` limit is `0`;
- Order 1 gives `lim_{P→∞} lim_{N→∞} RTrunc P N β (π / 2) = i / (8 π β) ≠ 0`. -/
theorem order_of_limits_noncommute_pi_div_two {β : ℝ} (hβ : 0 < β) :
    (∀ N : ℕ, dirichletKernel N (Real.pi / 2) ≠ 0) ∧
    (∀ N : ℕ, Tendsto (fun P : ℕ => RTrunc P N β (Real.pi / 2)) atTop (𝓝 0)) ∧
    Tendsto (fun P : ℕ => RFull P β (Real.pi / 2)) atTop (𝓝 (Complex.I / (8 * Real.pi * β : ℂ))) ∧
    (Complex.I / (8 * Real.pi * β : ℂ) ≠ 0) := by
  have hD_ne : ∀ N : ℕ, dirichletKernel N (Real.pi / 2) ≠ 0 := by
    intro N h0
    have h := sin_mul_dirichletKernel N (Real.pi / 2)
    rw [h0, mul_zero] at h
    have hsin0 : Real.sin (((N : ℝ) + 1 / 2) * (Real.pi / 2)) = 0 :=
      Complex.ofReal_injective h.symm
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨m, hm⟩ := hsin0
    have hmul : (2 * (N : ℝ) + 1) * Real.pi = (4 * (m : ℝ)) * Real.pi := by linarith
    have hcancel : 2 * (N : ℝ) + 1 = 4 * (m : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hmul
    have hZ : 2 * (N : ℤ) + 1 = 4 * m := by exact_mod_cast hcancel
    omega
  refine ⟨hD_ne, fun N => tendsto_RTrunc_atTop_P_of_dirichlet_ne_zero N hβ (hD_ne N), ?_, ?_⟩
  · have hlim := tendsto_RFull_atTop_P hβ (θ := Real.pi / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    convert hlim using 1
    push_cast
    field_simp [Real.pi_ne_zero, hβ.ne']
    ring
  · exact div_ne_zero Complex.I_ne_zero (by
      have hne : (8 * Real.pi * β : ℝ) ≠ 0 := by positivity
      exact_mod_cast hne)

/-! ### Case 2B: Dirichlet-kernel zeros `θ_k = 2 π k / (2 N + 1)` and outer-limit oscillation -/

/-- First and second moment sums of the Dirichlet kernel. -/
def dirichletMom1 (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ))

def dirichletMom2 (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (q : ℂ) ^ 2 * Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ))

/-- Exact zero, first-moment, and second-moment relations at every Dirichlet-kernel root
`θ_k = 2 π k / (2 N + 1)` (`N ≥ 1`, `1 ≤ k ≤ 2 N`): `D_N(θ_k) = 0`, `dirichletMom2 N θ_k ≠ 0`,
and `dirichletMom1 N θ_k / (-dirichletMom2 N θ_k) = i tan(θ_k / 2)`. -/
theorem dirichlet_at_root {N k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) :
    let θk : ℝ := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    dirichletKernel N θk = 0 ∧
    dirichletMom2 N θk ≠ 0 ∧
    dirichletMom1 N θk / (-dirichletMom2 N θk) = Complex.I * (Real.tan (θk / 2) : ℂ) := by
  intro θk
  have hden_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have harg_lo : 0 < θk / 2 := by
    dsimp only [θk]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  have harg_hi : θk / 2 < Real.pi := by
    dsimp only [θk]
    rw [div_div, div_lt_iff₀ (by positivity)]
    have hk_lt : (k : ℝ) < 2 * (N : ℝ) + 1 := by exact_mod_cast (by omega : k < 2 * N + 1)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (θk / 2) := Real.sin_pos_of_pos_of_lt_pi harg_lo harg_hi
  have hsin_ne : (Real.sin (θk / 2) : ℂ) ≠ 0 := by exact_mod_cast hsin_pos.ne'
  have hbig_arg : ((N : ℝ) + 1 / 2) * θk = (k : ℝ) * Real.pi := by
    dsimp only [θk]; field_simp [hden_pos.ne']
  -- 1. `dirichletKernel N θk = 0`
  have hD0 : dirichletKernel N θk = 0 := by
    have h := sin_mul_dirichletKernel N θk
    rw [hbig_arg, Real.sin_nat_mul_pi, Complex.ofReal_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hsin_ne
  -- 2. Differentiate `sin(t/2) * D_N(t) = sin((N + 1/2) t)` once and twice
  have hd_D0 : ∀ t : ℝ, HasDerivAt (fun x => dirichletKernel N x) (Complex.I * dirichletMom1 N t) t := by
    intro t
    unfold dirichletKernel dirichletMom1
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun q _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) * (q : ℂ)) (Complex.I * (q : ℂ)) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const (q : ℂ)
    convert h1.cexp using 1; ring
  have hd_D1 : ∀ t : ℝ, HasDerivAt (fun x => dirichletMom1 N x) (Complex.I * dirichletMom2 N t) t := by
    intro t
    unfold dirichletMom1 dirichletMom2
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun q _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) * (q : ℂ)) (Complex.I * (q : ℂ)) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const (q : ℂ)
    have h2 := (h1.cexp).const_mul (q : ℂ)
    convert h2 using 1; ring
  have hd_sin_half : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (Real.sin (x / 2) : ℂ))
      (((1 / 2 : ℝ) * Real.cos (t / 2) : ℝ) : ℂ) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) ((1 / 2 : ℝ) * Real.cos (t / 2)) t := by
      have h0 := ((hasDerivAt_id' t).div_const (2 : ℝ)).sin
      convert h0 using 1; ring
    exact h1.ofReal_comp
  have hd_cos_half : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (Real.cos (x / 2) : ℂ))
      ((-(1 / 2 : ℝ) * Real.sin (t / 2) : ℝ) : ℂ) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-(1 / 2 : ℝ) * Real.sin (t / 2)) t := by
      have h0 := ((hasDerivAt_id' t).div_const (2 : ℝ)).cos
      convert h0 using 1; ring
    exact h1.ofReal_comp
  have h1st : ∀ t : ℝ,
      (((1 / 2 : ℝ) * Real.cos (t / 2) : ℝ) : ℂ) * dirichletKernel N t +
        (Real.sin (t / 2) : ℂ) * (Complex.I * dirichletMom1 N t) =
      ((((N : ℝ) + 1 / 2) * Real.cos (((N : ℝ) + 1 / 2) * t) : ℝ) : ℂ) := by
    intro t
    have hL : HasDerivAt (fun x : ℝ => (Real.sin (x / 2) : ℂ) * dirichletKernel N x)
        ((((1 / 2 : ℝ) * Real.cos (t / 2) : ℝ) : ℂ) * dirichletKernel N t +
          (Real.sin (t / 2) : ℂ) * (Complex.I * dirichletMom1 N t)) t :=
      (hd_sin_half t).mul (hd_D0 t)
    have hR_real : HasDerivAt (fun x : ℝ => Real.sin (((N : ℝ) + 1 / 2) * x))
        (((N : ℝ) + 1 / 2) * Real.cos (((N : ℝ) + 1 / 2) * t)) t := by
      have h0 := ((hasDerivAt_id' t).const_mul ((N : ℝ) + 1 / 2)).sin
      convert h0 using 1; ring
    have hR := hR_real.ofReal_comp
    have hfun : (fun x : ℝ => (Real.sin (x / 2) : ℂ) * dirichletKernel N x) =
        fun x => (Real.sin (((N : ℝ) + 1 / 2) * x) : ℂ) :=
      funext (sin_mul_dirichletKernel N)
    rw [hfun] at hL
    exact hL.unique hR
  have h2nd :
      ((-(1 / 4 : ℝ) * Real.sin (θk / 2) : ℝ) : ℂ) * dirichletKernel N θk +
        (Real.cos (θk / 2) : ℂ) * (Complex.I * dirichletMom1 N θk) -
        (Real.sin (θk / 2) : ℂ) * dirichletMom2 N θk =
      (-(((N : ℝ) + 1 / 2) ^ 2) * Real.sin (((N : ℝ) + 1 / 2) * θk) : ℂ) := by
    have hL1 := ((hd_cos_half θk).const_mul ((1 / 2 : ℝ) : ℂ)).mul (hd_D0 θk)
    have hL2 := (hd_sin_half θk).mul ((hd_D1 θk).const_mul Complex.I)
    have hL : HasDerivAt (fun x : ℝ => ((1 / 2 : ℝ) : ℂ) * (Real.cos (x / 2) : ℂ) * dirichletKernel N x +
          (Real.sin (x / 2) : ℂ) * (Complex.I * dirichletMom1 N x))
        ((((1 / 2 : ℝ) : ℂ) * ((-(1 / 2 : ℝ) * Real.sin (θk / 2) : ℝ) : ℂ) * dirichletKernel N θk +
            ((1 / 2 : ℝ) : ℂ) * (Real.cos (θk / 2) : ℂ) * (Complex.I * dirichletMom1 N θk)) +
          ((((1 / 2 : ℝ) * Real.cos (θk / 2) : ℝ) : ℂ) * (Complex.I * dirichletMom1 N θk) +
            (Real.sin (θk / 2) : ℂ) * (Complex.I * (Complex.I * dirichletMom2 N θk)))) θk :=
      hL1.add hL2
    have hR_real : HasDerivAt (fun x : ℝ => ((N : ℝ) + 1 / 2) * Real.cos (((N : ℝ) + 1 / 2) * x))
        (((N : ℝ) + 1 / 2) * (-Real.sin (((N : ℝ) + 1 / 2) * θk) * ((N : ℝ) + 1 / 2))) θk := by
      have h1 : HasDerivAt (fun x : ℝ => Real.cos (((N : ℝ) + 1 / 2) * x))
          (-Real.sin (((N : ℝ) + 1 / 2) * θk) * ((N : ℝ) + 1 / 2)) θk := by
        have h0 := ((hasDerivAt_id' θk).const_mul ((N : ℝ) + 1 / 2)).cos
        convert h0 using 1; ring
      exact h1.const_mul ((N : ℝ) + 1 / 2)
    have hR := hR_real.ofReal_comp
    have hfun : (fun x : ℝ => ((1 / 2 : ℝ) : ℂ) * (Real.cos (x / 2) : ℂ) * dirichletKernel N x +
          (Real.sin (x / 2) : ℂ) * (Complex.I * dirichletMom1 N x)) =
        fun x => ((((N : ℝ) + 1 / 2) * Real.cos (((N : ℝ) + 1 / 2) * x) : ℝ) : ℂ) := by
      ext x; simpa [Complex.ofReal_mul] using h1st x
    rw [hfun] at hL
    have heq := hL.unique hR
    have hI2 : Complex.I * (Complex.I * dirichletMom2 N θk) = -dirichletMom2 N θk := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [hI2] at heq
    push_cast at heq ⊢
    linear_combination heq
  -- Evaluate 1st derivative at `θk`: `dirichletMom1 N θk ≠ 0`
  have hM1_ne : dirichletMom1 N θk ≠ 0 := by
    have h1 := h1st θk
    rw [hD0, mul_zero, zero_add, hbig_arg, Real.cos_nat_mul_pi] at h1
    intro h0
    rw [h0, mul_zero, mul_zero] at h1
    have hneR : ((N : ℝ) + 1 / 2) * (-1 : ℝ) ^ k ≠ 0 :=
      mul_ne_zero (by positivity) (pow_ne_zero k (by norm_num))
    exact Complex.ofReal_ne_zero.mpr hneR h1.symm
  -- Arithmetic fact: `cos(θk / 2) ≠ 0` because `2 k ≠ (2 m + 1)(2 N + 1)` (even ≠ odd!)
  have hcos_ne : Real.cos (θk / 2) ≠ 0 := by
    intro hcos0
    rw [Real.cos_eq_zero_iff] at hcos0
    obtain ⟨m, hm⟩ := hcos0
    dsimp only [θk] at hm
    have hmul : (2 * k : ℝ) = (2 * (m : ℝ) + 1) * (2 * (N : ℝ) + 1) := by
      have h1 : Real.pi * (2 * (k : ℝ)) = Real.pi * ((2 * (m : ℝ) + 1) * (2 * (N : ℝ) + 1)) := by
        have := congrArg (· * (2 * (2 * (N : ℝ) + 1))) hm
        field_simp [hden_pos.ne'] at this
        nlinarith
      exact mul_left_cancel₀ Real.pi_ne_zero h1
    have hZ : (2 * (k : ℤ)) = (2 * m + 1) * (2 * (N : ℤ) + 1) := by exact_mod_cast hmul
    have hodd : ((2 * m + 1) * (2 * (N : ℤ) + 1)) % 2 = 1 := by
      rw [Int.mul_emod]; norm_num [Int.add_emod, Int.mul_emod]
    have heven : (2 * (k : ℤ)) % 2 = 0 := by omega
    rw [← hZ] at hodd
    omega
  have hcos_neC : (Real.cos (θk / 2) : ℂ) ≠ 0 := by exact_mod_cast hcos_ne
  -- Evaluate 2nd derivative at `θk`: `cos(θk/2) * (I * M1) = sin(θk/2) * M2`
  rw [hD0, mul_zero, zero_add, hbig_arg, Real.sin_nat_mul_pi, Complex.ofReal_zero, mul_zero] at h2nd
  have hM2_eq : (Real.sin (θk / 2) : ℂ) * dirichletMom2 N θk =
      (Real.cos (θk / 2) : ℂ) * (Complex.I * dirichletMom1 N θk) :=
    sub_eq_zero.mp h2nd |>.symm
  have hM2_ne : dirichletMom2 N θk ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hM2_eq
    exact mul_ne_zero hcos_neC (mul_ne_zero Complex.I_ne_zero hM1_ne) hM2_eq.symm
  refine ⟨hD0, hM2_ne, ?_⟩
  rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  rw [div_eq_iff (neg_ne_zero.mpr hM2_ne)]
  field_simp [hcos_neC]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination Complex.I * hM2_eq + (Real.cos (θk / 2) : ℂ) * dirichletMom1 N θk * hI2

/-- **Case 2B (`dirichletKernel N θ_k = 0`)**: at every Dirichlet-kernel root
`θ_k = 2 π k / (2 N + 1)` (`N ≥ 1`, `1 ≤ k ≤ 2 N`, `β > 0`), the volume-first limit of the
normalized charge density converges to `RTrunc P N β θ_k → i tan(θ_k / 2) / (2 π² β)`. -/
theorem tendsto_RTrunc_at_root {N k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N)
    {β : ℝ} (hβ : 0 < β) :
    let θk : ℝ := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    Tendsto (fun P : ℕ => RTrunc P N β θk) atTop
      (𝓝 (Complex.I * (Real.tan (θk / 2) : ℂ) / (2 * Real.pi ^ 2 * β : ℂ))) := by
  intro θk
  obtain ⟨hD0, hM2_ne, hratio⟩ := dirichlet_at_root hN hk1 hk2
  have hnum : Tendsto (fun P : ℕ => QNumTrunc P N β θk / (gVillainPer P β 0 : ℂ)) atTop
      (𝓝 (dirichletMom1 N θk)) := by
    have hrew : ∀ᶠ P : ℕ in atTop,
        QNumTrunc P N β θk / (gVillainPer P β 0 : ℂ) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (q : ℂ) * ((gVillainPer P β q / gVillainPer P β 0 : ℝ) : ℂ) *
              Complex.exp (Complex.I * (θk : ℂ) * (q : ℂ)) := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      unfold QNumTrunc ZVillainSector
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro q _; push_cast; ring
    rw [tendsto_congr' hrew]
    unfold dirichletMom1
    refine tendsto_finset_sum_complex _ fun q _ => ?_
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_gVillainPer_ratio_one hβ q)
    simpa [Function.comp_def] using (h1.const_mul (q : ℂ)).mul_const (Complex.exp (Complex.I * (θk : ℂ) * (q : ℂ)))
  -- Key limit: `P * (exp(-c / P) - 1) → -c`
  have hexp_slope : ∀ c : ℝ, Tendsto (fun P : ℕ => (P : ℝ) * (Real.exp (-c / (P : ℝ)) - 1)) atTop (𝓝 (-c)) := by
    intro c
    have hd : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (-c) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
      simpa using h1.exp
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd
    have hinv : Tendsto (fun P : ℕ => (P : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with P hP
      have : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
      exact inv_ne_zero this
    have hcomp := hd.comp hinv
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P hP
    simp only [Function.comp_def, smul_eq_mul, inv_inv, zero_add, mul_zero, Real.exp_zero, div_eq_mul_inv]
  have hden : Tendsto (fun P : ℕ => (P : ℂ) * (ZTrunc P N β θk / (gVillainPer P β 0 : ℂ))) atTop
      (𝓝 (-(2 * Real.pi ^ 2 * β : ℂ) * dirichletMom2 N θk)) := by
    have hrew : ∀ᶠ P : ℕ in atTop,
        (P : ℂ) * (ZTrunc P N β θk / (gVillainPer P β 0 : ℂ)) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (((P : ℝ) * (Real.exp (-(2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2) / (P : ℝ)) - 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (θk : ℂ) * (q : ℂ)) := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      have hsub : ZTrunc P N β θk / (gVillainPer P β 0 : ℂ) =
          ZTrunc P N β θk / (gVillainPer P β 0 : ℂ) - dirichletKernel N θk := by rw [hD0, sub_zero]
      rw [hsub]
      unfold ZTrunc ZVillainSector dirichletKernel
      rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      have hg := gVillainPer_ratio_eq_gaussian hP hβ q
      have harg : -(2 * Real.pi ^ 2 / ((P : ℝ) / β)) * (q : ℝ) ^ 2 =
          -(2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2) / (P : ℝ) := by field_simp [hβ.ne']
      rw [harg] at hg
      have hgC : (gVillainPer P β q : ℂ) / (gVillainPer P β 0 : ℂ) =
          (Real.exp (-(2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2) / (P : ℝ)) : ℂ) := by
        rw [← Complex.ofReal_div, hg]
      calc (P : ℂ) * ((gVillainPer P β q : ℂ) * Complex.exp (Complex.I * (θk : ℂ) * (q : ℂ)) /
              (gVillainPer P β 0 : ℂ) - Complex.exp (Complex.I * (θk : ℂ) * (q : ℂ)))
          = (P : ℂ) * (((gVillainPer P β q : ℂ) / (gVillainPer P β 0 : ℂ) - 1) *
              Complex.exp (Complex.I * (θk : ℂ) * (q : ℂ))) := by ring
        _ = _ := by rw [hgC]; push_cast; ring
    rw [tendsto_congr' hrew]
    unfold dirichletMom2
    rw [Finset.mul_sum]
    refine tendsto_finset_sum_complex _ fun q _ => ?_
    have h1 : Tendsto (fun P : ℕ =>
        (((P : ℝ) * (Real.exp (-(2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2) / (P : ℝ)) - 1) : ℝ) : ℂ))
        atTop (𝓝 ((-(2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hexp_slope (2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2))
    have h2 := h1.mul_const (Complex.exp (Complex.I * (θk : ℂ) * (q : ℂ)))
    convert h2 using 1
    push_cast; ring
  have hden_ne : (-(2 * Real.pi ^ 2 * β : ℂ) * dirichletMom2 N θk) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr ?_) hM2_ne
    have hpos : (2 * Real.pi ^ 2 * β : ℝ) ≠ 0 := by positivity
    exact_mod_cast hpos
  have hrew_R : ∀ᶠ P : ℕ in atTop,
      RTrunc P N β θk =
        (QNumTrunc P N β θk / (gVillainPer P β 0 : ℂ)) /
          ((P : ℂ) * (ZTrunc P N β θk / (gVillainPer P β 0 : ℂ))) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    have hg0 : (gVillainPer P β 0 : ℂ) ≠ 0 := by exact_mod_cast (gVillainPer_pos hP hβ 0).ne'
    unfold RTrunc
    field_simp [hg0]
  rw [tendsto_congr' hrew_R]
  have hlim := hnum.div hden hden_ne
  convert hlim using 1
  congr 1
  have h2piβ : (2 * Real.pi ^ 2 * β : ℂ) ≠ 0 := by
    have : (2 * Real.pi ^ 2 * β : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  rw [← hratio]
  dsimp only [θk]
  field_simp [h2piβ, hM2_ne]

/-- **Outer `N → ∞` limit oscillates and fails to converge at `θ = 2 π / 3`** (`β > 0`):
- for `N = 3 m + 1` (so `3 ∣ 2 N + 1`), `RTrunc P N β (2 π / 3) → i √3 / (2 π² β) ≠ 0`;
- for `N = 3 m` (so `3 ∤ 2 N + 1`), `dirichletKernel N (2 π / 3) ≠ 0` and `RTrunc P N β (2 π / 3) → 0`.
Hence the sequence of volume-first limits `L(N) = lim_{P→∞} RTrunc P N β (2 π / 3)` has NO limit as `N → ∞`. -/
theorem outer_limit_oscillates_at_two_pi_div_three {β : ℝ} (hβ : 0 < β) :
    (∀ m : ℕ, Tendsto (fun P : ℕ => RTrunc P (3 * m + 1) β (2 * Real.pi / 3)) atTop
      (𝓝 (Complex.I * (Real.sqrt 3 : ℂ) / (2 * Real.pi ^ 2 * β : ℂ)))) ∧
    (∀ m : ℕ, Tendsto (fun P : ℕ => RTrunc P (3 * m) β (2 * Real.pi / 3)) atTop (𝓝 0)) ∧
    (Complex.I * (Real.sqrt 3 : ℂ) / (2 * Real.pi ^ 2 * β : ℂ) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m
    have hN : 1 ≤ 3 * m + 1 := by omega
    have hk1 : 1 ≤ 2 * m + 1 := by omega
    have hk2 : 2 * m + 1 ≤ 2 * (3 * m + 1) := by omega
    have hθ : 2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ) / (2 * ((3 * m + 1 : ℕ) : ℝ) + 1) =
        2 * Real.pi / 3 := by
      push_cast
      have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hlim := tendsto_RTrunc_at_root hN hk1 hk2 hβ
    dsimp only at hlim
    rw [hθ] at hlim
    have htan : Real.tan (2 * Real.pi / 3 / 2) = Real.sqrt 3 := by
      rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.tan_pi_div_three]
    rwa [htan] at hlim
  · intro m
    refine tendsto_RTrunc_atTop_P_of_dirichlet_ne_zero (3 * m) hβ ?_
    have h := sin_mul_dirichletKernel (3 * m) (2 * Real.pi / 3)
    have harg : (((3 * m : ℕ) : ℝ) + 1 / 2) * (2 * Real.pi / 3) = Real.pi / 3 + (m : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_three] at h
    intro h0
    rw [h0, mul_zero] at h
    have hne : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).ne'
    exact hne h.symm
  · refine div_ne_zero (mul_ne_zero Complex.I_ne_zero ?_) ?_
    · exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    · have : (2 * Real.pi ^ 2 * β : ℝ) ≠ 0 := by positivity
      exact_mod_cast this

/-! ## Headline Provenance Records -/

/-- Headline provenance for the real/even phase-factorized sector weights (`Ai:2022htq#EQ-01`). -/
def sectorPhase_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_164.ZVillainPer_eq_tsum_gVillainPer"
  kind := .equation
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 135
    lineEnd := 137
    latexLabel := some "eq:Ztildeg"
  }
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

/-- Headline provenance for the subvolume convolution test (`Ai:2020ptm#EQ-08`). -/
def convolution_eq08_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_164.sectorIntegral_convolution_fails_two_two"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1763
    lineEnd := 1769
    latexLabel := some "eq:clusterZ"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-05"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

/-- Headline provenance for the subvolume convolution failure and interface projection (`Ai:2024cnp#EQ-14`). -/
def convolution_eq14_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-14"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_164.gVillainPer_convolution_fails"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 644
    lineEnd := 646
    latexLabel := some "eq:Zidentities"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-03", "Ai:2024cnp#ASSUMP-04"]
  validityLimits := ["Ai:2024cnp#LIMIT-04"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_164
