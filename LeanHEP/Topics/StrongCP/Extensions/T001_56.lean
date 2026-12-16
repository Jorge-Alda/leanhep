/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_28
import LeanHEP.Topics.StrongCP.Extensions.T001_30

/-!
# Exterior-Volume Removal and Local Subvolume Phase Weights (`T001-56`)

Unifies the two-region subvolume/exterior cutoff analysis of `T001-28` (`ChargeCutoff`)
and the phase-factorization framework of `T001-30` (`PhaseConsistency`) for
`Ai:2024cnp#EQ-08`, `#EQ-09`, `#EQ-12`, `#EQ-13` (`cpconservation.tex:L592-L638`) and
`Ai:2025quf#EQ-11` (`clearingcomment.tex:L257-L261`).

Consider a local subvolume `Ω₁` with sector data `O₁, Z₁ : ℤ → ℂ` and an exterior
volume `Ω₂` (argument `x = 2κΩ₂`) carrying the Bessel-like kernel `K : ChargeCutoff.Kernel`
twisted by the explicit exterior phase `((-1)^Nf * exp(i α))^(Δn - Δn₁)`, under a total
sector weight `f(Δn) = exp(i θ Δn)`. Let `ψ = θ + α + Nf * π` be the effective exterior
phase, and `localPhase Nf α j = ((-1)^Nf * exp(i α))⁻¹ ^ j` be the `θ`-independent local
weight of `Ai:2024cnp#EQ-13` / `Ai:2025quf#EQ-11`.

The results below are conditional on the stated nonzero denominators. They do not classify
all local data `O₁, Z₁`. All quotients are Lean's totalized division (`a / 0 = 0`).
1. **Exact algebraic identities (no hypotheses on `u`):**
   - The `EQ-12` bounded-total sum (`|Δn| ≤ N`, `|Δn₁| ≤ N₁`) equals
     `boundedTotal ψ N₁ N (localWeighted Nf α u) (K.w x)` (`eq12Sum_eq_boundedTotal`).
   - The `EQ-09` independent sum (`|Δn₁| ≤ N₁`, `|Δn₂| ≤ N₂`) factors identically as
     `window θ N₁ u * window ψ N₂ (K.w x)` (`eq09Sum_eq_mul`).
2. **Independent cutoffs (`EQ-09`):** For every `N₁, N₂` and `ψ`, the exterior factor
   `window ψ N₂ (K.w x)` is nonzero for all sufficiently large `x`. For those `x` the quotient
   equals `window θ N₁ O₁ / window θ N₁ Z₁` (`eq09_ratio_eventually_eq`). This is an eventual
   equality, not an identity in `x`. The `EQ-09` denominator is eventually nonzero iff
   `window θ N₁ Z₁ ≠ 0` (`eq09_denominator_eventually_ne_zero_iff`). If that window vanishes,
   the equality only compares two totalized zeros. On the diagonal `N₁ = N₂ = N`, `x → ∞`
   then `N → ∞` gives `L_O / L_Z` if the `θ`-weighted local sums have `HasSum` values
   `L_O, L_Z` and `L_Z ≠ 0` (`eq09_iteratedLimit`).
3. **Bounded-total cutoffs (`EQ-12`), `N → ∞` at fixed `x > 0` and `N₁`:** each sum tends to
   `window θ N₁ u * exp(x cos ψ)` (`eq12_sum_tendsto_N_first`). If `window θ N₁ Z₁ ≠ 0`, the
   ratio tends to the `θ`-weighted local ratio `window θ N₁ O₁ / window θ N₁ Z₁`
   (`eq12_ratio_N_first`).
4. **Bounded-total cutoffs (`EQ-12`), `x → ∞` at fixed `N₁, N`:**
   - On **regular cutoffs** (`phaseWindowSum ψ N ≠ 0`), if also
     `window 0 N₁ (localWeighted Nf α Z₁) ≠ 0`, the ratio tends to the finite-`N₁` form of
     `EQ-13` / `Ai:2025quf#EQ-11`,
     `window 0 N₁ (localWeighted Nf α O₁) / window 0 N₁ (localWeighted Nf α Z₁)`
     (`eq12_ratio_regular`). On the diagonal `N₁ = N`, if the cutoffs are eventually regular
     and the `localPhase`-weighted sums have `HasSum` values `L_O, L_Z` with `L_Z ≠ 0`, the
     iterated limit is `L_O / L_Z` (`eq12_iteratedLimit_regular`).
   - On **cancelling cutoffs** (`phaseWindowSum ψ N = 0`), if the corrected denominator
     `M₀(Z̃₁) + 2i tan(ψ/2) M₁(Z̃₁)` is nonzero, the ratio tends to
     `(M₀(Õ₁) + 2i tan(ψ/2) M₁(Õ₁)) / (M₀(Z̃₁) + 2i tan(ψ/2) M₁(Z̃₁))`
     (`eq12_ratio_at_phase_zero`).
5. **The specific pair `O₁ = δ₁`, `Z₁ = δ₀`:**
   - At `ψ = 2πp/q` (`q ≥ 3` odd, `gcd(p,q) = 1`), the `x`-first inner limits along
     `N = qk` (`k ≥ 1`) and `N = qk + (q-1)/2` are distinct constants, so this pair has no
     diagonal iterated limit (`eq12_no_outer_at_odd_root`). This is not a statement about
     other pairs.
   - The local weights `exp(i θ)` (`EQ-09`, or `EQ-12` with `N` first) and
     `(-1)^(-Nf) exp(-i α)` (`EQ-12` with `x` first on regular windows), which are the ratios
     of this pair for `N₁ ≥ 1`, agree **if and only if** `θ + α + Nf * π ∈ 2πℤ`
     (`local_phase_agreement_iff`).

**Why the conditions matter (review `R001-56`, `Audits/R001_56.lean`):** take
`Z₁ = δ₋₁ + 2δ₀ + δ₁` and `O₁ = δ₀`.
- For `Nf = 1, α = 0, θ = -π`, every exterior window is regular but the local denominators
  vanish for every `N₁ ≥ 1`. At every fixed diagonal cutoff `N ≥ 1` the `EQ-12` ratio divided by `x` tends to `1`,
  so it has no finite `x → ∞` limit (`Audits.R001_56.linear_growth`, `no_iterated_limit`).
- For `Nf = 2, α = 0`, the `x`-first iterated limit is `1/4` at every `θ`, including odd roots
  of unity (`Audits.R001_56.all_angles`).

**Scope honesty:** This file models a two-region partition with an abstract Bessel-like
`ChargeCutoff.Kernel` and explicit local sector weights `O₁, Z₁ : ℤ → ℂ`. Continuum 4D
path-integral factorization, the physical derivation of `K` from instantons, and
renormalization of local observables remain separate.

Signed by `@Jorge-Alda` · `gemini-4-neon` · `medium`.
Scope corrections and `eq09_denominator_eventually_ne_zero_iff` (`F001-56`) signed by
`@Jorge-Alda` · `claude-opus-5-5` · `medium`.
-/

namespace LeanHEP.Topics.StrongCP.ExteriorRemoval

open Filter PhaseFactorizedSectorModel OddRootOfUnityClassification SubleadingRootOfUnity
open ChargeCutoff
open scoped Topology

noncomputable section

/-- Effective exterior phase `ψ = θ + α + Nf * π` combining the topological angle `θ`,
mass phase `α`, and fermion-determinant sign `(-1)^Nf`. -/
def effAngle (θ α : ℝ) (Nf : ℕ) : ℝ :=
  θ + α + (Nf : ℝ) * Real.pi

/-- Exterior phase factor `(-1)^Nf * exp(i α)`. -/
def extPhaseBase (Nf : ℕ) (α : ℝ) : ℂ :=
  (-1 : ℂ) ^ Nf * Complex.exp (Complex.I * (α : ℂ))

/-- Local `θ`-independent weight `((-1)^Nf * exp(i α))⁻¹ ^ j` appearing in
`Ai:2024cnp#EQ-13` and `Ai:2025quf#EQ-11`. -/
def localPhase (Nf : ℕ) (α : ℝ) (j : ℤ) : ℂ :=
  (extPhaseBase Nf α)⁻¹ ^ j

/-- Local sector data weighted by `localPhase Nf α`. -/
def localWeighted (Nf : ℕ) (α : ℝ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  localPhase Nf α j * u j

theorem extPhaseBase_eq_phaseExp (Nf : ℕ) (α : ℝ) :
    extPhaseBase Nf α = phaseExp (α + (Nf : ℝ) * Real.pi) := by
  unfold extPhaseBase phaseExp
  have hneg : (-1 : ℂ) ^ Nf = Complex.exp (Complex.I * (((Nf : ℝ) * Real.pi : ℝ) : ℂ)) := by
    rw [show Complex.I * (((Nf : ℝ) * Real.pi : ℝ) : ℂ) = (Nf : ℕ) * (Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  rw [hneg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem extPhaseBase_ne_zero (Nf : ℕ) (α : ℝ) : extPhaseBase Nf α ≠ 0 := by
  rw [extPhaseBase_eq_phaseExp]
  exact phaseExp_ne_zero _

theorem phaseExp_mul_extPhaseBase (θ α : ℝ) (Nf : ℕ) :
    phaseExp θ * extPhaseBase Nf α = phaseExp (effAngle θ α Nf) := by
  rw [extPhaseBase_eq_phaseExp, effAngle]
  unfold phaseExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem localPhase_mul_phaseExp_effAngle (θ α : ℝ) (Nf : ℕ) (j : ℤ) :
    localPhase Nf α j * phaseExp (effAngle θ α Nf) ^ j = phaseExp θ ^ j := by
  unfold localPhase
  rw [← mul_zpow, ← phaseExp_mul_extPhaseBase,
    mul_left_comm, inv_mul_cancel₀ (extPhaseBase_ne_zero Nf α), mul_one]

/-- Exact `Ai:2024cnp#EQ-12` double sum with bounded total charge `|k| ≤ N` and local
charge `|j| ≤ N₁`. -/
def eq12Sum (K : Kernel) (Nf : ℕ) (θ α : ℝ) (N₁ N : ℕ) (x : ℝ) (u : ℤ → ℂ) : ℂ :=
  ∑ k ∈ sectorWindow N, ∑ j ∈ sectorWindow N₁,
    phaseExp θ ^ k * (extPhaseBase Nf α ^ (k - j) * K.w x (k - j)) * u j

/-- Exact `Ai:2024cnp#EQ-09` double sum with independent local charge `|j| ≤ N₁` and
exterior charge `|n₂| ≤ N₂`. -/
def eq09Sum (K : Kernel) (Nf : ℕ) (θ α : ℝ) (N₁ N₂ : ℕ) (x : ℝ) (u : ℤ → ℂ) : ℂ :=
  ∑ j ∈ sectorWindow N₁, ∑ n₂ ∈ sectorWindow N₂,
    phaseExp θ ^ (j + n₂) * (extPhaseBase Nf α ^ n₂ * K.w x n₂) * u j

/-- **Exact algebraic reduction of `EQ-12` to `ChargeCutoff.boundedTotal`:**
splitting `extPhaseBase^(k - j) = extPhaseBase^k * extPhaseBase⁻¹^j` moves the
`θ`-independent `localPhase` onto `u` and leaves `effAngle θ α Nf` on the total-charge
window. -/
theorem eq12Sum_eq_boundedTotal (K : Kernel) (Nf : ℕ) (θ α : ℝ) (N₁ N : ℕ) (x : ℝ)
    (u : ℤ → ℂ) :
    eq12Sum K Nf θ α N₁ N x u =
      boundedTotal (effAngle θ α Nf) N₁ N (localWeighted Nf α u) (K.w x) := by
  unfold eq12Sum boundedTotal window localWeighted localPhase
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zpow_sub₀ (extPhaseBase_ne_zero Nf α), ← phaseExp_mul_extPhaseBase,
    mul_zpow, div_eq_mul_inv, ← inv_zpow]
  ring

/-- **Exact algebraic factorization of `EQ-09`:** the exterior sum factors out with
effective angle `effAngle θ α Nf`, leaving the **`θ`-dependent** local sum
`window θ N₁ u` on the subvolume. -/
theorem eq09Sum_eq_mul (K : Kernel) (Nf : ℕ) (θ α : ℝ) (N₁ N₂ : ℕ) (x : ℝ) (u : ℤ → ℂ) :
    eq09Sum K Nf θ α N₁ N₂ x u =
      window θ N₁ u * window (effAngle θ α Nf) N₂ (K.w x) := by
  unfold eq09Sum window
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  rw [zpow_add₀ (phaseExp_ne_zero θ), ← phaseExp_mul_extPhaseBase, mul_zpow]
  ring

/-! ### 1. Independent Cutoffs (`Ai:2024cnp#EQ-09`) -/

/-- Under independent cutoffs (`|Δn₁| ≤ N₁`, `|Δn₂| ≤ N₂`), for every `N₁, N₂` and every
phase `(θ, α, Nf)`, the exterior factor is nonzero for all sufficiently large `x`, and for
those `x` the quotient equals the `θ`-weighted local ratio `window θ N₁ O₁ / window θ N₁ Z₁`.
No condition on `Z₁` is assumed: if `window θ N₁ Z₁ = 0`, both sides are totalized zeros
(see `eq09_denominator_eventually_ne_zero_iff`). -/
theorem eq09_ratio_eventually_eq (K : Kernel) (Nf : ℕ) (θ α : ℝ) (N₁ N₂ : ℕ)
    (O₁ Z₁ : ℤ → ℂ) :
    ∀ᶠ x in atTop,
      eq09Sum K Nf θ α N₁ N₂ x O₁ / eq09Sum K Nf θ α N₁ N₂ x Z₁ =
        window θ N₁ O₁ / window θ N₁ Z₁ := by
  filter_upwards [exterior_ne K (effAngle θ α Nf) N₂] with x hx
  rw [eq09Sum_eq_mul, eq09Sum_eq_mul, mul_div_mul_right _ _ hx]

/-- The `EQ-09` denominator is nonzero for all sufficiently large `x` exactly when the local
window `window θ N₁ Z₁` is nonzero. This is the condition under which
`eq09_ratio_eventually_eq` is a statement about ordinary quotients. -/
theorem eq09_denominator_eventually_ne_zero_iff (K : Kernel) (Nf : ℕ) (θ α : ℝ) (N₁ N₂ : ℕ)
    (Z₁ : ℤ → ℂ) :
    (∀ᶠ x in atTop, eq09Sum K Nf θ α N₁ N₂ x Z₁ ≠ 0) ↔ window θ N₁ Z₁ ≠ 0 := by
  simp_rw [eq09Sum_eq_mul]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists
    exact left_ne_zero_of_mul hx
  · intro hZ
    filter_upwards [exterior_ne K (effAngle θ α Nf) N₂] with x hx
    exact mul_ne_zero hZ hx

/-- Iterated limit along diagonal independent cutoffs `N₁ = N₂ = N` (exterior volume
`x → ∞` first, then `N → ∞`): converges to the `θ`-dependent local ratio `L_O / L_Z`
whenever the `θ`-weighted local sums converge with `L_Z ≠ 0`. -/
theorem eq09_iteratedLimit (K : Kernel) (Nf : ℕ) (θ α : ℝ) (O₁ Z₁ : ℤ → ℂ)
    {L_O L_Z : ℂ} (hO : HasSum (fun j => phaseExp θ ^ j * O₁ j) L_O)
    (hZ : HasSum (fun j => phaseExp θ ^ j * Z₁ j) L_Z) (hZ0 : L_Z ≠ 0) :
    IteratedLimit
      (fun N x => eq09Sum K Nf θ α N N x O₁ / eq09Sum K Nf θ α N N x Z₁)
      atTop atTop (L_O / L_Z) := by
  refine ⟨fun N => window θ N O₁ / window θ N Z₁, ?_, ?_⟩
  · refine Eventually.of_forall fun N => ?_
    exact tendsto_const_nhds.congr'
      ((eq09_ratio_eventually_eq K Nf θ α N N O₁ Z₁).mono fun x hx => hx.symm)
  · exact (window_limit hO).div (window_limit hZ) hZ0

/-! ### 2. Bounded-Total Cutoffs (`Ai:2024cnp#EQ-12`), `N → ∞` First (Finite-Volume First) -/

/-- Summing total charge `|Δn| ≤ N` first at fixed `x > 0` and `N₁`: the shifted
exterior Bessel transform factors out `exp(x cos ψ)`, and the `α, Nf` phases cancel
against `localPhase`, restoring `exp(i θ Δn₁)` on the subvolume. -/
theorem eq12_sum_tendsto_N_first (K : Kernel) (Nf : ℕ) (θ α : ℝ) (N₁ : ℕ) {x : ℝ}
    (hx : 0 < x) (u : ℤ → ℂ) :
    Tendsto (fun N => eq12Sum K Nf θ α N₁ N x u) atTop
      (𝓝 (window θ N₁ u * (Real.exp (x * Real.cos (effAngle θ α Nf)) : ℂ))) := by
  simp_rw [eq12Sum_eq_boundedTotal]
  unfold boundedTotal window
  rw [Finset.sum_mul]
  refine tendsto_finsetSum _ fun j _ => ?_
  have hshift :
      HasSum (fun k : ℤ => phaseExp (effAngle θ α Nf) ^ k * K.w x (k - j))
        (phaseExp (effAngle θ α Nf) ^ j * (Real.exp (x * Real.cos (effAngle θ α Nf)) : ℂ)) := by
    have hs := (K.transform x hx (effAngle θ α Nf)).mul_left (phaseExp (effAngle θ α Nf) ^ j)
    apply ((Equiv.subRight j).hasSum_iff.mpr hs).congr_fun
    intro k
    simp only [Function.comp_apply, Equiv.subRight_apply]
    rw [← mul_assoc, ← zpow_add₀ (phaseExp_ne_zero _), show j + (k - j) = k by abel]
  have hlim := (window_limit hshift).const_mul (localWeighted Nf α u j)
  have hval :
      localWeighted Nf α u j *
          (phaseExp (effAngle θ α Nf) ^ j * (Real.exp (x * Real.cos (effAngle θ α Nf)) : ℂ)) =
        phaseExp θ ^ j * u j * (Real.exp (x * Real.cos (effAngle θ α Nf)) : ℂ) := by
    unfold localWeighted
    rw [← mul_assoc, mul_right_comm (localPhase Nf α j) (u j),
      localPhase_mul_phaseExp_effAngle]
  rw [hval] at hlim
  exact hlim

/-- If the local denominator `window θ N₁ Z₁` is nonzero, taking `N → ∞` at fixed `x > 0` and
`N₁` in `EQ-12` cancels `exp(x cos ψ) ≠ 0` and yields the same `θ`-weighted local ratio as
`EQ-09`. -/
theorem eq12_ratio_N_first (K : Kernel) (Nf : ℕ) (θ α : ℝ) (N₁ : ℕ) {x : ℝ} (hx : 0 < x)
    (O₁ Z₁ : ℤ → ℂ) (hZ : window θ N₁ Z₁ ≠ 0) :
    Tendsto (fun N => eq12Sum K Nf θ α N₁ N x O₁ / eq12Sum K Nf θ α N₁ N x Z₁) atTop
      (𝓝 (window θ N₁ O₁ / window θ N₁ Z₁)) := by
  have hexp : (Real.exp (x * Real.cos (effAngle θ α Nf)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hlim :=
    (eq12_sum_tendsto_N_first K Nf θ α N₁ hx O₁).div
      (eq12_sum_tendsto_N_first K Nf θ α N₁ hx Z₁) (mul_ne_zero hZ hexp)
  rwa [mul_div_mul_right _ _ hexp] at hlim

/-! ### 3. Bounded-Total Cutoffs (`EQ-12`), `Ω₂ → ∞` First: Regular vs Cancelling Windows -/

/-- **Regular exterior window (`phaseWindowSum ψ N ≠ 0`):**
If also the local denominator `window 0 N₁ (localWeighted Nf α Z₁)` is nonzero, then as
`x = 2κΩ₂ → ∞` the factor `phaseWindowSum ψ N` cancels, yielding the `θ`-independent local ratio
of `Ai:2024cnp#EQ-13` / `Ai:2025quf#EQ-11` at finite `N₁`. Exterior regularity alone is not
enough (`Audits.R001_56.linear_growth`). -/
theorem eq12_ratio_regular (K : Kernel) (Nf : ℕ) (θ α : ℝ) (N₁ N : ℕ)
    (O₁ Z₁ : ℤ → ℂ) (hN : phaseWindowSum (effAngle θ α Nf) N ≠ 0)
    (hZ : window 0 N₁ (localWeighted Nf α Z₁) ≠ 0) :
    Tendsto (fun x => eq12Sum K Nf θ α N₁ N x O₁ / eq12Sum K Nf θ α N₁ N x Z₁) atTop
      (𝓝 (window 0 N₁ (localWeighted Nf α O₁) / window 0 N₁ (localWeighted Nf α Z₁))) := by
  have hlim :=
    (bounded_leading K (localWeighted Nf α O₁) N₁ N (effAngle θ α Nf)).div
      (bounded_leading K (localWeighted Nf α Z₁) N₁ N (effAngle θ α Nf))
      (mul_ne_zero hZ hN)
  rw [mul_div_mul_right _ _ hN] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Pi.div_apply, eq12Sum_eq_boundedTotal]
  rw [div_div_div_cancel_right₀ (K.nonzero x hx)]

/-- **Iterated limit along regular cutoffs (`Ai:2024cnp#EQ-13` / `Ai:2025quf#EQ-11`):**
If `phaseWindowSum (θ + α + Nf*π) N ≠ 0` eventually and the `θ`-independent local sums
converge (`HasSum`) with nonzero denominator `L_Z ≠ 0`, then on the diagonal `N₁ = N` taking
`x → ∞` first and then `N → ∞` yields `L_O / L_Z` with no residual `θ`-dependence. -/
theorem eq12_iteratedLimit_regular (K : Kernel) (Nf : ℕ) (θ α : ℝ) (O₁ Z₁ : ℤ → ℂ)
    {L_O L_Z : ℂ}
    (hr : ∀ᶠ N in atTop, phaseWindowSum (effAngle θ α Nf) N ≠ 0)
    (hO : HasSum (localWeighted Nf α O₁) L_O)
    (hZ : HasSum (localWeighted Nf α Z₁) L_Z)
    (hZ0 : L_Z ≠ 0) :
    IteratedLimit
      (fun N x => eq12Sum K Nf θ α N N x O₁ / eq12Sum K Nf θ α N N x Z₁)
      atTop atTop (L_O / L_Z) := by
  have hO0 : HasSum (fun j => phaseExp 0 ^ j * localWeighted Nf α O₁ j) L_O := by
    simpa [phaseExp] using hO
  have hZ0' : HasSum (fun j => phaseExp 0 ^ j * localWeighted Nf α Z₁ j) L_Z := by
    simpa [phaseExp] using hZ
  have hlimO := window_limit hO0
  have hlimZ := window_limit hZ0'
  refine ⟨fun N => window 0 N (localWeighted Nf α O₁) / window 0 N (localWeighted Nf α Z₁),
    ?_, hlimO.div hlimZ hZ0⟩
  filter_upwards [hr, hlimZ.eventually_ne hZ0] with N hN hZN
  exact eq12_ratio_regular K Nf θ α N N O₁ Z₁ hN hZN

/-- Zeroth moment `∑ j ∈ [-N₁, N₁], localWeighted Nf α u j`. -/
def localMoment0 (Nf : ℕ) (α : ℝ) (N₁ : ℕ) (u : ℤ → ℂ) : ℂ :=
  ∑ j ∈ sectorWindow N₁, localWeighted Nf α u j

/-- First moment `∑ j ∈ [-N₁, N₁], j * localWeighted Nf α u j`. -/
def localMoment1 (Nf : ℕ) (α : ℝ) (N₁ : ℕ) (u : ℤ → ℂ) : ℂ :=
  ∑ j ∈ sectorWindow N₁, (j : ℂ) * localWeighted Nf α u j

/-- **Cancelling exterior window (`phaseWindowSum ψ N = 0`):**
When the leading exterior phase sum vanishes and the corrected denominator
`M₀(Z̃₁) + 2i tan(ψ/2) M₁(Z̃₁)` is nonzero, the `x → ∞` ratio in `EQ-12` is governed by the
subleading `1/x` expansion (`ChargeCutoff.bounded_first_moment`), with first-moment terms
`2i tan(ψ/2) M₁` in numerator and denominator. These terms drop out when both first moments
vanish. -/
theorem eq12_ratio_at_phase_zero (K : Kernel) (Nf : ℕ) (θ α : ℝ) (N₁ N : ℕ)
    (O₁ Z₁ : ℤ → ℂ) (hN : phaseWindowSum (effAngle θ α Nf) N = 0)
    (hden :
      localMoment0 Nf α N₁ Z₁ +
        2 * Complex.I * (Real.tan (effAngle θ α Nf / 2) : ℂ) * localMoment1 Nf α N₁ Z₁ ≠ 0) :
    Tendsto (fun x => eq12Sum K Nf θ α N₁ N x O₁ / eq12Sum K Nf θ α N₁ N x Z₁) atTop
      (𝓝 ((localMoment0 Nf α N₁ O₁ +
            2 * Complex.I * (Real.tan (effAngle θ α Nf / 2) : ℂ) * localMoment1 Nf α N₁ O₁) /
          (localMoment0 Nf α N₁ Z₁ +
            2 * Complex.I * (Real.tan (effAngle θ α Nf / 2) : ℂ) * localMoment1 Nf α N₁ Z₁))) := by
  set ψ := effAngle θ α Nf
  have hm2 : moment2 ψ N ≠ 0 := moment2_ne_zero_of_phaseWindowSum_eq_zero hN
  have hcoef : -(1 / 2 : ℂ) * moment2 ψ N ≠ 0 := mul_ne_zero (by norm_num) hm2
  have hrew (u : ℤ → ℂ) :
      -(1 / 2 : ℂ) * moment2 ψ N * localMoment0 Nf α N₁ u +
          moment1 ψ N * localMoment1 Nf α N₁ u =
        (-(1 / 2 : ℂ) * moment2 ψ N) *
          (localMoment0 Nf α N₁ u +
            2 * Complex.I * (Real.tan (ψ / 2) : ℂ) * localMoment1 Nf α N₁ u) := by
    have hm1 := (div_eq_iff hm2).mp (moment1_div_moment2_eq_neg_I_tan hN)
    rw [hm1]
    ring
  have hnum := bounded_first_moment K (localWeighted Nf α O₁) N₁ hN
  have hden_lim := bounded_first_moment K (localWeighted Nf α Z₁) N₁ hN
  change Tendsto _ atTop
    (𝓝 (-(1 / 2 : ℂ) * moment2 ψ N * localMoment0 Nf α N₁ O₁ +
      moment1 ψ N * localMoment1 Nf α N₁ O₁)) at hnum
  change Tendsto _ atTop
    (𝓝 (-(1 / 2 : ℂ) * moment2 ψ N * localMoment0 Nf α N₁ Z₁ +
      moment1 ψ N * localMoment1 Nf α N₁ Z₁)) at hden_lim
  rw [hrew O₁] at hnum
  rw [hrew Z₁] at hden_lim
  have hdiv := hnum.div hden_lim (mul_ne_zero hcoef hden)
  rw [mul_div_mul_left _ _ hcoef] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hwx : K.w x 0 ≠ 0 := K.nonzero x hx
  simp only [Pi.div_apply, eq12Sum_eq_boundedTotal]
  have hscale (u : ℤ → ℂ) :
      (x : ℂ) * boundedTotal ψ N₁ N u (fun n => K.w x n / K.w x 0) =
        ((x : ℂ) / K.w x 0) * boundedTotal ψ N₁ N u (K.w x) := by
    unfold boundedTotal window
    simp only [Finset.mul_sum, div_eq_mul_inv]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hscale, hscale, mul_div_mul_left _ _ (div_ne_zero hx0 hwx)]

/-! ### 4. Concrete Separating Witnesses (Regime Disagreement & Odd-Root Oscillation) -/

/-- Unit-charge indicator `δ₁ : ℤ → ℂ` supported at local charge `j = 1`. -/
def delta1 : ℤ → ℂ := fun j => if j = 1 then 1 else 0

/-- Zero-charge indicator `δ₀ : ℤ → ℂ` supported at local charge `j = 0`. -/
def delta0 : ℤ → ℂ := fun j => if j = 0 then 1 else 0

lemma window_delta0 (θ : ℝ) (N : ℕ) : window θ N delta0 = 1 := by
  unfold window delta0
  have h0 : (0 : ℤ) ∈ sectorWindow N := by
    simp [sectorWindow]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd h0 h

lemma window_delta1 (θ : ℝ) {N : ℕ} (hN : 1 ≤ N) : window θ N delta1 = phaseExp θ := by
  unfold window delta1
  have h1 : (1 : ℤ) ∈ sectorWindow N := by
    simp only [sectorWindow, Finset.mem_Icc]
    omega
  rw [Finset.sum_eq_single (1 : ℤ)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd h1 h

lemma localMoment0_delta0 (Nf : ℕ) (α : ℝ) (N : ℕ) :
    localMoment0 Nf α N delta0 = 1 := by
  unfold localMoment0 localWeighted localPhase delta0
  have h0 : (0 : ℤ) ∈ sectorWindow N := by simp [sectorWindow]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd h0 h

lemma localMoment1_delta0 (Nf : ℕ) (α : ℝ) (N : ℕ) :
    localMoment1 Nf α N delta0 = 0 := by
  unfold localMoment1 localWeighted delta0
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = 0 <;> simp [hj]

lemma localMoment0_delta1 (Nf : ℕ) (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    localMoment0 Nf α N delta1 = localPhase Nf α 1 := by
  unfold localMoment0 localWeighted delta1
  have h1 : (1 : ℤ) ∈ sectorWindow N := by
    simp only [sectorWindow, Finset.mem_Icc]; omega
  rw [Finset.sum_eq_single (1 : ℤ)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd h1 h

lemma localMoment1_delta1 (Nf : ℕ) (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    localMoment1 Nf α N delta1 = localPhase Nf α 1 := by
  unfold localMoment1 localWeighted delta1
  have h1 : (1 : ℤ) ∈ sectorWindow N := by
    simp only [sectorWindow, Finset.mem_Icc]; omega
  rw [Finset.sum_eq_single (1 : ℤ)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd h1 h

/-- **Exact criterion for agreement between the `EQ-09`/`N`-first local weight `exp(i θ)`
and the `EQ-13`/`Ai:2025quf#EQ-11` local weight `(-1)^(-Nf) exp(-i α)`:**
they agree iff `θ + α + Nf * π ∈ 2πℤ`. -/
theorem local_phase_agreement_iff (θ α : ℝ) (Nf : ℕ) :
    phaseExp θ = localPhase Nf α 1 ↔
      ∃ m : ℤ, effAngle θ α Nf = (m : ℝ) * (2 * Real.pi) := by
  have hmul : phaseExp θ = localPhase Nf α 1 ↔ phaseExp (effAngle θ α Nf) = 1 := by
    unfold localPhase
    rw [zpow_one, ← phaseExp_mul_extPhaseBase]
    constructor
    · intro h
      rw [h, inv_mul_cancel₀ (extPhaseBase_ne_zero Nf α)]
    · intro h
      exact eq_inv_of_mul_eq_one_left h
  rw [hmul]
  unfold phaseExp
  constructor
  · intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp at him
    exact him
  · rintro ⟨m, hm⟩
    rw [hm]
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨m, ?_⟩
    push_cast
    ring

/-- **Failure of the diagonal iterated limit in `EQ-12` for the pair `(δ₁, δ₀)` at every
nontrivial odd rational root of unity `ψ = 2πp/q` (`q ≥ 3` odd, `gcd(p, q) = 1`):**
For `(O₁, Z₁) = (δ₁, δ₀)`, the `x → ∞` inner limit is `localPhase Nf α 1` along `N = qk`
(`k ≥ 1`) and `localPhase Nf α 1 * (1 + 2i tan(ψ/2))` along `N = qk + (q-1)/2` (`N ≥ 1`), which
are distinct. Other pairs can have an iterated limit at the same angles
(`Audits.R001_56.all_angles`). -/
theorem eq12_no_outer_at_odd_root (K : Kernel) (Nf : ℕ) (θ α : ℝ) (p : ℤ) {q : ℕ}
    (ho : Odd q) (hq : 3 ≤ q) (hc : Int.gcd p q = 1)
    (hψ : effAngle θ α Nf = 2 * Real.pi * (p : ℝ) / q) :
    ¬ ∃ L, IteratedLimit
      (fun N x => eq12Sum K Nf θ α N N x delta1 / eq12Sum K Nf θ α N N x delta0)
      atTop atTop L := by
  rintro ⟨L, g, hg, hl⟩
  have sub (r : ℕ) : Tendsto (fun k : ℕ => q * k + r) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => ⟨m, fun k hk => by
      have := Nat.le_mul_of_pos_left k (by omega : 0 < q)
      omega⟩
  have good (k : ℕ) : phaseWindowSum (effAngle θ α Nf) (q * (k + 1)) ≠ 0 := by
    rw [hψ]
    intro hz
    have hd := ((phaseWindowSum_rat_eq_zero_iff p (by omega : 0 < q) hc _).mp hz).2
    have hmul : q ∣ 2 * (q * (k + 1)) := ⟨2 * (k + 1), by ring⟩
    have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right hmul).mp hd)
    omega
  have bad (k : ℕ) : phaseWindowSum (effAngle θ α Nf) (q * k + (q - 1) / 2) = 0 := by
    rw [hψ]
    exact (phaseWindowSum_odd_rat_eq_zero_iff p ho hq hc _).mpr ⟨k, rfl⟩
  have hsub_good : Tendsto (fun k : ℕ => q * (k + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => ⟨m, fun k hk => by
      have := Nat.le_mul_of_pos_left (k + 1) (by omega : 0 < q)
      omega⟩
  have hL0 : L = localPhase Nf α 1 := by
    refine tendsto_nhds_unique (hl.comp hsub_good) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hsub_good.eventually hg] with k hk
    have hge1 : 1 ≤ q * (k + 1) := by nlinarith
    have hreg := eq12_ratio_regular K Nf θ α (q * (k + 1)) (q * (k + 1)) delta1 delta0
      (good k) (by
        have h0 : window 0 (q * (k + 1)) (localWeighted Nf α delta0) = 1 := by
          simpa [window, phaseExp, localMoment0] using localMoment0_delta0 Nf α (q * (k + 1))
        rw [h0]; exact one_ne_zero)
    have hval :
        window 0 (q * (k + 1)) (localWeighted Nf α delta1) /
            window 0 (q * (k + 1)) (localWeighted Nf α delta0) =
          localPhase Nf α 1 := by
      have h1 : window 0 (q * (k + 1)) (localWeighted Nf α delta1) = localPhase Nf α 1 := by
        simpa [window, phaseExp, localMoment0] using localMoment0_delta1 Nf α hge1
      have h0 : window 0 (q * (k + 1)) (localWeighted Nf α delta0) = 1 := by
        simpa [window, phaseExp, localMoment0] using localMoment0_delta0 Nf α (q * (k + 1))
      rw [h1, h0, div_one]
    rw [hval] at hreg
    exact tendsto_nhds_unique hreg hk
  have hL1 : L = localPhase Nf α 1 *
      (1 + 2 * Complex.I * (Real.tan (effAngle θ α Nf / 2) : ℂ)) := by
    refine tendsto_nhds_unique (hl.comp (sub ((q - 1) / 2))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [(sub ((q - 1) / 2)).eventually hg] with k hk
    have hge1 : 1 ≤ q * k + (q - 1) / 2 := by omega
    have hzero := eq12_ratio_at_phase_zero K Nf θ α
      (q * k + (q - 1) / 2) (q * k + (q - 1) / 2) delta1 delta0 (bad k) (by
        rw [localMoment0_delta0, localMoment1_delta0]
        simp)
    rw [localMoment0_delta1 Nf α hge1, localMoment1_delta1 Nf α hge1,
      localMoment0_delta0, localMoment1_delta0] at hzero
    have hsimp :
        (localPhase Nf α 1 +
            2 * Complex.I * (Real.tan (effAngle θ α Nf / 2) : ℂ) * localPhase Nf α 1) /
          (1 + 2 * Complex.I * (Real.tan (effAngle θ α Nf / 2) : ℂ) * 0) =
        localPhase Nf α 1 *
          (1 + 2 * Complex.I * (Real.tan (effAngle θ α Nf / 2) : ℂ)) := by
      ring
    rw [hsimp] at hzero
    exact tendsto_nhds_unique hzero hk
  have hlp : localPhase Nf α 1 ≠ 0 := by
    unfold localPhase
    rw [zpow_one]
    exact inv_ne_zero (extPhaseBase_ne_zero Nf α)
  have heq : 1 + 2 * Complex.I * (Real.tan (effAngle θ α Nf / 2) : ℂ) = 1 :=
    mul_left_cancel₀ hlp (hL1.symm.trans (hL0.trans (mul_one _).symm))
  apply one_sub_two_I_tan_ne_one (bad 0)
  linear_combination -heq

end

/-- Source-linked provenance record for the two-region exterior-removal and local-phase
analysis of `Ai:2024cnp#EQ-08`, `#EQ-09`, `#EQ-12`, `#EQ-13` and `Ai:2025quf#EQ-11`. -/
def exteriorRemoval_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.ExteriorRemoval.eq12_iteratedLimit_regular"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 634
    lineEnd := 638
    latexLabel := some "exp:val:local"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-02", "Ai:2024cnp#ASSUMP-03", "Ai:2024cnp#ASSUMP-04", "Ai:2024cnp#ASSUMP-05"]
  validityLimits := ["Ai:2024cnp#LIMIT-04", "Ai:2024cnp#LIMIT-05"]
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .medium⟩

end LeanHEP.Topics.StrongCP.ExteriorRemoval
