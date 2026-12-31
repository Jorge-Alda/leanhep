/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_198

/-!
# N-Site Zero-Flux Gaussian Three-Form Correlator and Subvolume vs. Full-Volume Susceptibility Scaling (`T001-203`)

Extends `T001-198` (`Ai:2024cnp`, `arXiv:2404.16026v2`, `cpconservation.tex` L1039–1102,
`#EQ-88`..`#EQ-94`, `#EQ-97`, `#CLAIM-121`..`#CLAIM-130`, reviewed in `R001-198`) from the
single-edge two-site matrix `!![1; -1]` of `R001-198` and general zero-flux correlator to an
explicit `N`-site chain (`N ≥ 2`), closed cycle, and general zero-flux divergence operators
`im D = 1^⊥`, deriving exact `ε = 0` and `ε → 0⁺` site-to-site correlators, finite-`ε` and
`ε → 0⁺` subvolume vs. full-volume susceptibility scaling, fixed-flux vs. free-flux susceptibility,
large-`N` / continuum-refinement / non-commuting limits, discrete Fourier modes, and rescaled
susceptibility comparison. Continuum 4D three-form path integrals remain separate.

## Summary of Formalized Results

1. **Concrete `N`-site open chain `chainDiv N` and closed cycle `cycleDiv N` (`N ≥ 2`):**
   - Defines `chainDiv N : Matrix (Fin N) (Fin (N - 1)) ℝ` (`(D_chain)_{i,e} = δ_{i,e} - δ_{i,e+1}`,
     matching the single-edge matrix `!![1; -1]` of `R001-198` at `N = 2` via `chainDiv_two`),
     proving exact image `im D_chain = 1^⊥` (`chainDiv_range_iff`), trivial kernel
     `ker D_chain = {0}` (`chainDiv_ker_trivial`), exact tridiagonal Dirichlet Laplacian
     `D_chainᵀ D_chain` (`chainDiv_transpose_mul_self`), and, for every `N ≥ 2` and `ΔV > 0`,
     direct unregularized (`ε = 0`) positive partition function `Z_0 > 0` & exact correlator
     `⟨(D_chain L)_x (D_chain L)_y⟩_0 = (1/2)(δ_{xy}/ΔV) - 1/(2 N ΔV)` (`chainDiv_eps_zero_correlator`).
   - Defines `cycleDiv N : Matrix (Fin N) (Fin N) ℝ` (`(D_cycle L)_i = L_{(i+1) mod N} - L_i`),
     proving `im D_cycle = 1^⊥` and exact 1D constant gauge kernel `ker D_cycle = span{1}`
     (`cycleDiv_range_and_ker`), showing why `ε > 0` is needed for `cycleDiv` while both `chainDiv`
     and `cycleDiv` yield the identical `ε → 0⁺` correlator (`chainDiv_correlator_tendsto`,
     `cycleDiv_correlator_tendsto`), with strictly positive diagonal `(N - 1)/(2 N ΔV)` and
     strictly negative off-diagonal `-1/(2 N ΔV)` for all `N ≥ 2, ΔV > 0`.

2. **Finite-`ε` and `ε → 0⁺` subvolume susceptibility, monotonicity, covariances, and extrema:**
   - For any `D : Matrix (Fin N) (Fin M) ℝ` with `im D = 1^⊥`, `ΔV > 0`, `ε > 0`, and window
     `W : Finset (Fin N)` of size `|W| ≥ 1`, defines the integrated window charge
     `windowCharge dV q W = ΔV ∑_{i ∈ W} q_i`, finite-`ε` second moment `windowSecondMomentEps`,
     and subvolume susceptibility `windowSuscEps dV eps D W = ⟨Q_W²⟩_ε / (|W| ΔV)`.
   - Proves the exact spectral formula (`windowSecondMomentEps_eq_spectral`), exact full-volume
     vanishing `windowSuscEps dV eps D Finset.univ = 0` for **every** `ε > 0`
     (`fullVolume_windowSuscEps_eq_zero`), and — for `N ≥ 2`, `ΔV > 0`, `im D = 1^⊥`, and any
     proper nonempty window `W` (`0 < |W| < N`) — strict positivity, strict monotonicity in `ε > 0`,
     spectral lower/upper bounds, and boundary-edge large-`ε` bound
     `windowSuscEps ≤ (ΔV / (2 |W| ε)) ‖Dᵀ 1_W‖²` (`windowSuscEps_strictAnti_and_bounds`).
   - Proves the exact `ε → 0⁺` limits `⟨Q_W²⟩_ε → ΔV |W| (N - |W|) / (2 N)` and
     `windowSuscEps → (1 / 2)(1 - |W| / N)` (`windowSuscEps_tendsto`), with the susceptibility limit
     independent of `ΔV > 0`, the choice of `D` (with `im D = 1^⊥`), and the geometry of `W`.
   - For `N ≥ 1, ΔV > 0, im D = 1^⊥`, the two-window covariance tends to
     `(ΔV / 2)(|W₁ ∩ W₂| - |W₁||W₂|/N)` as `ε → 0⁺` (`window_cov_tendsto`).
     For `N ≥ 2, ΔV > 0, im D ⊆ 1^⊥`, complementary charges are opposite and have equal
     second moments at positive regulator. The two size formulas sum to `1 / 2` (`complementary_window_identities`).
     If `im D = 1^⊥` and `0 < |W| < N`, applying `windowSuscEps_tendsto` to each window
     gives `χ_W(ε) + χ_{Wᶜ}(ε) → 1 / 2` as `ε → 0⁺`.
   - For `N ≥ 2, ΔV > 0`, `window_extrema` gives the extrema of `windowSuscLim` over
     `1 ≤ M ≤ N` and of `windowVarLim` over `0 ≤ M ≤ N`.

3. **Fixed boundary flux `θ_L ∈ ℝ` vs. free-flux Gaussian average (`#CLAIM-128`, `#CLAIM-130`):**
   - For `N ≥ 1`, `ΔV > 0`, `im D = 1^⊥`, `θ_L ∈ ℝ`, and nonempty `W` (`0 < |W|`), proves (using
     exact finite-`ε` mean `⟨Q_W^{(θ)}⟩_ε = |W| ΔV θ_L` internally) that for every `ε > 0`,
     `χ_W^{conn}(θ_L, ε) = χ_W(ε)` (independent of `θ_L`) and
     `χ_W^{tot}(θ_L, ε) = |W| ΔV θ_L² + χ_W(ε)`, with `ε → 0⁺` limits `(1 / 2)(1 - |W| / N)` and
     `|W| ΔV θ_L² + (1 / 2)(1 - |W| / N)`, specializing at `W = Finset.univ` (`M = N`, `Ω = N ΔV`)
     to `χ_Ω^{conn} = 0` and purely disconnected `χ_Ω^{tot} = Ω θ_L²` for every `ε > 0`
     (`fixedFlux_windowSusc_tendsto`).
   - Proves that integrating `M ΔV θ_L² + windowSuscLim N M` over free flux `θ_L ∈ ℝ` with weight
     `exp(-Ω θ_L²)` (`Ω = N ΔV > 0`, `N ≥ 1`) cancels `-M / (2 N)` identically and yields `1 / 2`
     for every `M : ℕ`, including `1 ≤ M ≤ N` and `M = N` (`freeFlux_windowSusc_eq_half`).

4. **Large-`N` scaling, order-of-limits non-commutativity, continuum refinement, DFT, and rescaling:**
   - In the scaling and rescaling results below, `χ` denotes the explicit size formula.
     It represents a regulator limit for `ΔV > 0`, `im D = 1^⊥` and a window of size
     `1 ≤ M ≤ N`. At `M = 0` the formula is `1/2` and Lean assigns the empty-window ratio zero.
   - Proves fixed-`M` (`N → ∞`, `ΔV > 0`) limits (`C_{ii} → 1/(2ΔV)`, `C_{ij} (i ≠ j) → 0`,
     `χ_W → 1/2`, `χ_W^{tot} → M ΔV θ_L² + 1/2`, `windowSuscLim (N + 1) (N + 1) → 0`), fixed-ratio
     `M_k / N_k → r` limit `χ_{W_k} → (1 - r)/2` (including sublinear `M_k → ∞, M_k / N_k → 0`
     converging to `1/2`, and divergence `χ_{W_k}^{tot} → +∞` when
     `ΔV > 0, θ_L ≠ 0, 1 ≤ N_k, M_k ≤ N_k, M_k → ∞`) (`largeN_scaling_limits`).
   - Proves explicit order-of-limits non-commutativity (`ΔV > 0`): full-volume first
     (`windowSuscLim (N + 1) (N + 1) → 0`) vs. `N → ∞` first (`1/2`), and on the exact same
     contiguous `chainDiv` windows `M_k = k + 1, N_k = (k + 1)² + 1`: fixed-`ε > 0` first
     (`≤ ΔV / (2 M_k ε) → 0`) vs. `ε → 0⁺` first (giving `windowSuscLim ((k + 1)² + 1) (k + 1)`)
     followed by `k → ∞` (`→ 1/2 ≠ 0`) (`limits_do_not_commute`).
   - Proves fixed-volume continuum refinement (`Ω > 0` fixed, `N_k → ∞`, `Δ_k = Ω / N_k`,
     `M_k / N_k → r`): `χ_{W_k} → (1 - r)/2`, `χ_{W_k}^{tot} → r Ω θ_L² + (1 - r)/2` (finite!),
     while `C_{ii} → +∞` and (for `N_k ≠ 0`) `C_{ij} (i ≠ j) = -1/(2Ω)` (constant and negative
     since `Ω > 0`) (`fixed_volume_continuum_refinement`).
   - Proves exact discrete Fourier transform `ΔV ∑_j e^{-2πi k j / N} C_{0,j} = 0` at `k = 0` vs.
     `1 / 2` for every nonzero `k : Fin N` (`0 < k < N`; `N ≥ 1, ΔV > 0`,
     `discrete_fourier_zero_flux`), and exact rescaled
     window-size formulas (`χ₀ > 0, N ≥ 1`) for `α = 1 / √(2 χ₀)` (`χ₀ (1 - M/N)`) vs.
     printed `#EQ-94` `α = 2 / √χ₀` (`(χ₀ / 8) (1 - M/N)`, factor-of-8 discrepancy whenever
     `M < N`) (`rescaled_subvolume_susceptibility`).

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `cpconservation.tex:L1039-L1102`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_203

noncomputable section

open Real Filter Topology Set Finset Matrix MeasureTheory
open Complex (I)
open LeanHEP.Topics.StrongCP.Extensions.T001_198
open scoped Real BigOperators Matrix

/-! ============================================================================
## Section 1: Concrete `N`-Site Open Chain and Closed Cycle (`N ≥ 2`)
============================================================================ -/

/-- The kernel `C_{xy} = (1 / 2)(δ_{xy} / ΔV) - 1 / (2 N ΔV)` on `Fin N`.
For the chain and cycle with `N ≥ 2` and `ΔV > 0`, it gives the `ε → 0⁺` correlator. -/
def zeroFluxCorr (N : ℕ) (dV : ℝ) (x y : Fin N) : ℝ :=
  (1 / 2 : ℝ) * ((if x = y then (1 : ℝ) else 0) / dV) - 1 / (2 * ((N : ℝ) * dV))

/-- Open `N`-site chain incidence matrix `D_chain : Matrix (Fin N) (Fin (N - 1)) ℝ` with `N - 1`
oriented edges `e ↦ (e, e + 1)`: `(D_chain)_{i,e} = δ_{i,e} - δ_{i,e+1}`. -/
def chainDiv (N : ℕ) : Matrix (Fin N) (Fin (N - 1)) ℝ :=
  Matrix.of fun i e => (if i.val = e.val then (1 : ℝ) else 0) -
    (if i.val = e.val + 1 then (1 : ℝ) else 0)

/-- Closed `N`-site periodic cycle forward-difference matrix `D_cycle : Matrix (Fin N) (Fin N) ℝ`:
`(D_cycle L)_i = L_{(i + 1) mod N} - L_i`. -/
def cycleDiv (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => (if j = i + 1 then (1 : ℝ) else 0) - (if j = i then (1 : ℝ) else 0)

/-- At `N = 2`, `chainDiv 2` is the single oriented edge `!![1; -1]` (matching `R001-198`). -/
theorem chainDiv_two : chainDiv 2 = !![(1 : ℝ); -1] := by
  ext i e
  fin_cases i <;> fin_cases e <;> simp [chainDiv]

/-- Explicit action of `chainDiv N` on `L : Fin (N - 1) → ℝ`:
`(if i < N - 1 then L i else 0) - (if 0 < i then L (i - 1) else 0)`
(for `N ≥ 2`: `L 0` at `i = 0`, `L i - L (i - 1)` for `0 < i < N - 1`, and `-L (N - 2)` at
`i = N - 1`; at `N = 1`: `0`). -/
lemma chainDiv_mulVec_apply {N : ℕ} (L : Fin (N - 1) → ℝ) (i : Fin N) :
    (chainDiv N *ᵥ L) i =
      (if h : i.val < N - 1 then L ⟨i.val, h⟩ else 0) -
      (if h : 0 < i.val then L ⟨i.val - 1, by omega⟩ else 0) := by
  simp only [chainDiv, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · simp
      · intro e _ hne
        have : i.val ≠ e.val := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero; intro e _
      have : i.val ≠ e.val := by omega
      simp [this]
  · split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · split_ifs with h
        · ring
        · dsimp at h; omega
      · intro e _ hne
        have : i.val ≠ e.val + 1 := by
          intro h; apply hne; exact Fin.ext (by dsimp; omega)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero; intro e _
      have : i.val ≠ e.val + 1 := by omega
      simp [this]

/-- For every `N ≥ 2`, `im (chainDiv N) = {q : Fin N → ℝ | ∑ i, q i = 0}`. -/
theorem chainDiv_range_iff {N : ℕ} (hN : 2 ≤ N) (q : Fin N → ℝ) :
    (∃ L : Fin (N - 1) → ℝ, chainDiv N *ᵥ L = q) ↔ ∑ i : Fin N, q i = 0 := by
  constructor
  · rintro ⟨L, rfl⟩
    simp only [chainDiv, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin N, (if i.val = e.val then (1 : ℝ) else 0) * L e = L e := by
      rw [Finset.sum_eq_single ⟨e.val, by omega⟩]
      · simp
      · intro i _ hne; have : i.val ≠ e.val := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ i : Fin N, (if i.val = e.val + 1 then (1 : ℝ) else 0) * L e = L e := by
      rw [Finset.sum_eq_single ⟨e.val + 1, by omega⟩]
      · simp
      · intro i _ hne; have : i.val ≠ e.val + 1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, sub_self]
  · intro hsum
    let L : Fin (N - 1) → ℝ := fun e =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val ≤ e.val), q j
    refine ⟨L, funext fun i => ?_⟩
    rw [chainDiv_mulVec_apply]
    by_cases hi0 : i.val = 0
    · have hlt : i.val < N - 1 := by omega
      have hnot : ¬ (0 < i.val) := by omega
      simp only [hlt, hnot, ↓reduceDIte, sub_zero, L]
      rw [Finset.sum_eq_single i]
      · intro j hj hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact absurd (Fin.ext (by omega)) hne
      · intro hi_nmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_nmem
        omega
    · have hpos : 0 < i.val := by omega
      by_cases hilt : i.val < N - 1
      · simp only [hilt, hpos, ↓reduceDIte, L]
        have hsub : Finset.univ.filter (fun j : Fin N => j.val ≤ i.val) =
            insert i (Finset.univ.filter (fun j : Fin N => j.val ≤ i.val - 1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            by_cases hji : j.val = i.val
            · exact Or.inl (Fin.ext hji)
            · exact Or.inr (by omega)
          · rintro (rfl | hj) <;> omega
        have hnotmem : i ∉ Finset.univ.filter (fun j : Fin N => j.val ≤ i.val - 1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hsub, Finset.sum_insert hnotmem]; ring
      · have hilast : i.val = N - 1 := by omega
        simp only [hilt, hpos, ↓reduceDIte, zero_sub, L]
        have hsplit : Finset.univ =
            insert i (Finset.univ.filter (fun j : Fin N => j.val ≤ i.val - 1)) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            true_iff]
          by_cases hji : j.val = i.val
          · exact Or.inl (Fin.ext hji)
          · exact Or.inr (by omega)
        have hnotmem : i ∉ Finset.univ.filter (fun j : Fin N => j.val ≤ i.val - 1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hsplit, Finset.sum_insert hnotmem] at hsum
        linarith

/-- For every `N ≥ 2`, `ker (chainDiv N) = {0}` (open chain has no flat gauge zero mode). -/
theorem chainDiv_ker_trivial {N : ℕ} (hN : 2 ≤ N) (L : Fin (N - 1) → ℝ)
    (hL : chainDiv N *ᵥ L = 0) : L = 0 := by
  have hind : ∀ (k : ℕ) (hk : k < N - 1), L ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := congrFun hL ⟨0, by omega⟩
      rw [chainDiv_mulVec_apply] at h0
      simpa [hk] using h0
    | succ k ih =>
      intro hk
      have hstep := congrFun hL ⟨k + 1, by omega⟩
      rw [chainDiv_mulVec_apply] at hstep
      have hprev := ih (by omega)
      simp only [hk, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Pi.zero_apply] at hstep
      linarith
  funext e
  exact hind e.val e.isLt

/-- Exact tridiagonal Dirichlet Laplacian `D_chainᵀ D_chain` and strict positive definiteness
for every `N ≥ 2`. -/
theorem chainDiv_transpose_mul_self {N : ℕ} (hN : 2 ≤ N) :
    (∀ e f : Fin (N - 1),
      ((chainDiv N)ᵀ * chainDiv N) e f =
        (if e = f then (2 : ℝ) else 0) -
        (if e.val + 1 = f.val then (1 : ℝ) else 0) -
        (if f.val + 1 = e.val then (1 : ℝ) else 0)) ∧
    (∀ L : Fin (N - 1) → ℝ, L ≠ 0 →
      0 < dotProduct L (((chainDiv N)ᵀ * chainDiv N) *ᵥ L)) := by
  constructor
  · intro e f
    simp only [Matrix.mul_apply, Matrix.transpose_apply, chainDiv, Matrix.of_apply]
    have hsplit : ∀ i : Fin N,
        ((if i.val = e.val then (1 : ℝ) else 0) - (if i.val = e.val + 1 then 1 else 0)) *
        ((if i.val = f.val then (1 : ℝ) else 0) - (if i.val = f.val + 1 then 1 else 0)) =
        (if i.val = e.val ∧ i.val = f.val then (1 : ℝ) else 0) +
        (if i.val = e.val + 1 ∧ i.val = f.val + 1 then (1 : ℝ) else 0) -
        (if i.val = e.val ∧ i.val = f.val + 1 then (1 : ℝ) else 0) -
        (if i.val = e.val + 1 ∧ i.val = f.val then (1 : ℝ) else 0) := by
      intro i
      split_ifs <;> first | omega | ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ i : Fin N, (if i.val = e.val ∧ i.val = f.val then (1 : ℝ) else 0) =
        if e = f then 1 else 0 := by
      by_cases hef : e = f
      · subst hef
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single ⟨e.val, by omega⟩]
        · simp
        · intro i _ hne; have : i.val ≠ e.val := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hef, ↓reduceIte]
        apply Finset.sum_eq_zero; intro i _
        have : ¬ (i.val = e.val ∧ i.val = f.val) := fun ⟨h1, h2⟩ => hef (Fin.ext (by omega))
        simp [this]
    have hs2 : ∑ i : Fin N, (if i.val = e.val + 1 ∧ i.val = f.val + 1 then (1 : ℝ) else 0) =
        if e = f then 1 else 0 := by
      by_cases hef : e = f
      · subst hef
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single ⟨e.val + 1, by omega⟩]
        · simp
        · intro i _ hne; have : i.val ≠ e.val + 1 := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hef, ↓reduceIte]
        apply Finset.sum_eq_zero; intro i _
        have : ¬ (i.val = e.val + 1 ∧ i.val = f.val + 1) :=
          fun ⟨h1, h2⟩ => hef (Fin.ext (by omega))
        simp [this]
    have hs3 : ∑ i : Fin N, (if i.val = e.val ∧ i.val = f.val + 1 then (1 : ℝ) else 0) =
        if f.val + 1 = e.val then 1 else 0 := by
      by_cases hfe : f.val + 1 = e.val
      · simp only [hfe, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨e.val, by omega⟩]
        · simp
        · intro i _ hne; have : i.val ≠ e.val := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hfe, ↓reduceIte]
        apply Finset.sum_eq_zero; intro i _
        have : ¬ (i.val = e.val ∧ i.val = f.val + 1) := fun ⟨h1, h2⟩ => hfe (by omega)
        simp [this]
    have hs4 : ∑ i : Fin N, (if i.val = e.val + 1 ∧ i.val = f.val then (1 : ℝ) else 0) =
        if e.val + 1 = f.val then 1 else 0 := by
      by_cases hef : e.val + 1 = f.val
      · simp only [hef, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨f.val, by omega⟩]
        · simp
        · intro i _ hne; have : i.val ≠ f.val := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hef, ↓reduceIte]
        apply Finset.sum_eq_zero; intro i _
        have : ¬ (i.val = e.val + 1 ∧ i.val = f.val) := fun ⟨h1, h2⟩ => hef (by omega)
        simp [this]
    rw [hs1, hs2, hs3, hs4]
    split_ifs <;> ring
  · intro L hL
    have hq : chainDiv N *ᵥ L ≠ 0 := fun h0 => hL (chainDiv_ker_trivial hN L h0)
    have hquad : dotProduct L (((chainDiv N)ᵀ * chainDiv N) *ᵥ L) =
        dotProduct (chainDiv N *ᵥ L) (chainDiv N *ᵥ L) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    rw [hquad]
    obtain ⟨i, hi⟩ : ∃ i : Fin N, (chainDiv N *ᵥ L) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hq (funext hall)
    calc 0 < (chainDiv N *ᵥ L) i * (chainDiv N *ᵥ L) i := mul_self_pos.mpr hi
      _ ≤ ∑ j : Fin N, (chainDiv N *ᵥ L) j * (chainDiv N *ᵥ L) j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- Reusable integrability helper for quadratic Gaussian moments `L a * L b * exp(-⟨L, A L⟩)`
under any symmetric positive-definite matrix `A`. -/
lemma integrable_quad_posDef {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hH : A.IsHermitian) (hpos : ∀ k, 0 < hH.eigenvalues k) (a b : Fin M) :
    Integrable (fun L : Fin M → ℝ => L a * L b * Real.exp (-dotProduct L (A *ᵥ L))) := by
  let Q : Matrix (Fin M) (Fin M) ℝ := hH.eigenvectorUnitary
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hQQt : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hmp := measurePreserving_mulVec_orthogonal hQtQ
  let hme := orthogonalMeasurableEquiv hQtQ hQQt
  rw [← hmp.integrable_comp_emb hme.measurableEmbedding]
  have hquad := quad_form_eigenbasis hH
  have hcomp : ((fun L : Fin M → ℝ =>
      L a * L b * Real.exp (-dotProduct L (A *ᵥ L))) ∘ fun u => Q *ᵥ u) =
      fun u => ∑ i : Fin M, ∑ j : Fin M,
        (Q a i * Q b j) * (u i * u j * Real.exp (-∑ k, hH.eigenvalues k * u k ^ 2)) := by
    funext u
    change (∑ i : Fin M, Q a i * u i) * (∑ j : Fin M, Q b j * u j) *
        Real.exp (-dotProduct (Q *ᵥ u) (A *ᵥ (Q *ᵥ u))) = _
    rw [hquad u, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hcomp]
  exact integrable_sum_fin Finset.univ fun i _ =>
    integrable_sum_fin Finset.univ fun j _ =>
      (integrable_diag_gaussian_two hpos i j).const_mul _

/-- Reusable integrability helper for `(D *ᵥ L) x * (D *ᵥ L) y * exp(-⟨L, A L⟩)` under any
symmetric positive-definite `A`. -/
lemma integrable_mulVec_pair_posDef {N M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hH : A.IsHermitian) (hpos : ∀ k, 0 < hH.eigenvalues k)
    (D : Matrix (Fin N) (Fin M) ℝ) (x y : Fin N) :
    Integrable (fun L : Fin M → ℝ =>
      (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (A *ᵥ L))) := by
  have hexp : (fun L : Fin M → ℝ =>
      (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (A *ᵥ L))) =
      fun L => ∑ a : Fin M, ∑ b : Fin M,
        (D x a * D y b) * (L a * L b * Real.exp (-dotProduct L (A *ᵥ L))) := by
    funext L
    change (∑ a : Fin M, D x a * L a) * (∑ b : Fin M, D y b * L b) *
        Real.exp (-dotProduct L (A *ᵥ L)) = _
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hexp]
  exact integrable_sum_fin Finset.univ fun a _ =>
    integrable_sum_fin Finset.univ fun b _ =>
      (integrable_quad_posDef hH hpos a b).const_mul _

/-- **Direct unregularized (`ε = 0`) Gaussian correlator on the open chain `chainDiv N`:**
Because `ker (chainDiv N) = {0}`, for every `N ≥ 2` and `ΔV > 0`, the unregularized action
`divActionEps dV 0 (chainDiv N) L = ΔV ‖D_chain L‖²` is strictly positive definite, its partition
function `Z_0 > 0` converges directly at `ε = 0`, and its exact `ε = 0` correlator equals
`zeroFluxCorr N dV x y = (1/2)(δ_{xy}/ΔV) - 1/(2 N ΔV)` without taking any regulator limit. -/
theorem chainDiv_eps_zero_correlator {N : ℕ} (hN : 2 ≤ N) {dV : ℝ} (hdV : 0 < dV)
    (x y : Fin N) :
    (0 < ∫ L : Fin (N - 1) → ℝ, Real.exp (-divActionEps dV 0 (chainDiv N) L)) ∧
    (∫ L : Fin (N - 1) → ℝ, (chainDiv N *ᵥ L) x * (chainDiv N *ᵥ L) y *
        Real.exp (-divActionEps dV 0 (chainDiv N) L)) /
      (∫ L : Fin (N - 1) → ℝ, Real.exp (-divActionEps dV 0 (chainDiv N) L)) =
      zeroFluxCorr N dV x y := by
  set D := chainDiv N
  set A := divOpEps dV 0 D
  have hA : A.IsHermitian := divOpEps_isHermitian dV 0 D
  have hApos : ∀ k : Fin (N - 1), 0 < hA.eigenvalues k := by
    intro k
    have hev := hA.eigenvalues_eq k
    set v : Fin (N - 1) → ℝ := ⇑(hA.eigenvectorBasis k)
    have hv_norm : dotProduct v v = 1 := by
      have h1 := hA.eigenvectorBasis.orthonormal.1 k
      rw [EuclideanSpace.norm_eq] at h1
      have hsq := congrArg (fun r => r ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simpa [dotProduct, v, sq, Real.norm_eq_abs, sq_abs] using hsq
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, zero_dotProduct] at hv_norm; norm_num at hv_norm
    have hev' : hA.eigenvalues k = dotProduct v (A *ᵥ v) := by simpa [v] using hev
    rw [hev']
    have hAeq : A = dV • (Dᵀ * D) := by simp [A, divOpEps]
    rw [hAeq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hdV ((chainDiv_transpose_mul_self hN).2 v hv_ne)
  obtain ⟨_, hZpos, _, hcov, _, hAinv_r⟩ := gaussian_moments_posDef hA hApos
  set Ainv : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
    (hA.eigenvectorUnitary : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) *
      Matrix.diagonal (fun k => (hA.eigenvalues k)⁻¹) *
      (hA.eigenvectorUnitary : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ)ᵀ
  simp_rw [divActionEps_eq_quad]
  refine ⟨hZpos, ?_⟩
  have hexpand : (fun L : Fin (N - 1) → ℝ =>
      (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (A *ᵥ L))) =
      fun L => ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
        (D x a * D y b) * (L a * L b * Real.exp (-dotProduct L (A *ᵥ L))) := by
    funext L
    change (∑ a, D x a * L a) * (∑ b, D y b * L b) * Real.exp (-dotProduct L (A *ᵥ L)) = _
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hexpand, integral_sum_fin Finset.univ fun a _ =>
    integrable_sum_fin Finset.univ fun b _ => (integrable_quad_posDef hA hApos a b).const_mul _]
  simp_rw [integral_sum_fin Finset.univ fun b _ =>
    (integrable_quad_posDef hA hApos _ b).const_mul _, integral_const_mul]
  rw [Finset.sum_div]
  have hdiv : ∀ a b : Fin (N - 1),
      (D x a * D y b * ∫ L : Fin (N - 1) → ℝ, L a * L b * Real.exp (-dotProduct L (A *ᵥ L))) /
        (∫ L : Fin (N - 1) → ℝ, Real.exp (-dotProduct L (A *ᵥ L))) =
      D x a * D y b * ((1 / 2) * Ainv a b) := fun a b => by
    rw [mul_div_assoc, hcov a b]
  have hsum_eq :
      ∑ a : Fin (N - 1),
        (∑ b : Fin (N - 1), D x a * D y b *
          ∫ L : Fin (N - 1) → ℝ, L a * L b * Real.exp (-dotProduct L (A *ᵥ L))) /
          (∫ L : Fin (N - 1) → ℝ, Real.exp (-dotProduct L (A *ᵥ L))) =
      ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), D x a * D y b * ((1 / 2) * Ainv a b) := by
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => hdiv a b
  rw [hsum_eq]
  have hmat : ∑ a : Fin (N - 1), ∑ b : Fin (N - 1), D x a * D y b * ((1 / 2) * Ainv a b) =
      (1 / 2) * (D * Ainv * Dᵀ) x y := by
    have hrhs : (D * Ainv * Dᵀ) x y = ∑ b : Fin (N - 1), (∑ a : Fin (N - 1), D x a * Ainv a b) * D y b := by
      rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro b _
      rw [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hrhs]
    trans (1 / 2) * ∑ b : Fin (N - 1), ∑ a : Fin (N - 1), D x a * Ainv a b * D y b
    · rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _; ring
    · congr 1
      apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul]
  rw [hmat]
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) - 1 / (N : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hDAD : D * Ainv * Dᵀ = (1 / dV) • P := by
    have hvec : ∀ v : Fin N → ℝ, (D * Ainv * Dᵀ) *ᵥ v = ((1 / dV) • P) *ᵥ v := by
      intro v
      let c : ℝ := (∑ i : Fin N, v i) / (N : ℝ)
      let v0 : Fin N → ℝ := P *ᵥ v
      have hv0_sum : ∑ i : Fin N, v0 i = 0 := by
        simp only [v0, P, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, one_mul,
          zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        field_simp [hNpos.ne']
        ring
      have hv_split : v = v0 + fun _ => c := by
        funext i
        simp only [Pi.add_apply, v0, P, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
          ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, c]
        rw [← Finset.mul_sum]; ring
      obtain ⟨L, hL⟩ := (chainDiv_range_iff hN v0).mpr hv0_sum
      have hDt_const : Dᵀ *ᵥ (fun _ : Fin N => c) = 0 := by
        funext e
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, D, chainDiv, Matrix.of_apply,
          sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
        have h1 : ∑ i : Fin N, (if i.val = e.val then (1 : ℝ) else 0) * c = c := by
          rw [Finset.sum_eq_single ⟨e.val, by omega⟩]
          · simp
          · intro i _ hne; have : i.val ≠ e.val := fun h => hne (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ i : Fin N, (if i.val = e.val + 1 then (1 : ℝ) else 0) * c = c := by
          rw [Finset.sum_eq_single ⟨e.val + 1, by omega⟩]
          · simp
          · intro i _ hne; have : i.val ≠ e.val + 1 := fun h => hne (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2, sub_self]
      have hP_const : P *ᵥ (fun _ : Fin N => c) = 0 := by
        funext i
        simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, one_mul,
          zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
        field_simp [hNpos.ne']; ring
      have hP_v0 : P *ᵥ v0 = v0 := by
        funext i
        simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, one_mul,
          zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [← Finset.mul_sum, hv0_sum, mul_zero, sub_zero]
      have hA_eq : A = dV • (Dᵀ * D) := by simp [A, divOpEps]
      have hDAD_v0 : (D * Ainv * Dᵀ) *ᵥ v0 = (1 / dV) • v0 := by
        rw [← hL]
        change (D * Ainv * Dᵀ) *ᵥ (D *ᵥ L) = (1 / dV) • (D *ᵥ L)
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec L Dᵀ D]
        have h1 : Ainv *ᵥ ((Dᵀ * D) *ᵥ L) = (1 / dV) • L := by
          have h2 : (Dᵀ * D) *ᵥ L = (1 / dV) • (A *ᵥ L) := by
            rw [hA_eq, Matrix.smul_mulVec, smul_smul, one_div_mul_cancel hdV.ne', one_smul]
          rw [h2, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAinv_r, Matrix.one_mulVec]
        rw [h1, Matrix.mulVec_smul]
      rw [hv_split, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_add, hP_v0, hP_const,
        add_zero, hDAD_v0]
      have h0 : (D * Ainv * Dᵀ) *ᵥ (fun _ : Fin N => c) = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDt_const,
          Matrix.mulVec_zero, Matrix.mulVec_zero]
      rw [h0, add_zero]
    ext i j
    have hv := congrFun (hvec (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv
  rw [hDAD]
  simp only [Matrix.smul_apply, smul_eq_mul, P, Matrix.of_apply, zeroFluxCorr]
  field_simp [hdV.ne', hNpos.ne']

/-- Exact image and kernel of the closed `N`-site cycle `cycleDiv N` (`N ≥ 2`):
(1) `im (cycleDiv N) = {q : Fin N → ℝ | ∑ i, q i = 0}`;
(2) `ker (cycleDiv N) = span{1}` (constant vectors);
(3) hence `divOpEps dV 0 (cycleDiv N)` is singular (vanishes on the nonzero constant vector `1`),
    showing why a regulator `ε > 0` is required on the cycle even though `chainDiv N` already
    converges at `ε = 0`. -/
theorem cycleDiv_range_and_ker {N : ℕ} (hN : 2 ≤ N) [NeZero N] :
    (∀ q : Fin N → ℝ, (∃ L : Fin N → ℝ, cycleDiv N *ᵥ L = q) ↔ ∑ i : Fin N, q i = 0) ∧
    (∀ L : Fin N → ℝ, cycleDiv N *ᵥ L = 0 ↔ ∀ i j : Fin N, L i = L j) ∧
    (∀ dV : ℝ, (fun _ : Fin N => (1 : ℝ)) ≠ 0 ∧
      divOpEps dV 0 (cycleDiv N) *ᵥ (fun _ : Fin N => (1 : ℝ)) = 0) := by
  have hact : ∀ (L : Fin N → ℝ) (i : Fin N), (cycleDiv N *ᵥ L) i = L (i + 1) - L i := by
    intro L i
    simp only [cycleDiv, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hrange : ∀ q : Fin N → ℝ,
      (∃ L : Fin N → ℝ, cycleDiv N *ᵥ L = q) ↔ ∑ i : Fin N, q i = 0 := by
    intro q
    constructor
    · rintro ⟨L, rfl⟩
      simp_rw [hact, Finset.sum_sub_distrib]
      have hshift : ∑ i : Fin N, L (i + 1) = ∑ i : Fin N, L i := by
        let e : Fin N ≃ Fin N :=
          { toFun := fun i => i + 1
            invFun := fun i => i - 1
            left_inv := fun i => add_sub_cancel_right i 1
            right_inv := fun i => sub_add_cancel i 1 }
        exact Fintype.sum_equiv e _ _ fun _ => rfl
      rw [hshift, sub_self]
    · intro hsum
      let L : Fin N → ℝ := fun i =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < i.val), q j
      refine ⟨L, funext fun i => ?_⟩
      rw [hact]
      have h1val : (1 : Fin N).val = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      by_cases hilast : i.val + 1 < N
      · have hsucc_val : (i + 1).val = i.val + 1 := by
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hilast]
        have hsub : Finset.univ.filter (fun j : Fin N => j.val < (i + 1).val) =
            insert i (Finset.univ.filter (fun j : Fin N => j.val < i.val)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            hsucc_val]
          constructor
          · intro hj
            by_cases hji : j.val = i.val
            · exact Or.inl (Fin.ext hji)
            · exact Or.inr (by omega)
          · rintro (rfl | hj) <;> omega
        have hnotmem : i ∉ Finset.univ.filter (fun j : Fin N => j.val < i.val) := by
          simp
        simp only [L, hsub, Finset.sum_insert hnotmem]
        ring
      · have hiN : i.val = N - 1 := by omega
        have hsucc0 : (i + 1).val = 0 := by
          rw [Fin.val_add, h1val, show i.val + 1 = N by omega, Nat.mod_self]
        have hempty : Finset.univ.filter (fun j : Fin N => j.val < (i + 1).val) = ∅ := by
          ext j; simp [hsucc0]
        have hsplit : Finset.univ =
            insert i (Finset.univ.filter (fun j : Fin N => j.val < i.val)) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            true_iff]
          by_cases hji : j.val = i.val
          · exact Or.inl (Fin.ext hji)
          · exact Or.inr (by omega)
        have hnotmem : i ∉ Finset.univ.filter (fun j : Fin N => j.val < i.val) := by simp
        rw [hsplit, Finset.sum_insert hnotmem] at hsum
        simp only [L, hempty, Finset.sum_empty]
        linarith
  have hker : ∀ L : Fin N → ℝ, cycleDiv N *ᵥ L = 0 ↔ ∀ i j : Fin N, L i = L j := by
    intro L
    constructor
    · intro h0
      have hstep : ∀ i : Fin N, L (i + 1) = L i := fun i => by
        have hi := congrFun h0 i
        rw [hact] at hi; simp only [Pi.zero_apply] at hi; linarith
      have hind : ∀ (k : ℕ) (hk : k < N), L ⟨k, hk⟩ = L ⟨0, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have h1val : (1 : Fin N).val = 1 := by
            rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
          have hidx : (⟨k, by omega⟩ : Fin N) + 1 = ⟨k + 1, hk⟩ := by
            apply Fin.ext; rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hk]
          rw [← hidx, hstep, ih (by omega)]
      intro i j
      rw [hind i.val i.isLt, hind j.val j.isLt]
    · intro hc
      funext i; rw [hact, hc (i + 1) i, sub_self]; rfl
  refine ⟨hrange, hker, fun dV => ⟨?_, ?_⟩⟩
  · intro h0
    have h1 := congrFun h0 ⟨0, by omega⟩
    norm_num at h1
  · have hc0 : cycleDiv N *ᵥ (fun _ : Fin N => (1 : ℝ)) = 0 :=
      (hker (fun _ => 1)).mpr fun _ _ => rfl
    simp [divOpEps, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hc0]

/-- Exact `ε → 0⁺` site-to-site correlator for the `N`-site open chain (`N ≥ 2, ΔV > 0`), with
explicit strictly positive diagonal `(N - 1)/(2 N ΔV)` and strictly negative off-diagonal
`-1/(2 N ΔV)`. -/
theorem chainDiv_correlator_tendsto {N : ℕ} (hN : 2 ≤ N) {dV : ℝ} (hdV : 0 < dV)
    (x y : Fin N) :
    Tendsto
      (fun eps : ℝ =>
        (∫ L : Fin (N - 1) → ℝ,
            (chainDiv N *ᵥ L) x * (chainDiv N *ᵥ L) y * Real.exp (-divActionEps dV eps (chainDiv N) L)) /
          (∫ L : Fin (N - 1) → ℝ, Real.exp (-divActionEps dV eps (chainDiv N) L)))
      (𝓝[>] 0) (𝓝 (zeroFluxCorr N dV x y)) ∧
    (x = y → zeroFluxCorr N dV x y = ((N : ℝ) - 1) / (2 * (N : ℝ) * dV) ∧
      0 < zeroFluxCorr N dV x y) ∧
    (x ≠ y → zeroFluxCorr N dV x y = -(1 / (2 * (N : ℝ) * dV)) ∧
      zeroFluxCorr N dV x y < 0) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨gaussian_div_correlator_zero_flux (by omega) hdV (chainDiv N) (chainDiv_range_iff hN) x y,
    ?_, ?_⟩
  · intro hxy
    have heq : zeroFluxCorr N dV x y = ((N : ℝ) - 1) / (2 * (N : ℝ) * dV) := by
      simp only [zeroFluxCorr, hxy, ↓reduceIte]; field_simp [hdV.ne', hNpos.ne']
    exact ⟨heq, by rw [heq]; exact div_pos (by linarith) (by positivity)⟩
  · intro hxy
    have heq : zeroFluxCorr N dV x y = -(1 / (2 * (N : ℝ) * dV)) := by
      simp only [zeroFluxCorr, hxy, ↓reduceIte]; ring
    exact ⟨heq, by rw [heq]; exact neg_neg_of_pos (by positivity)⟩

/-- Exact `ε → 0⁺` site-to-site correlator for the `N`-site closed cycle (`N ≥ 2, ΔV > 0`),
matching `chainDiv_correlator_tendsto` identically despite the constant zero mode. -/
theorem cycleDiv_correlator_tendsto {N : ℕ} (hN : 2 ≤ N) [NeZero N] {dV : ℝ} (hdV : 0 < dV)
    (x y : Fin N) :
    Tendsto
      (fun eps : ℝ =>
        (∫ L : Fin N → ℝ,
            (cycleDiv N *ᵥ L) x * (cycleDiv N *ᵥ L) y * Real.exp (-divActionEps dV eps (cycleDiv N) L)) /
          (∫ L : Fin N → ℝ, Real.exp (-divActionEps dV eps (cycleDiv N) L)))
      (𝓝[>] 0) (𝓝 (zeroFluxCorr N dV x y)) :=
  gaussian_div_correlator_zero_flux (by omega) hdV (cycleDiv N) (cycleDiv_range_and_ker hN).1 x y

/-! ============================================================================
## Section 2: Finite-`ε` & `ε → 0⁺` Window Susceptibility, Monotonicity & Extrema
============================================================================ -/

/-- Integrated charge `Q_W(q) = ΔV ∑_{i ∈ W} q_i` on a site window `W ⊆ Fin N`. -/
def windowCharge {N : ℕ} (dV : ℝ) (q : Fin N → ℝ) (W : Finset (Fin N)) : ℝ :=
  dV * ∑ i ∈ W, q i

/-- Regularized two-window covariance `⟨Q_{W₁} Q_{W₂}⟩_ε` under `divActionEps dV eps D`. -/
def windowCovEps {N M : ℕ} (dV eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (W₁ W₂ : Finset (Fin N)) : ℝ :=
  (∫ L : Fin M → ℝ,
      windowCharge dV (D *ᵥ L) W₁ * windowCharge dV (D *ᵥ L) W₂ *
        Real.exp (-divActionEps dV eps D L)) /
    (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L))

/-- Regularized window second moment `⟨Q_W²⟩_ε = windowCovEps dV eps D W W`. -/
def windowSecondMomentEps {N M : ℕ} (dV eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (W : Finset (Fin N)) : ℝ :=
  windowCovEps dV eps D W W

/-- Regularized subvolume susceptibility `χ_W(ε) = ⟨Q_W²⟩_ε / (|W| ΔV)`. -/
def windowSuscEps {N M : ℕ} (dV eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (W : Finset (Fin N)) : ℝ :=
  windowSecondMomentEps dV eps D W / ((W.card : ℝ) * dV)

/-- The size formula `ΔV M (N - M) / (2 N)` for the limiting second moment in
`windowSuscEps_tendsto` (`N ≥ 1`, `ΔV > 0`, `im D = 1^⊥`, `0 < M = |W|`). -/
def windowVarLim (N : ℕ) (dV : ℝ) (M : ℕ) : ℝ :=
  dV * (M : ℝ) * ((N : ℝ) - (M : ℝ)) / (2 * (N : ℝ))

/-- The window-size formula `(1 / 2) (1 - M / N)`. For `N ≥ 1`, `ΔV > 0` and
`im D = 1^⊥`, it gives the `ε → 0⁺` susceptibility of a window of size `M > 0`
by `windowSuscEps_tendsto`. -/
def windowSuscLim (N M : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 - (M : ℝ) / (N : ℝ))

/-- Initial window `{i : Fin N | i.val < M}`. It has size `M` when `M ≤ N`. -/
def initWindow (N M : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => i.val < M

lemma initWindow_card {N M : ℕ} (hMN : M ≤ N) : (initWindow N M).card = M := by
  have hbij : (initWindow N M).card = (Finset.univ : Finset (Fin M)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact Fin.ext (congrArg (fun x : Fin M => x.val) hab)
    · intro j _; exact ⟨⟨j.val, by omega⟩, by simp [initWindow], Fin.ext rfl⟩
  simpa using hbij

/-- Exact finite-`ε` spectral expansion of `windowCovEps` (`ΔV > 0, ε > 0`) via `cellOp dV D`. -/
theorem windowCovEps_eq_spectral {N M : ℕ} {dV eps : ℝ} (hdV : 0 < dV) (heps : 0 < eps)
    (D : Matrix (Fin N) (Fin M) ℝ) (W₁ W₂ : Finset (Fin N)) :
    windowCovEps dV eps D W₁ W₂ =
      (dV / 2) *
        ∑ k : Fin N,
          ((cellOp_isHermitian dV D).eigenvalues k /
            ((cellOp_isHermitian dV D).eigenvalues k + eps)) *
          (∑ i ∈ W₁, ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) i k) *
          (∑ j ∈ W₂, ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) j k) := by
  have hA := divOpEps_isHermitian dV eps D
  have hApos := divOpEps_eigenvalues_pos hdV.le heps D
  have hint : ∀ x y : Fin N,
      Integrable (fun L : Fin M → ℝ =>
        (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-divActionEps dV eps D L)) := by
    intro x y
    simp_rw [divActionEps_eq_quad]
    exact integrable_mulVec_pair_posDef hA hApos D x y
  unfold windowCovEps windowCharge
  have hexpand : (fun L : Fin M → ℝ =>
      dV * (∑ i ∈ W₁, (D *ᵥ L) i) * (dV * ∑ j ∈ W₂, (D *ᵥ L) j) *
        Real.exp (-divActionEps dV eps D L)) =
      fun L => dV ^ 2 * ∑ i ∈ W₁, ∑ j ∈ W₂,
        ((D *ᵥ L) i * (D *ᵥ L) j * Real.exp (-divActionEps dV eps D L)) := by
    funext L
    rw [show dV * (∑ i ∈ W₁, (D *ᵥ L) i) * (dV * ∑ j ∈ W₂, (D *ᵥ L) j) *
          Real.exp (-divActionEps dV eps D L) =
        dV ^ 2 * ((∑ i ∈ W₁, (D *ᵥ L) i) * (∑ j ∈ W₂, (D *ᵥ L) j) *
          Real.exp (-divActionEps dV eps D L)) by ring]
    congr 1
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]
  rw [hexpand, integral_const_mul, integral_sum_fin W₁ fun i _ =>
    integrable_sum_fin W₂ fun j _ => hint i j]
  simp_rw [integral_sum_fin W₂ fun j _ => hint _ j]
  rw [mul_div_assoc, Finset.sum_div]
  simp_rw [Finset.sum_div, gaussian_div_correlator_eps hdV heps D]
  set μ := (cellOp_isHermitian dV D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian dV D).eigenvectorUnitary
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, show dV ^ 2 * (1 / (2 * dV)) = dV / 2 by field_simp [hdV.ne']]
  congr 1
  trans ∑ i ∈ W₁, ∑ k : Fin N,
      (μ k / (μ k + eps)) * U i k * ∑ j ∈ W₂, U j k
  · apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Exact finite-`ε` spectral expansion of `windowSecondMomentEps` (`ΔV > 0, ε > 0`). -/
theorem windowSecondMomentEps_eq_spectral {N M : ℕ} {dV eps : ℝ} (hdV : 0 < dV) (heps : 0 < eps)
    (D : Matrix (Fin N) (Fin M) ℝ) (W : Finset (Fin N)) :
    windowSecondMomentEps dV eps D W =
      (dV / 2) *
        ∑ k : Fin N,
          ((cellOp_isHermitian dV D).eigenvalues k /
            ((cellOp_isHermitian dV D).eigenvalues k + eps)) *
          (∑ i ∈ W, ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) i k) ^ 2 := by
  unfold windowSecondMomentEps
  rw [windowCovEps_eq_spectral hdV heps D W W]
  congr 1; apply Finset.sum_congr rfl; intro k _; ring

/-- **Exact full-volume vanishing:** whenever `im D ⊆ 1^⊥` (`∀ L, ∑ i, (D *ᵥ L) i = 0`), the
full-volume charge `Q_{univ}(D L)` vanishes identically in `L`, so `windowSecondMomentEps` and
`windowSuscEps` on `Finset.univ` equal `0` for all `dV, eps : ℝ` (non-degenerately with `Z > 0`
and `N ΔV > 0` whenever `N ≥ 1`, `ΔV > 0`, `ε > 0`). -/
theorem fullVolume_windowSuscEps_eq_zero {N M : ℕ} (dV eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm : ∀ L : Fin M → ℝ, ∑ i : Fin N, (D *ᵥ L) i = 0) :
    (∀ L : Fin M → ℝ, windowCharge dV (D *ᵥ L) Finset.univ = 0) ∧
    windowSecondMomentEps dV eps D Finset.univ = 0 ∧
    windowSuscEps dV eps D Finset.univ = 0 := by
  have hQ : ∀ L : Fin M → ℝ, windowCharge dV (D *ᵥ L) Finset.univ = 0 := fun L => by
    simp [windowCharge, hIm L]
  have h2 : windowSecondMomentEps dV eps D Finset.univ = 0 := by
    simp [windowSecondMomentEps, windowCovEps, hQ]
  exact ⟨hQ, h2, by simp [windowSuscEps, h2]⟩

/-- Helper: for `N ≥ 1`, `ΔV > 0`, and `im D = 1^⊥` (proving `projImDiv dV D = I - (1/N) 1 1ᵀ`
internally), the sum of squared projections of `1_W` onto the nonzero eigenspace of `cellOp dV D`
equals `|W|(1 - |W|/N)`. -/
lemma window_proj_sum_sq {N M : ℕ} (hN : 0 < N) {dV : ℝ} (hdV : 0 < dV)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0)
    (W : Finset (Fin N)) :
    ∑ k : Fin N,
      (if (cellOp_isHermitian dV D).eigenvalues k = 0 then (0 : ℝ) else 1) *
      (∑ i ∈ W, ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) i k) ^ 2 =
      (W.card : ℝ) * (1 - (W.card : ℝ) / (N : ℝ)) := by
  let Q : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) - 1 / (N : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hP : projImDiv dV D = Q := by
    apply projImDiv_unique hdV D Q
    · intro L
      have hsum : ∑ z : Fin N, (D *ᵥ L) z = 0 := (hIm_eq (D *ᵥ L)).mp ⟨L, rfl⟩
      funext i
      change ∑ z : Fin N, ((if i = z then (1 : ℝ) else 0) - 1 / (N : ℝ)) * (D *ᵥ L) z = (D *ᵥ L) i
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rw [← Finset.mul_sum, hsum, mul_zero, sub_zero]
    · intro w hw
      have hconst : ∀ i j : Fin N, w i = w j := by
        intro i j
        let q : Fin N → ℝ := fun z => (if z = i then 1 else 0) - (if z = j then 1 else 0)
        have hq0 : ∑ z : Fin N, q z = 0 := by simp [q, Finset.sum_sub_distrib]
        obtain ⟨L, hL⟩ := (hIm_eq q).mpr hq0
        have h0 : dotProduct q w = 0 := by
          rw [← hL, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            hw, zero_dotProduct]
        have hval : dotProduct q w = w i - w j := by
          simp [q, dotProduct, sub_mul, Finset.sum_sub_distrib]
        linarith
      funext i
      simp only [Q, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, one_mul,
        zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have hsumw : ∑ z : Fin N, 1 / (N : ℝ) * w z = w i := by
        have hcongr : ∑ z : Fin N, 1 / (N : ℝ) * w z = ∑ _z : Fin N, 1 / (N : ℝ) * w i :=
          Finset.sum_congr rfl fun z _ => by rw [hconst z i]
        rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']
      rw [hsumw, sub_self]; rfl
  set μ := (cellOp_isHermitian dV D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian dV D).eigenvectorUnitary
  have hLHS : ∑ i ∈ W, ∑ j ∈ W, projImDiv dV D i j =
      ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * (∑ i ∈ W, U i k) ^ 2 := by
    have hent : ∀ i j : Fin N, projImDiv dV D i j =
        ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * U i k * U j k := by
      intro i j
      simp only [projImDiv, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.transpose_apply, μ, U]
      apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
    simp_rw [hent]
    trans ∑ i ∈ W, ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * U i k * ∑ j ∈ W, U j k
    · apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
  have hRHS : ∑ i ∈ W, ∑ j ∈ W, Q i j = (W.card : ℝ) * (1 - (W.card : ℝ) / (N : ℝ)) := by
    simp only [Q, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hdiag : ∑ i ∈ W, ∑ j ∈ W, (if i = j then (1 : ℝ) else 0) = (W.card : ℝ) := by
      have hinner : ∀ i ∈ W, ∑ j ∈ W, (if i = j then (1 : ℝ) else 0) = (1 : ℝ) := fun i hi => by
        simp [hi]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hdiag]; ring
  rw [← hLHS, hP, hRHS]

/-- **Finite-`ε` positivity, strict monotonicity, spectral error bounds, and boundary-edge bound
for `windowSuscEps`:** for `N ≥ 2`, `ΔV > 0`, `im D = 1^⊥`, and any proper nonempty window `W`
(`0 < W.card < N`):
1. `0 < windowSuscEps dV eps D W < windowSuscLim N W.card` for every `ε > 0`;
2. `windowSuscEps` is strictly decreasing in `ε > 0`;
3. Boundary-edge large-`ε` bound: `windowSuscEps ≤ (ΔV / (2 |W| ε)) ‖Dᵀ 1_W‖²` for every `ε > 0`;
4. Spectral small-`ε` bound: for every `ε > 0` and `0 < lamMin` bounding all nonzero eigenvalues
   of `cellOp dV D` below, `windowSuscLim * (lamMin / (lamMin + ε)) ≤ windowSuscEps` and
   `windowSuscLim - windowSuscEps ≤ windowSuscLim * (ε / (lamMin + ε))`. -/
theorem windowSuscEps_strictAnti_and_bounds {N M : ℕ} (hN : 2 ≤ N) {dV : ℝ} (hdV : 0 < dV)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0)
    (W : Finset (Fin N)) (hWpos : 0 < W.card) (hWlt : W.card < N) :
    let indW : Fin N → ℝ := fun i => if i ∈ W then 1 else 0
    (∀ eps : ℝ, 0 < eps →
      0 < windowSuscEps dV eps D W ∧ windowSuscEps dV eps D W < windowSuscLim N W.card) ∧
    (∀ eps₁ eps₂ : ℝ, 0 < eps₁ → eps₁ < eps₂ →
      windowSuscEps dV eps₂ D W < windowSuscEps dV eps₁ D W) ∧
    (∀ eps : ℝ, 0 < eps →
      windowSuscEps dV eps D W ≤
        (dV / (2 * (W.card : ℝ) * eps)) * dotProduct (Dᵀ *ᵥ indW) (Dᵀ *ᵥ indW)) ∧
    (∀ lamMin eps : ℝ, 0 < lamMin → 0 < eps →
      (∀ k : Fin N, (cellOp_isHermitian dV D).eigenvalues k ≠ 0 →
        lamMin ≤ (cellOp_isHermitian dV D).eigenvalues k) →
      windowSuscLim N W.card * (lamMin / (lamMin + eps)) ≤ windowSuscEps dV eps D W ∧
      windowSuscLim N W.card - windowSuscEps dV eps D W ≤
        windowSuscLim N W.card * (eps / (lamMin + eps))) := by
  intro indW
  set μ := (cellOp_isHermitian dV D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian dV D).eigenvectorUnitary
  have hμnonneg : ∀ k : Fin N, 0 ≤ μ k := cellOp_eigenvalues_nonneg hdV.le D
  have hWcard : (0 : ℝ) < W.card := Nat.cast_pos.mpr hWpos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hWltR : (W.card : ℝ) < N := by exact_mod_cast hWlt
  have hproj : ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * (∑ i ∈ W, U i k) ^ 2 =
      (W.card : ℝ) * (1 - (W.card : ℝ) / (N : ℝ)) :=
    window_proj_sum_sq (by omega) hdV D hIm_eq W
  have hproj_pos : 0 < ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * (∑ i ∈ W, U i k) ^ 2 := by
    rw [hproj]
    have h1 : (W.card : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hWltR
    nlinarith
  have hex_pos : ∃ k : Fin N, 0 < μ k ∧ 0 < (∑ i ∈ W, U i k) ^ 2 := by
    by_contra hall; push Not at hall
    have h0 : ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * (∑ i ∈ W, U i k) ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro k _
      by_cases hμ : μ k = 0
      · simp [hμ]
      · have hμp : 0 < μ k := lt_of_le_of_ne (hμnonneg k) (Ne.symm hμ)
        have hle := hall k hμp
        have hsq : (∑ i ∈ W, U i k) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
        simp [hsq]
    linarith
  have hsusc_eq : ∀ eps : ℝ, 0 < eps →
      windowSuscEps dV eps D W =
        (1 / (2 * (W.card : ℝ))) * ∑ k : Fin N, (μ k / (μ k + eps)) * (∑ i ∈ W, U i k) ^ 2 := by
    intro eps heps
    unfold windowSuscEps
    rw [windowSecondMomentEps_eq_spectral hdV heps D W]
    change ((dV / 2) * ∑ k : Fin N, (μ k / (μ k + eps)) * (∑ i ∈ W, U i k) ^ 2) / ((W.card : ℝ) * dV) = _
    field_simp [hdV.ne', hWcard.ne']
  have hlim_eq : windowSuscLim N W.card =
      (1 / (2 * (W.card : ℝ))) *
        ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * (∑ i ∈ W, U i k) ^ 2 := by
    rw [hproj]; unfold windowSuscLim; field_simp [hWcard.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro eps heps
    rw [hsusc_eq eps heps, hlim_eq]
    obtain ⟨k0, hk0_μ, hk0_sq⟩ := hex_pos
    constructor
    · apply mul_pos (by positivity)
      exact Finset.sum_pos' (fun k _ => mul_nonneg (div_nonneg (hμnonneg k) (by linarith [hμnonneg k]))
        (sq_nonneg _)) ⟨k0, Finset.mem_univ k0, mul_pos (div_pos hk0_μ (by linarith)) hk0_sq⟩
    · apply mul_lt_mul_of_pos_left _ (by positivity)
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
      · by_cases hμ : μ k = 0
        · simp [hμ]
        · simp only [hμ, ↓reduceIte, one_mul]
          have hle : μ k / (μ k + eps) ≤ 1 :=
            (div_le_one (by linarith [hμnonneg k])).mpr (by linarith)
          exact mul_le_of_le_one_left (sq_nonneg _) hle
      · simp only [hk0_μ.ne', ↓reduceIte, one_mul]
        have hlt : μ k0 / (μ k0 + eps) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        exact mul_lt_of_lt_one_left hk0_sq hlt
  · intro eps₁ eps₂ h1 h12
    have h2 : 0 < eps₂ := lt_trans h1 h12
    rw [hsusc_eq eps₁ h1, hsusc_eq eps₂ h2]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    obtain ⟨k0, hk0_μ, hk0_sq⟩ := hex_pos
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
    · by_cases hμ : μ k = 0
      · simp [hμ]
      · have hμp : 0 < μ k := lt_of_le_of_ne (hμnonneg k) (Ne.symm hμ)
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hμp.le (by linarith) (by linarith)) (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right
        (div_lt_div_of_pos_left hk0_μ (by linarith) (by linarith)) hk0_sq
  · intro eps heps
    rw [hsusc_eq eps heps]
    have hle_sum : ∑ k : Fin N, (μ k / (μ k + eps)) * (∑ i ∈ W, U i k) ^ 2 ≤
        (1 / eps) * ∑ k : Fin N, μ k * (∑ i ∈ W, U i k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : μ k / (μ k + eps) ≤ μ k / eps := by
        by_cases hμ : μ k = 0
        · simp [hμ]
        · exact div_le_div_of_nonneg_left (hμnonneg k) heps (by linarith [hμnonneg k])
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (∑ i ∈ W, U i k))
      linarith [show (1 / eps) * (μ k * (∑ i ∈ W, U i k) ^ 2) =
        (μ k / eps) * (∑ i ∈ W, U i k) ^ 2 by ring]
    have hspec : ∑ k : Fin N, μ k * (∑ i ∈ W, U i k) ^ 2 =
        dV * dotProduct (Dᵀ *ᵥ indW) (Dᵀ *ᵥ indW) := by
      have hSspec : cellOp dV D = U * Matrix.diagonal μ * Uᵀ := by
        have hs := (cellOp_isHermitian dV D).spectral_theorem
        simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hs
      have hquad1 : dotProduct indW (cellOp dV D *ᵥ indW) =
          dV * dotProduct (Dᵀ *ᵥ indW) (Dᵀ *ᵥ indW) := by
        simp only [cellOp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          ← Matrix.mulVec_mulVec]
        congr 1; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hquad2 : dotProduct indW (cellOp dV D *ᵥ indW) =
          ∑ k : Fin N, μ k * (∑ i ∈ W, U i k) ^ 2 := by
        rw [hSspec]
        have hindU : ∀ k : Fin N, (Uᵀ *ᵥ indW) k = ∑ i ∈ W, U i k := fun k => by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, indW, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
        simp only [dotProduct, Matrix.mulVec_diagonal, hindU]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [← hquad2, hquad1]
    calc (1 / (2 * (W.card : ℝ))) * ∑ k : Fin N, (μ k / (μ k + eps)) * (∑ i ∈ W, U i k) ^ 2
        ≤ (1 / (2 * (W.card : ℝ))) * ((1 / eps) * ∑ k : Fin N, μ k * (∑ i ∈ W, U i k) ^ 2) :=
          mul_le_mul_of_nonneg_left hle_sum (by positivity)
      _ = (dV / (2 * (W.card : ℝ) * eps)) * dotProduct (Dᵀ *ᵥ indW) (Dᵀ *ᵥ indW) := by
          rw [hspec]; ring
  · intro lamMin eps hlam heps hbound
    rw [hsusc_eq eps heps, hlim_eq]
    have hlow : (lamMin / (lamMin + eps)) *
        ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * (∑ i ∈ W, U i k) ^ 2 ≤
        ∑ k : Fin N, (μ k / (μ k + eps)) * (∑ i ∈ W, U i k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hμ : μ k = 0
      · simp [hμ]
      · simp only [hμ, ↓reduceIte, one_mul]
        have hlk := hbound k hμ
        have hrat : lamMin / (lamMin + eps) ≤ μ k / (μ k + eps) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        exact mul_le_mul_of_nonneg_right hrat (sq_nonneg _)
    set Llim : ℝ := (1 / (2 * (W.card : ℝ))) *
      ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * (∑ i ∈ W, U i k) ^ 2
    set Lcur : ℝ := (1 / (2 * (W.card : ℝ))) *
      ∑ k : Fin N, (μ k / (μ k + eps)) * (∑ i ∈ W, U i k) ^ 2
    have h1 : Llim * (lamMin / (lamMin + eps)) ≤ Lcur := by
      have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 1 / (2 * (W.card : ℝ)))
      linarith
    have h2 : Llim - Lcur ≤ Llim * (eps / (lamMin + eps)) := by
      have hsplit : lamMin / (lamMin + eps) + eps / (lamMin + eps) = 1 := by
        field_simp [show lamMin + eps ≠ 0 by linarith]
      have hsum : Llim * (lamMin / (lamMin + eps)) + Llim * (eps / (lamMin + eps)) = Llim := by
        rw [← mul_add, hsplit, mul_one]
      linarith
    exact ⟨h1, h2⟩

/-- On the open chain `chainDiv N`, for every `1 ≤ M < N`, `ΔV > 0`, and `ε > 0`, every
contiguous initial window `initWindow N M` has unit boundary norm `‖(chainDiv N)ᵀ 1_W‖² = 1`
(proved internally), giving the uniform fixed-`ε` upper bound
`windowSuscEps dV eps (chainDiv N) (initWindow N M) ≤ ΔV / (2 M ε)`. -/
theorem chainDiv_initWindow_fixedEps_bound {N M : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    {dV eps : ℝ} (hdV : 0 < dV) (heps : 0 < eps) :
    windowSuscEps dV eps (chainDiv N) (initWindow N M) ≤ dV / (2 * (M : ℝ) * eps) := by
  have hN : 2 ≤ N := by omega
  have hcard : (initWindow N M).card = M := initWindow_card (by omega)
  have hb := (windowSuscEps_strictAnti_and_bounds hN hdV (chainDiv N) (chainDiv_range_iff hN)
    (initWindow N M) (by omega) (by omega)).2.2.1 eps heps
  let indW : Fin N → ℝ := fun i => if i ∈ initWindow N M then 1 else 0
  have hDt : ∀ e : Fin (N - 1),
      ((chainDiv N)ᵀ *ᵥ indW) e = if e.val = M - 1 then (1 : ℝ) else 0 := by
    intro e
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, chainDiv, Matrix.of_apply,
      sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin N, (if i.val = e.val then (1 : ℝ) else 0) * indW i =
        indW ⟨e.val, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨e.val, by omega⟩]
      · simp
      · intro i _ hne; have : i.val ≠ e.val := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ i : Fin N, (if i.val = e.val + 1 then (1 : ℝ) else 0) * indW i =
        indW ⟨e.val + 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨e.val + 1, by omega⟩]
      · simp
      · intro i _ hne; have : i.val ≠ e.val + 1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    simp only [indW, initWindow, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> first | omega | ring
  have hnorm : dotProduct ((chainDiv N)ᵀ *ᵥ indW) ((chainDiv N)ᵀ *ᵥ indW) = 1 := by
    simp only [dotProduct, hDt]
    rw [Finset.sum_eq_single ⟨M - 1, by omega⟩]
    · simp
    · intro e _ hne
      have : e.val ≠ M - 1 := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcard, hnorm, mul_one] at hb
  exact hb

/-- **Exact `ε → 0⁺` two-window covariance** for any `N ≥ 1`, `ΔV > 0`, `im D = 1^⊥`, and arbitrary
subsets `W₁, W₂ ⊆ Fin N`:
`⟨Q_{W₁} Q_{W₂}⟩_ε → (ΔV / 2)(|W₁ ∩ W₂| - |W₁||W₂|/N)`.
For disjoint `W₁, W₂`, this simplifies to `-ΔV |W₁||W₂| / (2 N)` (strictly negative whenever both
windows are nonempty, since `ΔV > 0` and `N ≥ 1`; the theorem proves the limit and equality). -/
theorem window_cov_tendsto {N M : ℕ} (hN : 0 < N) {dV : ℝ} (hdV : 0 < dV)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0)
    (W₁ W₂ : Finset (Fin N)) :
    Tendsto (fun eps : ℝ => windowCovEps dV eps D W₁ W₂) (𝓝[>] 0)
      (𝓝 ((dV / 2) * (((W₁ ∩ W₂).card : ℝ) - (W₁.card : ℝ) * (W₂.card : ℝ) / (N : ℝ)))) ∧
    (Disjoint W₁ W₂ →
      (dV / 2) * (((W₁ ∩ W₂).card : ℝ) - (W₁.card : ℝ) * (W₂.card : ℝ) / (N : ℝ)) =
        -(dV * (W₁.card : ℝ) * (W₂.card : ℝ) / (2 * (N : ℝ)))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hev : (fun eps : ℝ => windowCovEps dV eps D W₁ W₂) =ᶠ[𝓝[>] 0]
      fun eps => dV ^ 2 * ∑ i ∈ W₁, ∑ j ∈ W₂,
        ((∫ L : Fin M → ℝ, (D *ᵥ L) i * (D *ᵥ L) j * Real.exp (-divActionEps dV eps D L)) /
          (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L))) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have hA := divOpEps_isHermitian dV eps D
    have hApos := divOpEps_eigenvalues_pos hdV.le heps D
    have hint : ∀ x y : Fin N,
        Integrable (fun L : Fin M → ℝ =>
          (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-divActionEps dV eps D L)) := fun x y => by
      simp_rw [divActionEps_eq_quad]; exact integrable_mulVec_pair_posDef hA hApos D x y
    unfold windowCovEps windowCharge
    have hexp : (fun L : Fin M → ℝ =>
        dV * (∑ i ∈ W₁, (D *ᵥ L) i) * (dV * ∑ j ∈ W₂, (D *ᵥ L) j) *
          Real.exp (-divActionEps dV eps D L)) =
        fun L => dV ^ 2 * ∑ i ∈ W₁, ∑ j ∈ W₂,
          ((D *ᵥ L) i * (D *ᵥ L) j * Real.exp (-divActionEps dV eps D L)) := by
      funext L
      rw [show dV * (∑ i ∈ W₁, (D *ᵥ L) i) * (dV * ∑ j ∈ W₂, (D *ᵥ L) j) *
            Real.exp (-divActionEps dV eps D L) =
          dV ^ 2 * ((∑ i ∈ W₁, (D *ᵥ L) i) * (∑ j ∈ W₂, (D *ᵥ L) j) *
            Real.exp (-divActionEps dV eps D L)) by ring]
      congr 1
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]
    rw [hexp, integral_const_mul, integral_sum_fin W₁ fun i _ =>
      integrable_sum_fin W₂ fun j _ => hint i j]
    simp_rw [integral_sum_fin W₂ fun j _ => hint _ j]
    rw [mul_div_assoc, Finset.sum_div]
    simp_rw [Finset.sum_div]
  have hsum_tend : ∀ (s : Finset (Fin N)) (f : Fin N → ℝ → ℝ) (g : Fin N → ℝ),
      (∀ i ∈ s, Tendsto (f i) (𝓝[>] 0) (𝓝 (g i))) →
      Tendsto (fun eps => ∑ i ∈ s, f i eps) (𝓝[>] 0) (𝓝 (∑ i ∈ s, g i)) := by
    intro s f g hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hsum_lim : Tendsto (fun eps : ℝ => dV ^ 2 * ∑ i ∈ W₁, ∑ j ∈ W₂,
        ((∫ L : Fin M → ℝ, (D *ᵥ L) i * (D *ᵥ L) j * Real.exp (-divActionEps dV eps D L)) /
          (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L))))
      (𝓝[>] 0) (𝓝 (dV ^ 2 * ∑ i ∈ W₁, ∑ j ∈ W₂, zeroFluxCorr N dV i j)) := by
    apply Tendsto.const_mul
    exact hsum_tend W₁
      (fun i eps => ∑ j ∈ W₂,
        ((∫ L : Fin M → ℝ, (D *ᵥ L) i * (D *ᵥ L) j * Real.exp (-divActionEps dV eps D L)) /
          (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L))))
      (fun i => ∑ j ∈ W₂, zeroFluxCorr N dV i j)
      fun i _ => hsum_tend W₂
        (fun j eps =>
          ((∫ L : Fin M → ℝ, (D *ᵥ L) i * (D *ᵥ L) j * Real.exp (-divActionEps dV eps D L)) /
            (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L))))
        (fun j => zeroFluxCorr N dV i j)
        fun j _ => gaussian_div_correlator_zero_flux hN hdV D hIm_eq i j
  have hval : dV ^ 2 * ∑ i ∈ W₁, ∑ j ∈ W₂, zeroFluxCorr N dV i j =
      (dV / 2) * (((W₁ ∩ W₂).card : ℝ) - (W₁.card : ℝ) * (W₂.card : ℝ) / (N : ℝ)) := by
    simp only [zeroFluxCorr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hdiag : ∑ i ∈ W₁, ∑ j ∈ W₂, (1 / 2 : ℝ) * ((if i = j then (1 : ℝ) else 0) / dV) =
        ((W₁ ∩ W₂).card : ℝ) / (2 * dV) := by
      have hinner : ∀ i : Fin N,
          ∑ j ∈ W₂, (1 / 2 : ℝ) * ((if i = j then (1 : ℝ) else 0) / dV) =
            if i ∈ W₂ then (1 / (2 * dV)) else 0 := fun i => by
        by_cases hi : i ∈ W₂
        · simp only [hi, ↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro j _ hne; simp [Ne.symm hne]
          · intro h; exact absurd hi h
        · simp only [hi, ↓reduceIte]
          apply Finset.sum_eq_zero; intro j hj
          have : i ≠ j := fun h => hi (h ▸ hj); simp [this]
      simp_rw [hinner, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hdiag]; field_simp [hdV.ne', hNpos.ne']
  rw [hval] at hsum_lim
  refine ⟨(tendsto_congr' hev).mpr hsum_lim, fun hdisj => ?_⟩
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp; ring

/-- **Exact `ε → 0⁺` window variance and subvolume susceptibility** for any `N ≥ 1`, `ΔV > 0`,
`im D = 1^⊥`, and nonempty window `W : Finset (Fin N)` (`0 < W.card`):
1. `windowSecondMomentEps dV eps D W → windowVarLim N dV W.card = ΔV |W| (N - |W|) / (2 N)`;
2. `windowSuscEps dV eps D W → windowSuscLim N W.card = (1 / 2)(1 - |W| / N)` (independent of
   `ΔV`, `D`, and the geometry of `W`). -/
theorem windowSuscEps_tendsto {N M : ℕ} (hN : 0 < N) {dV : ℝ} (hdV : 0 < dV)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0)
    (W : Finset (Fin N)) (hW : 0 < W.card) :
    Tendsto (fun eps : ℝ => windowSecondMomentEps dV eps D W) (𝓝[>] 0)
      (𝓝 (windowVarLim N dV W.card)) ∧
    Tendsto (fun eps : ℝ => windowSuscEps dV eps D W) (𝓝[>] 0)
      (𝓝 (windowSuscLim N W.card)) := by
  have h1 := (window_cov_tendsto hN hdV D hIm_eq W W).1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hWpos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW
  have hvar : (dV / 2) * (((W ∩ W).card : ℝ) - (W.card : ℝ) * (W.card : ℝ) / (N : ℝ)) =
      windowVarLim N dV W.card := by
    rw [Finset.inter_self]; unfold windowVarLim; field_simp [hNpos.ne']
  rw [hvar] at h1
  have h2 : Tendsto (fun eps : ℝ => windowSecondMomentEps dV eps D W / ((W.card : ℝ) * dV))
      (𝓝[>] 0) (𝓝 (windowVarLim N dV W.card / ((W.card : ℝ) * dV))) :=
    h1.div_const ((W.card : ℝ) * dV)
  have hsusc : windowVarLim N dV W.card / ((W.card : ℝ) * dV) = windowSuscLim N W.card := by
    unfold windowVarLim windowSuscLim; field_simp [hdV.ne', hWpos.ne', hNpos.ne']
  rw [hsusc] at h2
  exact ⟨h1, h2⟩

/-- For `N ≥ 2`, `ΔV > 0` and `im D ⊆ 1^⊥`, the charge of the complement is the
negative of the charge of `W` in every configuration. Hence for each real `ε` the
two regularized second-moment expressions agree and the cross moment is their negative.
For `ε > 0` the Gaussian weight has positive normalization.
For `0 < |W| < N` this gives `|W| χ_W(ε) = |Wᶜ| χ_{Wᶜ}(ε)`.

The last identity, `windowSuscLim N W.card + windowSuscLim N Wᶜ.card = 1 / 2`,
follows from `|W| + |Wᶜ| = N` for every window. If in addition `im D = 1^⊥`
and `0 < |W| < N`, `windowSuscEps_tendsto` identifies both terms with the
corresponding susceptibility limits as `ε → 0⁺`. -/
theorem complementary_window_identities {N M : ℕ} (hN : 2 ≤ N) {dV : ℝ} (hdV : 0 < dV)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm : ∀ L : Fin M → ℝ, ∑ i : Fin N, (D *ᵥ L) i = 0)
    (W : Finset (Fin N)) :
    (∀ L : Fin M → ℝ, windowCharge dV (D *ᵥ L) Wᶜ = -windowCharge dV (D *ᵥ L) W) ∧
    (∀ eps : ℝ,
      windowCovEps dV eps D W Wᶜ = -windowSecondMomentEps dV eps D W ∧
      windowSecondMomentEps dV eps D Wᶜ = windowSecondMomentEps dV eps D W ∧
      (0 < W.card → W.card < N →
        (W.card : ℝ) * windowSuscEps dV eps D W = (Wᶜ.card : ℝ) * windowSuscEps dV eps D Wᶜ)) ∧
    windowSuscLim N W.card + windowSuscLim N Wᶜ.card = 1 / 2 := by
  have hQ : ∀ L : Fin M → ℝ, windowCharge dV (D *ᵥ L) Wᶜ = -windowCharge dV (D *ᵥ L) W := by
    intro L
    have hsplit : ∑ i ∈ W, (D *ᵥ L) i + ∑ i ∈ Wᶜ, (D *ᵥ L) i = ∑ i : Fin N, (D *ᵥ L) i :=
      Finset.sum_add_sum_compl W (fun i => (D *ᵥ L) i)
    rw [hIm L] at hsplit
    unfold windowCharge; linear_combination dV * hsplit
  have hcard : (W.card : ℝ) + (Wᶜ.card : ℝ) = (N : ℝ) := by
    exact_mod_cast (show W.card + Wᶜ.card = N by simp)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine ⟨hQ, fun eps => ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold windowCovEps windowSecondMomentEps
    simp_rw [hQ, mul_neg, neg_mul, integral_neg, neg_div]
    rfl
  · unfold windowSecondMomentEps windowCovEps
    simp_rw [hQ, neg_mul_neg]
  · intro hWpos hWlt
    have hWcard : (W.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hWpos).ne'
    have hWcpos : 0 < Wᶜ.card := by
      have : W.card + Wᶜ.card = N := by simp
      omega
    have hWccard : (Wᶜ.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hWcpos).ne'
    have heq : windowSecondMomentEps dV eps D Wᶜ = windowSecondMomentEps dV eps D W := by
      unfold windowSecondMomentEps windowCovEps; simp_rw [hQ, neg_mul_neg]
    unfold windowSuscEps
    rw [heq]
    field_simp [hdV.ne', hWcard, hWccard]
  · unfold windowSuscLim
    field_simp [hNpos.ne']
    linarith

/-- **Exact extrema of `windowSuscLim` and `windowVarLim` over `1 ≤ M ≤ N` (`N ≥ 2, ΔV > 0`):**
1. `windowSuscLim N M` is strictly decreasing in `M`, maximized at `M = 1` with value
   `(N - 1)/(2 N) < 1/2`, and minimized at `M = N` with value `0`;
2. `windowVarLim N dV M` is non-negative on `0 ≤ M ≤ N`, vanishes at `M = N`, and is maximized
   at `M = N / 2` (`ℕ` floor division) with value `dV * N / 8` (even `N`) or
   `dV * (N² - 1) / (8 N)` (odd `N`). -/
theorem window_extrema {N : ℕ} (hN : 2 ≤ N) {dV : ℝ} (hdV : 0 < dV) :
    (∀ M₁ M₂ : ℕ, M₁ < M₂ → windowSuscLim N M₂ < windowSuscLim N M₁) ∧
    (∀ M : ℕ, 1 ≤ M → M ≤ N →
      0 ≤ windowSuscLim N M ∧ windowSuscLim N M ≤ windowSuscLim N 1 ∧
      windowSuscLim N 1 = ((N : ℝ) - 1) / (2 * (N : ℝ)) ∧ windowSuscLim N 1 < 1 / 2 ∧
      windowSuscLim N N = 0) ∧
    (∀ M : ℕ, M ≤ N →
      0 ≤ windowVarLim N dV M ∧ windowVarLim N dV N = 0 ∧
      windowVarLim N dV M ≤ dV * (N : ℝ) / 8 ∧
      (Even N → windowVarLim N dV (N / 2) = dV * (N : ℝ) / 8) ∧
      (Odd N → windowVarLim N dV (N / 2) = dV * ((N : ℝ) ^ 2 - 1) / (8 * (N : ℝ)) ∧
        windowVarLim N dV M ≤ windowVarLim N dV (N / 2))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro M₁ M₂ hlt
    unfold windowSuscLim
    have hltR : (M₁ : ℝ) < (M₂ : ℝ) := by exact_mod_cast hlt
    have hdiv : (M₁ : ℝ) / (N : ℝ) < (M₂ : ℝ) / (N : ℝ) := div_lt_div_of_pos_right hltR hNpos
    linarith
  · intro M hM1 hMN
    have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hMNR : (M : ℝ) ≤ N := by exact_mod_cast hMN
    have h0 : 0 ≤ windowSuscLim N M := by
      unfold windowSuscLim
      have : (M : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hMNR
      linarith
    have h1 : windowSuscLim N M ≤ windowSuscLim N 1 := by
      unfold windowSuscLim
      have : (1 : ℝ) / (N : ℝ) ≤ (M : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hM1R hNpos.le
      linarith
    have hval1 : windowSuscLim N 1 = ((N : ℝ) - 1) / (2 * (N : ℝ)) := by
      unfold windowSuscLim; push_cast; field_simp [hNpos.ne']
    have hlt1 : windowSuscLim N 1 < 1 / 2 := by
      unfold windowSuscLim
      have : 0 < (1 : ℝ) / (N : ℝ) := div_pos one_pos hNpos
      linarith
    have hN0 : windowSuscLim N N = 0 := by
      unfold windowSuscLim; rw [div_self hNpos.ne', sub_self, mul_zero]
    exact ⟨h0, h1, hval1, hlt1, hN0⟩
  · intro M hMN
    have hMNR : (M : ℝ) ≤ N := by exact_mod_cast hMN
    have h0 : 0 ≤ windowVarLim N dV M := by
      unfold windowVarLim
      exact div_nonneg (mul_nonneg (mul_nonneg hdV.le (Nat.cast_nonneg M)) (by linarith))
        (by positivity)
    have hN0 : windowVarLim N dV N = 0 := by simp [windowVarLim]
    have hquad : (M : ℝ) * ((N : ℝ) - (M : ℝ)) ≤ (N : ℝ) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((M : ℝ) - (N : ℝ) / 2)]
    have hle8 : windowVarLim N dV M ≤ dV * (N : ℝ) / 8 := by
      unfold windowVarLim
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
      nlinarith
    refine ⟨h0, hN0, hle8, ?_, ?_⟩
    · rintro ⟨k, rfl⟩
      have hdiv : (k + k) / 2 = k := by omega
      rw [hdiv]; unfold windowVarLim; push_cast
      have hk : (k : ℝ) + (k : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (k + k : ℕ) := hNpos
        exact_mod_cast this.ne'
      field_simp [hk]; ring
    · rintro ⟨k, rfl⟩
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]
      have hval : windowVarLim (2 * k + 1) dV k =
          dV * (((2 * k + 1 : ℕ) : ℝ) ^ 2 - 1) / (8 * ((2 * k + 1 : ℕ) : ℝ)) := by
        unfold windowVarLim; push_cast
        have hne : (2 : ℝ) * (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      refine ⟨hval, ?_⟩
      unfold windowVarLim
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hmul_le : (M : ℝ) * ((2 * k + 1 : ℕ) - (M : ℝ)) ≤ (k : ℝ) * ((2 * k + 1 : ℕ) - (k : ℝ)) := by
        have hdisj : M ≤ k ∨ k + 1 ≤ M := by omega
        rcases hdisj with hle | hge
        · have hleR : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
          push_cast; nlinarith
        · have hgeR : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hge
          push_cast; nlinarith
      nlinarith

/-! ============================================================================
## Section 3: Fixed Boundary Flux `θ_L` vs. Free-Flux Susceptibility
============================================================================ -/

/-- Shifted fixed-flux total second-moment susceptibility `χ_W^{tot}(θ_L, ε)` for
`q_i(L) = θ_L + (D L)_i` under action `Ω θ_L² + divActionEps dV eps D L`. -/
def fixedFluxSuscTotEps {N M : ℕ} (dV eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (thetaL : ℝ) (W : Finset (Fin N)) : ℝ :=
  ((∫ L : Fin M → ℝ, (windowCharge dV (fun z => thetaL + (D *ᵥ L) z) W) ^ 2 *
      Real.exp (-((N : ℝ) * dV * thetaL ^ 2 + divActionEps dV eps D L))) /
    (∫ L : Fin M → ℝ, Real.exp (-((N : ℝ) * dV * thetaL ^ 2 + divActionEps dV eps D L)))) /
    ((W.card : ℝ) * dV)

/-- Shifted fixed-flux connected susceptibility `χ_W^{conn}(θ_L, ε)`
`= (⟨Q_W^{(θ)}²⟩_ε - ⟨Q_W^{(θ)}⟩_ε²) / (|W| ΔV)`. -/
def fixedFluxSuscConnEps {N M : ℕ} (dV eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (thetaL : ℝ) (W : Finset (Fin N)) : ℝ :=
  (((∫ L : Fin M → ℝ, (windowCharge dV (fun z => thetaL + (D *ᵥ L) z) W) ^ 2 *
        Real.exp (-((N : ℝ) * dV * thetaL ^ 2 + divActionEps dV eps D L))) /
      (∫ L : Fin M → ℝ, Real.exp (-((N : ℝ) * dV * thetaL ^ 2 + divActionEps dV eps D L)))) -
    ((∫ L : Fin M → ℝ, windowCharge dV (fun z => thetaL + (D *ᵥ L) z) W *
        Real.exp (-((N : ℝ) * dV * thetaL ^ 2 + divActionEps dV eps D L))) /
      (∫ L : Fin M → ℝ, Real.exp (-((N : ℝ) * dV * thetaL ^ 2 + divActionEps dV eps D L)))) ^ 2) /
    ((W.card : ℝ) * dV)

/-- **Fixed boundary flux `θ_L ∈ ℝ` subvolume and full-volume susceptibility (`#CLAIM-128`, `#CLAIM-130`):**
For `N ≥ 1`, `ΔV > 0`, `im D = 1^⊥`, `θ_L ∈ ℝ`, and nonempty `W : Finset (Fin N)`:
1. For EVERY `ε > 0`, the connected susceptibility equals the zero-flux susceptibility
   `windowSuscEps dV eps D W` (independent of `θ_L`), and the total susceptibility equals
   `|W| ΔV θ_L² + windowSuscEps dV eps D W` (via exact mean `⟨Q_W^{(θ)}⟩_ε = |W| ΔV θ_L` proved
   internally);
2. As `ε → 0⁺`, `fixedFluxSuscConnEps → (1 / 2)(1 - |W| / N)` and
   `fixedFluxSuscTotEps → |W| ΔV θ_L² + (1 / 2)(1 - |W| / N)`;
3. At full volume `W = Finset.univ` (`Ω = N ΔV`), for EVERY `ε > 0`:
   `fixedFluxSuscConnEps = 0` and `fixedFluxSuscTotEps = Ω θ_L²` (purely disconnected!). -/
theorem fixedFlux_windowSusc_tendsto {N M : ℕ} (hN : 0 < N) {dV : ℝ} (hdV : 0 < dV)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0)
    (thetaL : ℝ) (W : Finset (Fin N)) (hW : 0 < W.card) :
    let Omega := (N : ℝ) * dV
    (∀ eps : ℝ, 0 < eps →
      fixedFluxSuscConnEps dV eps D thetaL W = windowSuscEps dV eps D W ∧
      fixedFluxSuscTotEps dV eps D thetaL W =
        (W.card : ℝ) * dV * thetaL ^ 2 + windowSuscEps dV eps D W) ∧
    Tendsto (fun eps : ℝ => fixedFluxSuscConnEps dV eps D thetaL W) (𝓝[>] 0)
      (𝓝 (windowSuscLim N W.card)) ∧
    Tendsto (fun eps : ℝ => fixedFluxSuscTotEps dV eps D thetaL W) (𝓝[>] 0)
      (𝓝 ((W.card : ℝ) * dV * thetaL ^ 2 + windowSuscLim N W.card)) ∧
    (∀ eps : ℝ, 0 < eps →
      fixedFluxSuscConnEps dV eps D thetaL Finset.univ = 0 ∧
      fixedFluxSuscTotEps dV eps D thetaL Finset.univ = Omega * thetaL ^ 2) := by
  intro Omega
  have hWpos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hident : ∀ (U : Finset (Fin N)) (hU : 0 < U.card) (eps : ℝ), 0 < eps →
      fixedFluxSuscConnEps dV eps D thetaL U = windowSuscEps dV eps D U ∧
      fixedFluxSuscTotEps dV eps D thetaL U =
        (U.card : ℝ) * dV * thetaL ^ 2 + windowSuscEps dV eps D U := by
    intro U hU eps heps
    have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU
    have hA := divOpEps_isHermitian dV eps D
    have hApos := divOpEps_eigenvalues_pos hdV.le heps D
    obtain ⟨_, hZpos, hlin, _, _, _⟩ := gaussian_moments_posDef hA hApos
    have hcancel : ∀ f : (Fin M → ℝ) → ℝ,
        (∫ L : Fin M → ℝ, f L * Real.exp (-(Omega * thetaL ^ 2 + divActionEps dV eps D L))) /
          (∫ L : Fin M → ℝ, Real.exp (-(Omega * thetaL ^ 2 + divActionEps dV eps D L))) =
        (∫ L : Fin M → ℝ, f L * Real.exp (-divActionEps dV eps D L)) /
          (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L)) := by
      intro f
      have he : ∀ L : Fin M → ℝ,
          Real.exp (-(Omega * thetaL ^ 2 + divActionEps dV eps D L)) =
            Real.exp (-(Omega * thetaL ^ 2)) * Real.exp (-divActionEps dV eps D L) := fun L => by
        rw [neg_add, Real.exp_add]
      have hnum : (fun L => f L * Real.exp (-(Omega * thetaL ^ 2 + divActionEps dV eps D L))) =
          fun L => Real.exp (-(Omega * thetaL ^ 2)) * (f L * Real.exp (-divActionEps dV eps D L)) := by
        funext L; rw [he L]; ring
      have hden : (fun L => Real.exp (-(Omega * thetaL ^ 2 + divActionEps dV eps D L))) =
          fun L => Real.exp (-(Omega * thetaL ^ 2)) * Real.exp (-divActionEps dV eps D L) :=
        funext he
      rw [hnum, hden, integral_const_mul, integral_const_mul,
        mul_div_mul_left _ _ (Real.exp_pos _).ne']
    have hI0 : Integrable (fun L : Fin M → ℝ => Real.exp (-divActionEps dV eps D L)) := by
      simp_rw [divActionEps_eq_quad]
      let Q : Matrix (Fin M) (Fin M) ℝ := hA.eigenvectorUnitary
      have hQtQ : Qᵀ * Q = 1 := by
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_star_mul_self hA.eigenvectorUnitary
      have hQQt : Q * Qᵀ = 1 := by
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hA.eigenvectorUnitary
      have hmp := measurePreserving_mulVec_orthogonal hQtQ
      let hme := orthogonalMeasurableEquiv hQtQ hQQt
      rw [← hmp.integrable_comp_emb hme.measurableEmbedding]
      have hcomp : ((fun L => Real.exp (-dotProduct L (divOpEps dV eps D *ᵥ L))) ∘ fun u => Q *ᵥ u) =
          fun u => Real.exp (-∑ k, hA.eigenvalues k * u k ^ 2) := by
        funext u
        change Real.exp (-dotProduct (Q *ᵥ u) (divOpEps dV eps D *ᵥ (Q *ᵥ u))) = _
        rw [quad_form_eigenbasis hA u]
      rw [hcomp]; exact integrable_diag_gaussian_zero hApos
    have hI1_coord : ∀ a : Fin M,
        Integrable (fun L : Fin M → ℝ => L a * Real.exp (-divActionEps dV eps D L)) := by
      intro a
      simp_rw [divActionEps_eq_quad]
      let Q : Matrix (Fin M) (Fin M) ℝ := hA.eigenvectorUnitary
      have hQtQ : Qᵀ * Q = 1 := by
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_star_mul_self hA.eigenvectorUnitary
      have hQQt : Q * Qᵀ = 1 := by
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hA.eigenvectorUnitary
      have hmp := measurePreserving_mulVec_orthogonal hQtQ
      let hme := orthogonalMeasurableEquiv hQtQ hQQt
      rw [← hmp.integrable_comp_emb hme.measurableEmbedding]
      have hcomp : ((fun L => L a * Real.exp (-dotProduct L (divOpEps dV eps D *ᵥ L))) ∘
          fun u => Q *ᵥ u) =
          fun u => ∑ k : Fin M, Q a k * (u k * Real.exp (-∑ j, hA.eigenvalues j * u j ^ 2)) := by
        funext u
        change (∑ k, Q a k * u k) * Real.exp (-dotProduct (Q *ᵥ u) (divOpEps dV eps D *ᵥ (Q *ᵥ u))) = _
        rw [quad_form_eigenbasis hA u, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hcomp]
      exact integrable_sum_fin Finset.univ fun k _ => (integrable_diag_gaussian_one hApos k).const_mul _
    have hI1_Q : Integrable (fun L : Fin M → ℝ =>
        windowCharge dV (D *ᵥ L) U * Real.exp (-divActionEps dV eps D L)) ∧
        ∫ L : Fin M → ℝ, windowCharge dV (D *ᵥ L) U * Real.exp (-divActionEps dV eps D L) = 0 := by
      have hexp : (fun L : Fin M → ℝ =>
          windowCharge dV (D *ᵥ L) U * Real.exp (-divActionEps dV eps D L)) =
          fun L => dV * ∑ i ∈ U, ∑ a : Fin M,
            D i a * (L a * Real.exp (-divActionEps dV eps D L)) := by
        funext L
        simp only [windowCharge, Matrix.mulVec, dotProduct, mul_assoc, Finset.sum_mul]
      have hint : Integrable (fun L : Fin M → ℝ =>
          windowCharge dV (D *ᵥ L) U * Real.exp (-divActionEps dV eps D L)) := by
        rw [hexp]
        exact (integrable_sum_fin U fun i _ =>
          integrable_sum_fin Finset.univ fun a _ => (hI1_coord a).const_mul _).const_mul dV
      refine ⟨hint, ?_⟩
      rw [hexp, integral_const_mul]
      have hintU : ∀ i ∈ U, Integrable (fun L : Fin M → ℝ =>
          ∑ a : Fin M, D i a * (L a * Real.exp (-divActionEps dV eps D L))) := fun i _ =>
        integrable_sum_fin Finset.univ fun a _ => (hI1_coord a).const_mul _
      rw [integral_sum_fin U hintU]
      suffices h0 : ∑ i ∈ U, ∫ L, ∑ a : Fin M, D i a * (L a * Real.exp (-divActionEps dV eps D L)) = 0 by
        rw [h0, mul_zero]
      apply Finset.sum_eq_zero; intro i _
      rw [integral_sum_fin Finset.univ fun a _ => (hI1_coord a).const_mul _]
      apply Finset.sum_eq_zero; intro a _
      rw [integral_const_mul]
      simp_rw [divActionEps_eq_quad]
      rw [hlin a, mul_zero]
    have hI2_Q : Integrable (fun L : Fin M → ℝ =>
        (windowCharge dV (D *ᵥ L) U) ^ 2 * Real.exp (-divActionEps dV eps D L)) := by
      have hexp : (fun L : Fin M → ℝ =>
          (windowCharge dV (D *ᵥ L) U) ^ 2 * Real.exp (-divActionEps dV eps D L)) =
          fun L => dV ^ 2 * ∑ i ∈ U, ∑ j ∈ U,
            ((D *ᵥ L) i * (D *ᵥ L) j * Real.exp (-divActionEps dV eps D L)) := by
        funext L
        rw [sq, windowCharge, show dV * (∑ i ∈ U, (D *ᵥ L) i) * (dV * ∑ j ∈ U, (D *ᵥ L) j) *
              Real.exp (-divActionEps dV eps D L) =
            dV ^ 2 * ((∑ i ∈ U, (D *ᵥ L) i) * (∑ j ∈ U, (D *ᵥ L) j) *
              Real.exp (-divActionEps dV eps D L)) by ring]
        congr 1
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_mul]
      rw [hexp]
      refine (integrable_sum_fin U fun i _ => integrable_sum_fin U fun j _ => ?_).const_mul _
      simp_rw [divActionEps_eq_quad]
      exact integrable_mulVec_pair_posDef hA hApos D i j
    have hQshift : ∀ L : Fin M → ℝ,
        windowCharge dV (fun z => thetaL + (D *ᵥ L) z) U =
          (U.card : ℝ) * dV * thetaL + windowCharge dV (D *ᵥ L) U := by
      intro L
      simp only [windowCharge, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hZpos' : 0 < ∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L) := by
      simpa [divActionEps_eq_quad] using hZpos
    have hmean :
        (∫ L : Fin M → ℝ, windowCharge dV (fun z => thetaL + (D *ᵥ L) z) U *
          Real.exp (-((N : ℝ) * dV * thetaL ^ 2 + divActionEps dV eps D L))) /
        (∫ L : Fin M → ℝ, Real.exp (-((N : ℝ) * dV * thetaL ^ 2 + divActionEps dV eps D L))) =
        (U.card : ℝ) * dV * thetaL := by
      rw [hcancel]
      have hrew : (fun L : Fin M → ℝ =>
          windowCharge dV (fun z => thetaL + (D *ᵥ L) z) U * Real.exp (-divActionEps dV eps D L)) =
          fun L => ((U.card : ℝ) * dV * thetaL) * Real.exp (-divActionEps dV eps D L) +
            windowCharge dV (D *ᵥ L) U * Real.exp (-divActionEps dV eps D L) := by
        funext L; rw [hQshift L]; ring
      rw [hrew, integral_add (hI0.const_mul _) hI1_Q.1, integral_const_mul, hI1_Q.2, add_zero,
        mul_div_cancel_right₀ _ hZpos'.ne']
    have hsq :
        (∫ L : Fin M → ℝ, (windowCharge dV (fun z => thetaL + (D *ᵥ L) z) U) ^ 2 *
          Real.exp (-((N : ℝ) * dV * thetaL ^ 2 + divActionEps dV eps D L))) /
        (∫ L : Fin M → ℝ, Real.exp (-((N : ℝ) * dV * thetaL ^ 2 + divActionEps dV eps D L))) =
        ((U.card : ℝ) * dV * thetaL) ^ 2 + windowSecondMomentEps dV eps D U := by
      rw [hcancel]
      let c := (U.card : ℝ) * dV * thetaL
      let g1 : (Fin M → ℝ) → ℝ := fun L => c ^ 2 * Real.exp (-divActionEps dV eps D L)
      let g2 : (Fin M → ℝ) → ℝ := fun L =>
        (2 * c) * (windowCharge dV (D *ᵥ L) U * Real.exp (-divActionEps dV eps D L))
      let g3 : (Fin M → ℝ) → ℝ := fun L =>
        (windowCharge dV (D *ᵥ L) U) ^ 2 * Real.exp (-divActionEps dV eps D L)
      have hg1 : Integrable g1 := hI0.const_mul (c ^ 2)
      have hg2 : Integrable g2 := hI1_Q.1.const_mul (2 * c)
      have hg12 : Integrable (fun L => g1 L + g2 L) := hg1.add hg2
      have hrew : (fun L : Fin M → ℝ =>
          (windowCharge dV (fun z => thetaL + (D *ᵥ L) z) U) ^ 2 *
            Real.exp (-divActionEps dV eps D L)) =
          fun L => (g1 L + g2 L) + g3 L := by
        funext L; rw [hQshift L]; simp only [c, g1, g2, g3]; ring
      rw [hrew, integral_add hg12 hI2_Q, integral_add hg1 hg2]
      have hi1 : ∫ L, g1 L = c ^ 2 * ∫ L, Real.exp (-divActionEps dV eps D L) :=
        integral_const_mul _ _
      have hi2 : ∫ L, g2 L = 0 := by
        change ∫ L, (2 * c) * (windowCharge dV (D *ᵥ L) U * Real.exp (-divActionEps dV eps D L)) = 0
        rw [integral_const_mul, hI1_Q.2, mul_zero]
      rw [hi1, hi2, add_zero, add_div, mul_div_cancel_right₀ _ hZpos'.ne']
      have hg3_eq : (∫ L, g3 L) / (∫ L, Real.exp (-divActionEps dV eps D L)) =
          windowSecondMomentEps dV eps D U := by
        unfold windowSecondMomentEps windowCovEps
        have hfun : g3 = fun L =>
            windowCharge dV (D *ᵥ L) U * windowCharge dV (D *ᵥ L) U *
              Real.exp (-divActionEps dV eps D L) := by
          funext L; simp only [g3]; ring
        rw [hfun]
      rw [hg3_eq]
    have htot : fixedFluxSuscTotEps dV eps D thetaL U =
        (U.card : ℝ) * dV * thetaL ^ 2 + windowSuscEps dV eps D U := by
      unfold fixedFluxSuscTotEps windowSuscEps
      rw [hsq, add_div]
      congr 1
      field_simp [hdV.ne', hUpos.ne']
    have hconn : fixedFluxSuscConnEps dV eps D thetaL U = windowSuscEps dV eps D U := by
      unfold fixedFluxSuscConnEps windowSuscEps
      rw [hsq, hmean, add_sub_cancel_left]
    exact ⟨hconn, htot⟩
  have hbase := (windowSuscEps_tendsto hN hdV D hIm_eq W hW).2
  have hev_conn : (fun eps => fixedFluxSuscConnEps dV eps D thetaL W) =ᶠ[𝓝[>] 0]
      fun eps => windowSuscEps dV eps D W := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact (hident W hW eps heps).1
  have hev_tot : (fun eps => fixedFluxSuscTotEps dV eps D thetaL W) =ᶠ[𝓝[>] 0]
      fun eps => (W.card : ℝ) * dV * thetaL ^ 2 + windowSuscEps dV eps D W := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact (hident W hW eps heps).2
  refine ⟨hident W hW, (tendsto_congr' hev_conn).mpr hbase,
    (tendsto_congr' hev_tot).mpr (hbase.const_add _), fun eps heps => ?_⟩
  have huniv_card : 0 < (Finset.univ : Finset (Fin N)).card := by simpa using hN
  have hfull := hident Finset.univ huniv_card eps heps
  have h0 := (fullVolume_windowSuscEps_eq_zero dV eps D
    (fun L => (hIm_eq (D *ᵥ L)).mp ⟨L, rfl⟩)).2.2
  rw [h0, add_zero] at hfull
  simpa [Omega] using hfull

/-- **Free-flux cancellation (`#CLAIM-130`, `T001_198.gaussian_free_flux_cancellation`):**
For `N ≥ 1` and `ΔV > 0`, the normalized Gaussian average of the size formula
`M ΔV θ_L² + (1/2)(1 - M/N)` with weight `exp(-N ΔV θ_L²)` equals `1 / 2` for every
`M : ℕ`. For `im D = 1^⊥` and `0 < M = |W|`, the averaged expression is the
`ε → 0⁺` total susceptibility given by `fixedFlux_windowSusc_tendsto`. -/
theorem freeFlux_windowSusc_eq_half {N : ℕ} (hN : 0 < N) {dV : ℝ} (hdV : 0 < dV) (M : ℕ) :
    let Omega := (N : ℝ) * dV
    (∫ t : ℝ, ((M : ℝ) * dV * t ^ 2 + windowSuscLim N M) * Real.exp (-Omega * t ^ 2)) /
      (∫ t : ℝ, Real.exp (-Omega * t ^ 2)) = 1 / 2 := by
  intro Omega
  have hOm : 0 < Omega := mul_pos (Nat.cast_pos.mpr hN) hdV
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hZpos : 0 < ∫ t : ℝ, Real.exp (-Omega * t ^ 2) := by
    rw [integral_gaussian]; exact Real.sqrt_pos.mpr (div_pos Real.pi_pos hOm)
  have hI0 : Integrable (fun t : ℝ => Real.exp (-Omega * t ^ 2)) := integrable_exp_neg_mul_sq hOm
  have hI2 : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-Omega * t ^ 2)) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hOm (show (-1 : ℝ) < 2 by norm_num))
    simpa [Real.rpow_two] using h
  have hrew : (fun t : ℝ => ((M : ℝ) * dV * t ^ 2 + windowSuscLim N M) * Real.exp (-Omega * t ^ 2)) =
      fun t => ((M : ℝ) * dV) * (t ^ 2 * Real.exp (-Omega * t ^ 2)) +
        windowSuscLim N M * Real.exp (-Omega * t ^ 2) := by
    funext t; ring
  rw [hrew, integral_add (hI2.const_mul _) (hI0.const_mul _), integral_const_mul,
    integral_const_mul, add_div, mul_div_assoc,
    (gaussian_free_flux_cancellation (N := 1) (dV := dV) hOm 0 0).1,
    mul_div_cancel_right₀ _ hZpos.ne']
  unfold windowSuscLim
  simp only [Omega]
  field_simp [hNpos.ne', hdV.ne']
  ring

/-! ============================================================================
## Section 4: Large-`N` Scaling, Non-Commuting Limits, Continuum Refinement, DFT & Rescaling
============================================================================ -/

/-- **Large-`N` scaling limits (`fixed M` vs. `fixed ratio M_k / N_k → r` vs. `M = N`):**
The limits below concern the explicit formulas. For `im D = 1^⊥`, `ΔV > 0` and
`1 ≤ M ≤ N`, they describe the corresponding regulator limits on a window of size `M`.
1. Fixed `M : ℕ`, fixed `ΔV > 0`, `N → ∞`:
   - Diagonal correlator `((N - 1)/(2 N ΔV)) → 1/(2 ΔV)` and off-diagonal `-1/(2 N ΔV) → 0`;
   - The window-size formula satisfies `windowSuscLim N M → 1/2` (while full-volume
     `windowSuscLim (N + 1) (N + 1) → 0`, with pointwise vanishing proved internally);
   - The shifted formula satisfies `M ΔV θ_L² + windowSuscLim N M → M ΔV θ_L² + 1/2`.
2. General ratio scaling (for sequences `M_k, N_k : ℕ → ℕ`):
   - If `M_k / N_k → r`, then `windowSuscLim (N_k) (M_k) → (1 - r) / 2` (in particular `1/2` for
     sublinear `M_k / N_k → 0`, strictly intermediate `(1 - r)/2 ∈ (0, 1/2)` for `0 < r < 1`, and
     `0` for `r = 1`);
   - If `θ_L ≠ 0`, `ΔV > 0`, `1 ≤ N_k` and `M_k ≤ N_k` for all `k`, and `M_k → ∞`, then the
     shifted formula satisfies `M_k ΔV θ_L² + windowSuscLim (N_k) (M_k) → +∞` (`atTop`). -/
theorem largeN_scaling_limits {dV : ℝ} (hdV : 0 < dV) (thetaL : ℝ) :
    (∀ M : ℕ,
      Tendsto (fun N : ℕ => ((N : ℝ) - 1) / (2 * (N : ℝ) * dV)) atTop (𝓝 (1 / (2 * dV))) ∧
      Tendsto (fun N : ℕ => -(1 / (2 * (N : ℝ) * dV))) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => windowSuscLim N M) atTop (𝓝 (1 / 2 : ℝ)) ∧
      Tendsto (fun N : ℕ => (M : ℝ) * dV * thetaL ^ 2 + windowSuscLim N M) atTop
        (𝓝 ((M : ℝ) * dV * thetaL ^ 2 + 1 / 2)) ∧
      Tendsto (fun N : ℕ => windowSuscLim (N + 1) (N + 1)) atTop (𝓝 (0 : ℝ))) ∧
    (∀ (Mseq Nseq : ℕ → ℕ) (r : ℝ),
      Tendsto (fun k => (Mseq k : ℝ) / (Nseq k : ℝ)) atTop (𝓝 r) →
      Tendsto (fun k => windowSuscLim (Nseq k) (Mseq k)) atTop (𝓝 ((1 - r) / 2))) ∧
    (∀ (Mseq Nseq : ℕ → ℕ),
      thetaL ≠ 0 →
      (∀ k, 1 ≤ Nseq k) →
      (∀ k, Mseq k ≤ Nseq k) →
      Tendsto (fun k => (Mseq k : ℝ)) atTop atTop →
      Tendsto (fun k => (Mseq k : ℝ) * dV * thetaL ^ 2 + windowSuscLim (Nseq k) (Mseq k))
        atTop atTop) := by
  have hinvN : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  refine ⟨fun M => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hev : (fun N : ℕ => ((N : ℝ) - 1) / (2 * (N : ℝ) * dV)) =ᶠ[atTop]
        fun N : ℕ => 1 / (2 * dV) - (1 / (2 * dV)) * (1 / (N : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      field_simp [hdV.ne', hNne]
    refine (tendsto_congr' hev).mpr ?_
    simpa using (tendsto_const_nhds.sub (hinvN.const_mul (1 / (2 * dV))))
  · have hrew : (fun N : ℕ => -(1 / (2 * (N : ℝ) * dV))) =
        fun N : ℕ => -(1 / (2 * dV)) * (1 / (N : ℝ)) := by
      funext N; ring
    rw [hrew]
    simpa using hinvN.const_mul (-(1 / (2 * dV)))
  · have hrew : (fun N : ℕ => windowSuscLim N M) =
        fun N : ℕ => (1 / 2 : ℝ) * (1 - (M : ℝ) * (1 / (N : ℝ))) := by
      funext N; unfold windowSuscLim; ring
    rw [hrew]
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hinvN.const_mul (M : ℝ))).const_mul (1 / 2 : ℝ))
  · have h3 : Tendsto (fun N : ℕ => windowSuscLim N M) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hrew : (fun N : ℕ => windowSuscLim N M) =
          fun N : ℕ => (1 / 2 : ℝ) * (1 - (M : ℝ) * (1 / (N : ℝ))) := by
        funext N; unfold windowSuscLim; ring
      rw [hrew]
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hinvN.const_mul (M : ℝ))).const_mul (1 / 2 : ℝ))
    exact h3.const_add _
  · have h0 : (fun N : ℕ => windowSuscLim (N + 1) (N + 1)) = fun _ => (0 : ℝ) := by
      funext N; unfold windowSuscLim
      have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_self hne, sub_self, mul_zero]
    rw [h0]; exact tendsto_const_nhds
  · intro Mseq Nseq r hr
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hr).const_mul (1 / 2 : ℝ)
    simpa [windowSuscLim, div_eq_mul_inv, mul_comm] using h
  · intro Mseq Nseq hth hN1 hMN hMtop
    have hcpos : 0 < dV * thetaL ^ 2 := mul_pos hdV (sq_pos_of_ne_zero hth)
    have hlin : Tendsto (fun k => (Mseq k : ℝ) * (dV * thetaL ^ 2)) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hcpos hMtop
    refine Filter.tendsto_atTop_mono (fun k => ?_) hlin
    have hnonneg : 0 ≤ windowSuscLim (Nseq k) (Mseq k) := by
      unfold windowSuscLim
      have hNp : (0 : ℝ) < Nseq k := Nat.cast_pos.mpr (hN1 k)
      have hle : (Mseq k : ℝ) ≤ (Nseq k : ℝ) := by exact_mod_cast hMN k
      have hdiv : (Mseq k : ℝ) / (Nseq k : ℝ) ≤ 1 := (div_le_one hNp).mpr hle
      linarith
    linarith

/-- **Explicit order-of-limits non-commutativity (`ΔV > 0`):**
1. Full-volume first (`windowSuscLim (N + 1) (N + 1) → 0`) vs. `N → ∞` first at any fixed `M : ℕ`
   (`windowSuscLim N M → 1/2`), together with the concrete sublinear sequence
   `M_k = k + 1, N_k = (k + 1)²` (`windowSuscLim (N_k) (M_k) → 1/2`) and `(0 : ℝ) ≠ 1/2`;
2. On the exact same contiguous `chainDiv` windows `M_k = k + 1, N_k = (k + 1)² + 1`:
   - Sending `k → ∞` first at any fixed regulator `ε > 0` drives `windowSuscEps → 0`
     (via `≤ ΔV / (2 M_k ε) → 0`), whereas
   - Sending `ε → 0⁺` first at each `k` yields `windowSuscLim ((k + 1)² + 1) (k + 1)`, which then
     converges to `1/2 ≠ 0` as `k → ∞`. -/
theorem limits_do_not_commute {dV : ℝ} (hdV : 0 < dV) :
    (Tendsto (fun N : ℕ => windowSuscLim (N + 1) (N + 1)) atTop (𝓝 (0 : ℝ)) ∧
     (∀ M : ℕ, Tendsto (fun N : ℕ => windowSuscLim N M) atTop (𝓝 (1 / 2 : ℝ))) ∧
     Tendsto (fun k : ℕ => windowSuscLim ((k + 1) ^ 2) (k + 1)) atTop (𝓝 (1 / 2 : ℝ)) ∧
     (0 : ℝ) ≠ 1 / 2) ∧
    ((∀ eps : ℝ, 0 < eps →
        Tendsto (fun k : ℕ =>
          windowSuscEps dV eps (chainDiv ((k + 1) ^ 2 + 1))
            (initWindow ((k + 1) ^ 2 + 1) (k + 1)))
          atTop (𝓝 (0 : ℝ))) ∧
     (∀ k : ℕ,
        Tendsto (fun eps : ℝ =>
          windowSuscEps dV eps (chainDiv ((k + 1) ^ 2 + 1))
            (initWindow ((k + 1) ^ 2 + 1) (k + 1)))
          (𝓝[>] 0) (𝓝 (windowSuscLim ((k + 1) ^ 2 + 1) (k + 1)))) ∧
     Tendsto (fun k : ℕ => windowSuscLim ((k + 1) ^ 2 + 1) (k + 1)) atTop (𝓝 (1 / 2 : ℝ))) := by
  have hsub : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ)) =
        fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      funext k; push_cast
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    rw [heq]
    exact (tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
  have hsub_lim : Tendsto (fun k : ℕ => windowSuscLim ((k + 1) ^ 2) (k + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := (largeN_scaling_limits hdV 0).2.1 (fun k => k + 1) (fun k => (k + 1) ^ 2) 0 hsub
    simpa using h
  have hsub1 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (((k + 1) ^ 2 + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
      (fun k => by positivity) (fun k => ?_)
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdenpos : (0 : ℝ) < (((k + 1) ^ 2 + 1 : ℕ) : ℝ) := by positivity
    dsimp only [Function.comp_apply]
    rw [div_le_div_iff₀ hdenpos hkpos]
    push_cast; nlinarith
  have hsub1_lim : Tendsto (fun k : ℕ => windowSuscLim ((k + 1) ^ 2 + 1) (k + 1))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := (largeN_scaling_limits hdV 0).2.1 (fun k => k + 1) (fun k => (k + 1) ^ 2 + 1) 0 hsub1
    simpa using h
  refine ⟨⟨(largeN_scaling_limits hdV 0).1 0 |>.2.2.2.2,
    fun M => (largeN_scaling_limits hdV 0).1 M |>.2.2.1, hsub_lim, by norm_num⟩, ?_, ?_, hsub1_lim⟩
  · intro eps heps
    have hlow : ∀ k : ℕ, (0 : ℝ) ≤
        windowSuscEps dV eps (chainDiv ((k + 1) ^ 2 + 1))
          (initWindow ((k + 1) ^ 2 + 1) (k + 1)) := by
      intro k
      have hN : 2 ≤ (k + 1) ^ 2 + 1 := by rw [sq]; nlinarith
      have hlt : k + 1 < (k + 1) ^ 2 + 1 := by rw [sq]; nlinarith
      have hcard : (initWindow ((k + 1) ^ 2 + 1) (k + 1)).card = k + 1 :=
        initWindow_card (by omega)
      exact ((windowSuscEps_strictAnti_and_bounds hN hdV (chainDiv ((k + 1) ^ 2 + 1))
        (chainDiv_range_iff hN) (initWindow ((k + 1) ^ 2 + 1) (k + 1))
        (by omega) (by omega)).1 eps heps).1.le
    have hhigh : ∀ k : ℕ,
        windowSuscEps dV eps (chainDiv ((k + 1) ^ 2 + 1))
          (initWindow ((k + 1) ^ 2 + 1) (k + 1)) ≤
        dV / (2 * ((k + 1 : ℕ) : ℝ) * eps) := by
      intro k
      exact chainDiv_initWindow_fixedEps_bound (by omega) (by rw [sq]; nlinarith) hdV heps
    have hupper : Tendsto (fun k : ℕ => dV / (2 * ((k + 1 : ℕ) : ℝ) * eps)) atTop (𝓝 0) := by
      have hrew : (fun k : ℕ => dV / (2 * ((k + 1 : ℕ) : ℝ) * eps)) =
          fun k : ℕ => (dV / (2 * eps)) * (1 / ((k + 1 : ℕ) : ℝ)) := by
        funext k; ring
      rw [hrew]
      simpa using (tendsto_one_div_atTop_nhds_zero_nat.comp
        (Filter.tendsto_add_atTop_nat 1)).const_mul (dV / (2 * eps))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlow hhigh
  · intro k
    have hN : 2 ≤ (k + 1) ^ 2 + 1 := by rw [sq]; nlinarith
    have hlt : k + 1 < (k + 1) ^ 2 + 1 := by rw [sq]; nlinarith
    have hcard : (initWindow ((k + 1) ^ 2 + 1) (k + 1)).card = k + 1 :=
      initWindow_card (by omega)
    simpa [hcard] using (windowSuscEps_tendsto (by omega) hdV (chainDiv ((k + 1) ^ 2 + 1))
      (chainDiv_range_iff hN) (initWindow ((k + 1) ^ 2 + 1) (k + 1)) (by omega)).2

/-- **Continuum-refinement limit at fixed physical volume `Ω > 0`:**
With `Δ_k = Ω / N_k → 0⁺` (`N_k → ∞`) and `M_k / N_k → r`:
1. The window-size formula `windowSuscLim N_k M_k` tends to `(1 - r) / 2`;
2. The shifted formula `(M_k Δ_k) θ_L² + windowSuscLim N_k M_k` tends to
   `r Ω θ_L² + (1 - r) / 2`. For `1 ≤ M_k ≤ N_k` and `im D_k = 1^⊥`, these two
   formulas give the regulator limits for windows of size `M_k`;
3. The diagonal correlator `((N_k - 1) / (2 Ω))` diverges UV-linearly to `+∞`, while for every
   `k` with `N_k ≠ 0` the off-diagonal correlator `-(1 / (2 (N_k (Ω / N_k))))` equals the constant
   `-1 / (2 Ω)` (negative since `Ω > 0`). -/
theorem fixed_volume_continuum_refinement {Omega : ℝ} (hOm : 0 < Omega) (thetaL : ℝ)
    (Mseq Nseq : ℕ → ℕ) (r : ℝ)
    (hNtop : Tendsto (fun k => (Nseq k : ℝ)) atTop atTop)
    (hratio : Tendsto (fun k => (Mseq k : ℝ) / (Nseq k : ℝ)) atTop (𝓝 r)) :
    Tendsto (fun k => windowSuscLim (Nseq k) (Mseq k)) atTop (𝓝 ((1 - r) / 2)) ∧
    Tendsto (fun k => (Mseq k : ℝ) * (Omega / (Nseq k : ℝ)) * thetaL ^ 2 +
        windowSuscLim (Nseq k) (Mseq k))
      atTop (𝓝 (r * Omega * thetaL ^ 2 + (1 - r) / 2)) ∧
    Tendsto (fun k => ((Nseq k : ℝ) - 1) / (2 * Omega)) atTop atTop ∧
    (∀ k : ℕ, Nseq k ≠ 0 →
      -(1 / (2 * ((Nseq k : ℝ) * (Omega / (Nseq k : ℝ))))) = -(1 / (2 * Omega))) := by
  have h1 := (largeN_scaling_limits one_pos thetaL).2.1 Mseq Nseq r hratio
  have h2 : Tendsto (fun k => (Mseq k : ℝ) * (Omega / (Nseq k : ℝ)) * thetaL ^ 2 +
      windowSuscLim (Nseq k) (Mseq k)) atTop (𝓝 (r * Omega * thetaL ^ 2 + (1 - r) / 2)) := by
    have hrew : (fun k => (Mseq k : ℝ) * (Omega / (Nseq k : ℝ)) * thetaL ^ 2 +
        windowSuscLim (Nseq k) (Mseq k)) =
        fun k => ((Mseq k : ℝ) / (Nseq k : ℝ)) * (Omega * thetaL ^ 2) +
          windowSuscLim (Nseq k) (Mseq k) := by
      funext k; ring
    rw [hrew]
    simpa [mul_assoc] using (hratio.mul_const (Omega * thetaL ^ 2)).add h1
  have h3 : Tendsto (fun k => ((Nseq k : ℝ) - 1) / (2 * Omega)) atTop atTop := by
    have hrew : (fun k => ((Nseq k : ℝ) - 1) / (2 * Omega)) =
        fun k => ((Nseq k : ℝ) - 1) * (1 / (2 * Omega)) := by
      funext k; ring
    rw [hrew]
    exact Filter.Tendsto.atTop_mul_const (by positivity) (hNtop.atTop_add tendsto_const_nhds)
  refine ⟨h1, h2, h3, fun k hkne => ?_⟩
  have hne : (Nseq k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkne
  field_simp [hne, hOm.ne']

/-- **Discrete Fourier transform of the zero-flux correlator:**
For every `N ≥ 1`, `ΔV > 0`, and momentum index `k : Fin N`:
`ΔV ∑_{j : Fin N} exp(-2π i k j / N) C_{0,j} = 0` at `k = 0` (full-volume suppression),
and `= 1 / 2` for every `k ≠ 0` (white noise on all nonzero modes, independent of `N` and `ΔV`). -/
theorem discrete_fourier_zero_flux {N : ℕ} (hN : 0 < N) {dV : ℝ} (hdV : 0 < dV) (k : Fin N) :
    (dV : ℂ) * ∑ j : Fin N,
      Complex.exp (-2 * (π : ℂ) * I * ((k.val * j.val : ℕ) : ℂ) / (N : ℂ)) *
        (zeroFluxCorr N dV ⟨0, hN⟩ j : ℂ) =
      if k.val = 0 then (0 : ℂ) else (1 / 2 : ℂ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  have hdVc : (dV : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdV.ne'
  let z : ℂ := Complex.exp (-2 * (π : ℂ) * I * (k.val : ℂ) / (N : ℂ))
  have hexp_pow : ∀ j : Fin N,
      Complex.exp (-2 * (π : ℂ) * I * ((k.val * j.val : ℕ) : ℂ) / (N : ℂ)) = z ^ j.val := by
    intro j
    simp only [z, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  simp_rw [hexp_pow]
  have hterm : ∀ j : Fin N,
      z ^ j.val * (zeroFluxCorr N dV ⟨0, hN⟩ j : ℂ) =
        (if j = ⟨0, hN⟩ then (1 / (2 * (dV : ℂ))) else 0) -
        (1 / (2 * (N : ℂ) * (dV : ℂ))) * z ^ j.val := by
    intro j
    unfold zeroFluxCorr
    by_cases hj : j = ⟨0, hN⟩
    · subst hj; simp; ring
    · have hne : (⟨0, hN⟩ : Fin N) ≠ j := fun h => hj h.symm
      simp [hj, hne]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdelta : ∑ j : Fin N, (if j = ⟨0, hN⟩ then (1 / (2 * (dV : ℂ))) else 0) =
      1 / (2 * (dV : ℂ)) := by
    simp
  rw [hdelta]
  have hgeom : ∑ j : Fin N, z ^ j.val = if k.val = 0 then (N : ℂ) else 0 := by
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]
      have hz1 : z = 1 := by simp [z, hk]
      simp [hz1]
    · simp only [hk, ↓reduceIte]
      have hz_ne : z ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hpiI : (2 : ℂ) * (π : ℂ) * I ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hrat : -((k.val : ℂ) / (N : ℂ)) = (n : ℂ) := by
          apply mul_right_cancel₀ hpiI
          calc -((k.val : ℂ) / (N : ℂ)) * (2 * (π : ℂ) * I)
              = -2 * (π : ℂ) * I * (k.val : ℂ) / (N : ℂ) := by ring
            _ = (n : ℂ) * (2 * (π : ℂ) * I) := hn
        have hreal : -((k.val : ℝ) / (N : ℝ)) = (n : ℝ) :=
          Complex.ofReal_injective (by simpa using hrat)
        have hgt : -((1 : ℝ)) < -((k.val : ℝ) / (N : ℝ)) := by
          have : (k.val : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast k.isLt)
          linarith
        have hlt : -((k.val : ℝ) / (N : ℝ)) < 0 := by
          have : 0 < (k.val : ℝ) / (N : ℝ) :=
            div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hNpos
          linarith
        rw [hreal] at hgt hlt
        have hn1 : (-1 : ℤ) < n := by exact_mod_cast hgt
        have hn2 : n < (0 : ℤ) := by exact_mod_cast hlt
        omega
      have hzN : z ^ N = 1 := by
        simp only [z, ← Complex.exp_natCast_mul]
        rw [Complex.exp_eq_one_iff]
        refine ⟨-(k.val : ℤ), ?_⟩
        push_cast; field_simp [hNc]
      rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j) N, geom_sum_eq hz_ne, hzN, sub_self, zero_div]
  rw [hgeom]
  split_ifs
  · field_simp [hdVc, hNc]; ring
  · field_simp [hdVc]; ring

/-- **Rescaled subvolume susceptibility comparison (`#EQ-94`, `T001_198.rescaling_iff_from_true_correlator`):**
Under `L_μ = α K_μ` (hence `∂·K = q / α`; for `χ₀ > 0`, `N ≥ 1`, and any `M : ℕ`):
1. At the true rescaling `α_true = 1 / √(2 χ₀)`: `(1 / α_true²) * windowSuscLim N M = χ₀ * (1 - M / N)`,
   `(1 / α_true²) * (1 / 2) = χ₀`, and `(1 / α_true²) * windowSuscLim N N = 0`;
2. At the printed `#EQ-94` rescaling `α_paper = 2 / √χ₀`:
   `(1 / α_paper²) * windowSuscLim N M = (χ₀ / 8) * (1 - M / N)`, `(1 / α_paper²) * (1 / 2) = χ₀ / 8`,
   `(1 / α_paper²) * windowSuscLim N N = 0`, and for every `M < N` the two rescaled
   size formulas differ by a factor of `8`. For `ΔV > 0`, `im D = 1^⊥` and
   `0 < M = |W|`, these formulas give rescaled susceptibility limits. -/
theorem rescaled_subvolume_susceptibility {chi0 : ℝ} (hchi : 0 < chi0) {N M : ℕ}
    (hN : 0 < N) :
    let alpha_true := 1 / Real.sqrt (2 * chi0)
    let alpha_paper := 2 / Real.sqrt chi0
    (1 / alpha_true ^ 2) * windowSuscLim N M = chi0 * (1 - (M : ℝ) / (N : ℝ)) ∧
    (1 / alpha_true ^ 2) * (1 / 2 : ℝ) = chi0 ∧
    (1 / alpha_paper ^ 2) * windowSuscLim N M = (chi0 / 8) * (1 - (M : ℝ) / (N : ℝ)) ∧
    (1 / alpha_paper ^ 2) * (1 / 2 : ℝ) = chi0 / 8 ∧
    (M < N → (1 / alpha_paper ^ 2) * windowSuscLim N M ≠
      (1 / alpha_true ^ 2) * windowSuscLim N M) ∧
    (1 / alpha_true ^ 2) * windowSuscLim N N = 0 ∧
    (1 / alpha_paper ^ 2) * windowSuscLim N N = 0 := by
  intro alpha_true alpha_paper
  have hsq2 : Real.sqrt (2 * chi0) ^ 2 = 2 * chi0 := Real.sq_sqrt (by positivity)
  have hsq1 : Real.sqrt chi0 ^ 2 = chi0 := Real.sq_sqrt hchi.le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 1 / alpha_true ^ 2 = 2 * chi0 := by
    simp only [alpha_true, div_pow, one_pow, hsq2]; field_simp [hchi.ne']
  have h2 : 1 / alpha_paper ^ 2 = chi0 / 4 := by
    simp only [alpha_paper, div_pow, hsq1]; field_simp [hchi.ne']; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; unfold windowSuscLim; ring
  · rw [h1]; ring
  · rw [h2]; unfold windowSuscLim; ring
  · rw [h2]; ring
  · intro hMN heq
    rw [h1, h2] at heq
    unfold windowSuscLim at heq
    have hlt : (M : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast hMN)
    nlinarith
  · unfold windowSuscLim; rw [div_self hNpos.ne']; ring
  · unfold windowSuscLim; rw [div_self hNpos.ne']; ring

/-! ============================================================================
## Section 5: Literature Provenance Records (`Ai:2024cnp`)
============================================================================ -/

/-- Headline provenance record for `Ai:2024cnp#EQ-93` (`qq:EFT`, `cpconservation.tex` L1067–1073). -/
def eq93_chain_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-93"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_203.chainDiv_correlator_tendsto"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1067
    lineEnd := 1073
    latexLabel := some "qq:EFT"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-69", "Ai:2024cnp#ASSUMP-70"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#CLAIM-128` (`cpconservation.tex` L1097). -/
def claim128_subvolume_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-128"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_203.windowSuscEps_tendsto"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1097
    lineEnd := 1097
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-69", "Ai:2024cnp#ASSUMP-71", "Ai:2024cnp#ASSUMP-74"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#CLAIM-130` (`cpconservation.tex` L1101–1102). -/
def claim130_scaling_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-130"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_203.largeN_scaling_limits"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1101
    lineEnd := 1102
    latexLabel := none
  }
  assumptions := []
  validityLimits := ["Ai:2024cnp#LIMIT-47"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_203
