/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_24
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# T001-57: Local and global topological susceptibilities under both limit orders

Source: `Ai:2024cnp` (`arXiv:2404.16026v2`), `reply_to_recents.tex:L84–L92`: the local
susceptibility `#DEF-02` (`∫_Ω ⟨FF̃(x) FF̃(0)⟩`, correlator taken in infinite volume first), the
global susceptibility `#DEF-03` (`(1/Ω) ∫_Ω ∫_Ω ⟨FF̃(x) FF̃(y)⟩`), and the claim `#CLAIM-03` that
the global one vanishes when `Ω → ∞` is taken before summing over sectors and is nonzero in the
other order, while the local one does not depend on the order.

**Toy model.** The quantum rotor of T001-16/T001-24/T001-32 in Euclidean time `β` (playing the
role of `Ω`). In winding sector `k` with endpoint shift `s`, the topological-density correlator
is a contact term plus a constant (`Ai:2025quf#EQ-01`):
`F_k(τ, τ') = c δ(τ - τ') + rotorSmoothTerm m β (2π (k + s))`, `c = rotorContactSusceptibility m`,
and the one-point function is `(k + s)/β`. Sectors are weighted by T001-16's `weight` with
twist `t = θ/(2π)`.

## Results

1. **Integrals of a contact-plus-constant correlator** (`windowIntegral_eq`,
   `setIntegral_windowIntegral`). For `a ≤ b`, the window integral `∫_a^b (C δ(τ - τ') + S) dτ` is
   `[τ' ∈ [a,b]] C + (b - a) S`, and the double integral over `[a,b]²` is
   `(b - a) C + (b - a)² S`.
2. **Sector averages** (`sector_average`, `sector_average_tsum`). For `m ≠ 0`, `β ≠ 0` and weights
   `w` with nonzero total weight, the connected, sector-averaged correlator is `c δ + smoothConn c V β`, where
   `smoothConn c V β = (V - c)/β` and `V = (⟨k²⟩ - ⟨k⟩²)/β` (`normVar`). This holds exactly for a
   finite sector set, and for all of `ℤ` when the three moment series are summable (with nonzero
   total weight `∑' w`). The shift
   `s` drops out.
3. **The two susceptibilities in terms of `V`.** The global susceptibility (double integral over
   `[-β/2, β/2]` divided by `β`) equals `V` exactly for `β > 0` (`globalSusc_eq`). For a window
   `[a, b]` with `a ≤ 0 ≤ b`, the window integral with the second insertion at `0` is
   `c + (b - a)(V - c)/β` (`localWindow_eq`).
4. **Abstract classification.** If `V(β)/β → L`, the window integral at a fixed window `[a, b] ∋ 0`
   tends to `c + (b - a) L` (`localWindow_tendsto_of_scaled`). So the local susceptibility is `c`
   for every window when `L = 0` (`localWindow_tendsto`), which holds whenever `V` converges
   (`scaled_tendsto_zero`). If `L ≠ 0` the limit depends on the window length
   (`local_window_dependent`). If `V → L'`, then `χ_glob → L'` (`globalSusc_tendsto`), and
   `χ_glob → c` iff `L' = c` (`global_tendsto_contact_iff`).
5. **Volume first, finite cutoff** (`cutoffVar`). For a finite sector set `K` whose limiting
   denominator `∑_{k∈K} e^{2πitk}` is nonzero: `χ_glob → 0` (`volumeFirst_global`) and the local
   susceptibility is `c` (`volumeFirst_local`). In a single sector `χ_glob = 0` for every `β > 0`
   (`fixedSector_global`) and the local susceptibility is still `c` (`fixedSector_local`).
6. **Volume first, zeros of the phase sum** (symmetric windows, T001-24). For `m ≠ 0`, if
   `∑_{|k| ≤ N} e^{2πitk} = 0`, then `‖χ_glob‖ → ∞` (`volumeFirst_exceptional_global`), and for
   windows with `a ≤ 0 ≤ b` the window integral tends to `c + (b - a) κ` with T001-24's
   `coefficient` `κ ≠ 0` (`volumeFirst_exceptional_local`).
7. **Sectors summed first** (T001-16's `connected`). For `m > 0` and twists off the
   half-integers, `χ_glob → c` and the local susceptibility is `c` (`sumFirst_agree`). At a
   half-integer twist with `1 + e^{2πis} ≠ 0`, `Re χ_glob → -∞`
   (`sumFirst_half_global`) and the window integral tends to `c + (b - a) λ` with `λ ≠ 0`
   (`sumFirst_half_local`, `sumFirst_half_coefficient_ne_zero`).
8. **Order of limits** (`order_of_limits`). For `m > 0`, a twist off the half-integers and a
   finite sector set with nonzero limiting denominator, the global susceptibility tends to `0`
   with the volume first and to `c ≠ 0` with the sectors summed first, while the local
   susceptibility is `c` in both orders.

**Scope.** The rotor correlator decomposition is an input (as in T001-32). The susceptibilities
are the connected ones. The local susceptibility is the `β → ∞` limit of the window integral at
a fixed window, i.e. the infinite-volume correlator integrated over that window. No statement is
made about four-dimensional Yang–Mills correlators or their renormalization.

- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.LocalGlobal

open Filter Topology Set MeasureTheory
open LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel

/-! ## Integrals of a contact-plus-constant correlator -/

/-- `∫_a^b (C δ(τ - τ') + S) dτ`: the contact term is integrated against a Dirac measure at `τ'`. -/
noncomputable def windowIntegral (C S : ℂ) (a b τ' : ℝ) : ℂ :=
  (∫ _ in Icc a b, C ∂Measure.dirac τ') + ∫ _ in Icc a b, S

theorem windowIntegral_eq (C S : ℂ) {a b : ℝ} (τ' : ℝ) (hab : a ≤ b) :
    windowIntegral C S a b τ' = (if τ' ∈ Icc a b then C else 0) + ((b - a : ℝ) : ℂ) * S := by
  rw [windowIntegral, setIntegral_dirac, setIntegral_const, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab), Complex.real_smul]

/-- The double integral over `[a, b]²` is `(b - a) C + (b - a)² S`. -/
theorem setIntegral_windowIntegral (C S : ℂ) {a b : ℝ} (hab : a ≤ b) :
    ∫ τ' in Icc a b, windowIntegral C S a b τ' =
      ((b - a : ℝ) : ℂ) * C + ((b - a : ℝ) : ℂ) ^ 2 * S := by
  have hcongr : ∫ τ' in Icc a b, windowIntegral C S a b τ' =
      ∫ _ in Icc a b, (C + ((b - a : ℝ) : ℂ) * S) := by
    refine setIntegral_congr_fun measurableSet_Icc (fun τ' h => ?_)
    rw [windowIntegral_eq C S τ' hab]
    simp only [h, ↓reduceIte]
  rw [hcongr, setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab),
    Complex.real_smul]
  ring

/-! ## Sector averages -/

/-- Smooth density of the connected, sector-averaged correlator: `(V - c) / β`. -/
noncomputable def smoothConn (c : ℝ) (V : ℂ) (β : ℝ) : ℂ := (V - c) / β

/-- Normalized winding variance `(M₂/M₀ - (M₁/M₀)²)/β` from moments `M₀, M₁, M₂`. -/
noncomputable def normVar (M0 M1 M2 : ℂ) (β : ℝ) : ℂ := (M2 / M0 - (M1 / M0) ^ 2) / β

/-- Sector smooth density as a complex number. -/
noncomputable def sectorSmooth (m β s : ℝ) (k : ℤ) : ℂ :=
  (rotorSmoothTerm m β (2 * Real.pi * ((k : ℝ) + s)) : ℂ)

/-- Sector one-point density `(k + s)/β`. -/
noncomputable def sectorMean (β s : ℝ) (k : ℤ) : ℂ := (((k : ℝ) + s) / β : ℝ)

theorem sectorSmooth_eq (m β s : ℝ) (k : ℤ) (hm : m ≠ 0) (hβ : β ≠ 0) :
    sectorSmooth m β s k = -((rotorContactSusceptibility m : ℂ) / β) +
      (((k : ℂ) + s) / β) ^ 2 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  unfold sectorSmooth rotorSmoothTerm rotorContactSusceptibility
  push_cast
  field_simp
  ring

/-- Algebraic core: linear averages of the sector densities give `smoothConn c V β`. -/
theorem conn_core (c : ℝ) {β : ℝ} (hβ : β ≠ 0) (s : ℝ) {M0 M1 M2 A B : ℂ} (h0 : M0 ≠ 0)
    (hA : A = -((c : ℂ) / β) * M0 + (M2 + 2 * s * M1 + s ^ 2 * M0) / (β : ℂ) ^ 2)
    (hB : B = (M1 + s * M0) / β) :
    A / M0 - (B / M0) ^ 2 = smoothConn c (normVar M0 M1 M2 β) β := by
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  rw [hA, hB]
  unfold smoothConn normVar
  field_simp
  ring

/-- **Finite sector average.** For a finite sector set with nonzero total weight, the connected
average of the sector correlators has smooth density `smoothConn c V β` with `V = normVar`. -/
theorem sector_average (K : Finset ℤ) (w : ℤ → ℂ) {m β : ℝ} (s : ℝ) (hm : m ≠ 0) (hβ : β ≠ 0)
    (h0 : ∑ k ∈ K, w k ≠ 0) :
    (∑ k ∈ K, w k * sectorSmooth m β s k) / (∑ k ∈ K, w k) -
        ((∑ k ∈ K, w k * sectorMean β s k) / (∑ k ∈ K, w k)) ^ 2 =
      smoothConn (rotorContactSusceptibility m)
        (normVar (∑ k ∈ K, w k) (∑ k ∈ K, (k : ℂ) * w k) (∑ k ∈ K, (k : ℂ) ^ 2 * w k) β) β := by
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  apply conn_core _ hβ s h0
  · rw [show (∑ k ∈ K, w k * sectorSmooth m β s k) =
        ∑ k ∈ K, (-((rotorContactSusceptibility m : ℂ) / β) * w k +
          ((k : ℂ) ^ 2 * w k + 2 * s * ((k : ℂ) * w k) + (s : ℂ) ^ 2 * w k) / (β : ℂ) ^ 2) from
        Finset.sum_congr rfl (fun k _ => by
          rw [sectorSmooth_eq m β s k hm hβ]; field_simp; ring)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · rw [show (∑ k ∈ K, w k * sectorMean β s k) =
        ∑ k ∈ K, ((k : ℂ) * w k + (s : ℂ) * w k) / β from
        Finset.sum_congr rfl (fun k _ => by unfold sectorMean; push_cast; field_simp)]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Sector average over all of `ℤ`.** The same identity, assuming the moment series
`∑ w k`, `∑ k w k` and `∑ k² w k` are summable. -/
theorem sector_average_tsum (w : ℤ → ℂ) {m β : ℝ} (s : ℝ) (hm : m ≠ 0) (hβ : β ≠ 0)
    (hs0 : Summable w) (hs1 : Summable fun k : ℤ => (k : ℂ) * w k)
    (hs2 : Summable fun k : ℤ => (k : ℂ) ^ 2 * w k) (h0 : ∑' k, w k ≠ 0) :
    (∑' k, w k * sectorSmooth m β s k) / (∑' k, w k) -
        ((∑' k, w k * sectorMean β s k) / (∑' k, w k)) ^ 2 =
      smoothConn (rotorContactSusceptibility m)
        (normVar (∑' k, w k) (∑' k : ℤ, (k : ℂ) * w k) (∑' k : ℤ, (k : ℂ) ^ 2 * w k) β) β := by
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  set c : ℂ := (rotorContactSusceptibility m : ℂ)
  apply conn_core _ hβ s h0
  · have hterm : ∀ k : ℤ, w k * sectorSmooth m β s k =
        (-(c / β) + (s : ℂ) ^ 2 / (β : ℂ) ^ 2) * w k + (1 / (β : ℂ) ^ 2) * ((k : ℂ) ^ 2 * w k) +
          (2 * s / (β : ℂ) ^ 2) * ((k : ℂ) * w k) := by
      intro k
      rw [sectorSmooth_eq m β s k hm hβ]
      field_simp
      ring
    rw [tsum_congr hterm, ((hs0.mul_left _).add (hs2.mul_left _)).tsum_add (hs1.mul_left _),
      (hs0.mul_left _).tsum_add (hs2.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left]
    ring
  · have hterm : ∀ k : ℤ, w k * sectorMean β s k =
        (1 / (β : ℂ)) * ((k : ℂ) * w k) + ((s : ℂ) / β) * w k := by
      intro k
      unfold sectorMean
      push_cast
      field_simp
    rw [tsum_congr hterm, (hs1.mul_left _).tsum_add (hs0.mul_left _), tsum_mul_left,
      tsum_mul_left]
    ring

/-! ## The two susceptibilities -/

/-- Global susceptibility: `(1/β) ∫∫` of the connected averaged correlator over `[-β/2, β/2]²`. -/
noncomputable def globalSusc (c : ℝ) (V : ℂ) (β : ℝ) : ℂ :=
  (β : ℂ)⁻¹ *
    ∫ τ' in Icc (-β / 2) (β / 2), windowIntegral c (smoothConn c V β) (-β / 2) (β / 2) τ'

/-- Window integral of the connected averaged correlator over `[a, b]`, second insertion at `0`.
Its `β → ∞` limit at fixed `[a, b]` is the local susceptibility. -/
noncomputable def localWindow (c : ℝ) (V : ℂ) (β a b : ℝ) : ℂ :=
  windowIntegral c (smoothConn c V β) a b 0

/-- **The global susceptibility equals the normalized variance**, for every `β > 0`. -/
theorem globalSusc_eq (c : ℝ) (V : ℂ) {β : ℝ} (hβ : 0 < β) : globalSusc c V β = V := by
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  unfold globalSusc
  rw [setIntegral_windowIntegral _ _ (by linarith)]
  unfold smoothConn
  have : ((β / 2 - -β / 2 : ℝ) : ℂ) = β := by push_cast; ring
  rw [this]
  field_simp
  ring

theorem localWindow_eq (c : ℝ) (V : ℂ) (β : ℝ) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    localWindow c V β a b = c + ((b - a : ℝ) : ℂ) * ((V - c) / β) := by
  unfold localWindow smoothConn
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  rw [windowIntegral_eq _ _ 0 (by linarith)]
  simp only [h0, ↓reduceIte]

/-! ## Abstract classification -/

theorem tendsto_inv_ofReal : Tendsto (fun β : ℝ => ((β : ℂ))⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero

/-- If `V(β)/β → L`, the window integral at a fixed window `[a, b] ∋ 0` tends to `c + (b - a) L`. -/
theorem localWindow_tendsto_of_scaled (c : ℝ) {V : ℝ → ℂ} {L : ℂ}
    (hV : Tendsto (fun β => V β / β) atTop (𝓝 L)) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Tendsto (fun β => localWindow c (V β) β a b) atTop
      (𝓝 ((c : ℂ) + ((b - a : ℝ) : ℂ) * L)) := by
  have hc : Tendsto (fun β : ℝ => (c : ℂ) / β) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_ofReal.const_mul (c : ℂ)
  have h := (hV.sub hc).const_mul ((b - a : ℝ) : ℂ) |>.const_add (c : ℂ)
  rw [sub_zero] at h
  refine h.congr (fun β => ?_)
  rw [localWindow_eq c (V β) β ha hb, sub_div]

/-- If `V(β)/β → 0`, the local susceptibility is the contact coefficient for every window
containing `0`. -/
theorem localWindow_tendsto (c : ℝ) {V : ℝ → ℂ} (hV : Tendsto (fun β => V β / β) atTop (𝓝 0))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Tendsto (fun β => localWindow c (V β) β a b) atTop (𝓝 (c : ℂ)) := by
  simpa using localWindow_tendsto_of_scaled c hV ha hb

theorem scaled_tendsto_zero {V : ℝ → ℂ} {L : ℂ} (hV : Tendsto V atTop (𝓝 L)) :
    Tendsto (fun β => V β / β) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using hV.mul tendsto_inv_ofReal

theorem globalSusc_tendsto (c : ℝ) {V : ℝ → ℂ} {L : ℂ} (hV : Tendsto V atTop (𝓝 L)) :
    Tendsto (fun β => globalSusc c (V β) β) atTop (𝓝 L) :=
  hV.congr' (eventually_gt_atTop 0 |>.mono fun β hβ => (globalSusc_eq c (V β) hβ).symm)

/-- If `V → L`, the global susceptibility tends to the contact coefficient iff `L = c`. -/
theorem global_tendsto_contact_iff (c : ℝ) {V : ℝ → ℂ} {L : ℂ} (hV : Tendsto V atTop (𝓝 L)) :
    Tendsto (fun β => globalSusc c (V β) β) atTop (𝓝 (c : ℂ)) ↔ L = c :=
  ⟨fun h => tendsto_nhds_unique (globalSusc_tendsto c hV) h,
    fun h => h ▸ globalSusc_tendsto c hV⟩

/-- If `V(β)/β → L ≠ 0`, windows of different lengths give different limits. -/
theorem local_window_dependent (c : ℝ) {L : ℂ} (hL : L ≠ 0) {a b a' b' : ℝ}
    (hlen : b - a ≠ b' - a') :
    (c : ℂ) + ((b - a : ℝ) : ℂ) * L ≠ (c : ℂ) + ((b' - a' : ℝ) : ℂ) * L := by
  intro h
  have h2 : (((b - a : ℝ) : ℂ) - ((b' - a' : ℝ) : ℂ)) * L = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hlen (by exact_mod_cast sub_eq_zero.mp h3)
  · exact hL h3

/-! ## Volume first: finite sector sets -/

/-- Normalized winding variance over a finite sector set with T001-16's weights at
`a = 2πm/β`. -/
noncomputable def cutoffVar (K : Finset ℤ) (m s t β : ℝ) : ℂ :=
  normVar (cutoffMoment K 0 (2 * Real.pi * m / β) s t) (cutoffMoment K 1 (2 * Real.pi * m / β) s t)
    (cutoffMoment K 2 (2 * Real.pi * m / β) s t) β

theorem cutoffVar_tendsto_zero (K : Finset ℤ) (m s t : ℝ) (hK : cutoffMoment K 0 0 s t ≠ 0) :
    Tendsto (cutoffVar K m s t) atTop (𝓝 0) := by
  refine (cutoff_connected_tendsto_zero K m s t hK).congr (fun β => ?_)
  simp [cutoffVar, normVar, div_eq_mul_inv]

/-- **Volume first, global.** For a finite sector set with nonzero limiting denominator,
`χ_glob → 0`. -/
theorem volumeFirst_global (K : Finset ℤ) (m s t : ℝ) (hK : cutoffMoment K 0 0 s t ≠ 0) :
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m) (cutoffVar K m s t β) β) atTop
      (𝓝 0) :=
  globalSusc_tendsto _ (cutoffVar_tendsto_zero K m s t hK)

/-- **Volume first, local.** For a finite sector set with nonzero limiting denominator, the
local susceptibility is the contact coefficient. -/
theorem volumeFirst_local (K : Finset ℤ) (m s t : ℝ) (hK : cutoffMoment K 0 0 s t ≠ 0)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Tendsto (fun β => localWindow (rotorContactSusceptibility m) (cutoffVar K m s t β) β a b)
      atTop (𝓝 (rotorContactSusceptibility m : ℂ)) :=
  localWindow_tendsto _ (scaled_tendsto_zero (cutoffVar_tendsto_zero K m s t hK)) ha hb

theorem cutoffVar_singleton (k₀ : ℤ) (m s t β : ℝ) : cutoffVar {k₀} m s t β = 0 := by
  have hw : weight (2 * Real.pi * m / β) s t k₀ ≠ 0 := Complex.exp_ne_zero _
  simp only [cutoffVar, normVar, cutoffMoment, Finset.sum_singleton, pow_zero, one_mul, pow_one]
  field_simp
  ring

/-- **Fixed sector, global:** `χ_glob = 0` for every `β > 0`. -/
theorem fixedSector_global (k₀ : ℤ) (m s t : ℝ) {β : ℝ} (hβ : 0 < β) :
    globalSusc (rotorContactSusceptibility m) (cutoffVar {k₀} m s t β) β = 0 := by
  rw [globalSusc_eq _ _ hβ, cutoffVar_singleton]

/-- **Fixed sector, local:** the local susceptibility is the contact coefficient. -/
theorem fixedSector_local (k₀ : ℤ) (m s t : ℝ) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Tendsto (fun β => localWindow (rotorContactSusceptibility m) (cutoffVar {k₀} m s t β) β a b)
      atTop (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  refine localWindow_tendsto _ ?_ ha hb
  simp only [cutoffVar_singleton, zero_div]
  exact tendsto_const_nhds

/-! ## Volume first: zeros of the phase sum (symmetric windows) -/

theorem cutoffVar_eq_susceptibility (N : ℕ) (m s t β : ℝ) :
    cutoffVar (sectorWindow N) m s t β = FixedCutoff.susceptibility N m s t β := by
  simp [cutoffVar, normVar, FixedCutoff.susceptibility, FixedCutoff.Z, div_eq_mul_inv]

/-- At a zero of the phase sum, `‖χ_glob‖ → ∞` with the volume first. -/
theorem volumeFirst_exceptional_global (N : ℕ) (m s t : ℝ) (hm : m ≠ 0)
    (h : phaseWindowSum (2 * Real.pi * t) N = 0) :
    Tendsto (fun β => ‖globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s t β) β‖) atTop atTop := by
  refine (FixedCutoff.norm_atTop N m s t hm h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [globalSusc_eq _ _ hβ, cutoffVar_eq_susceptibility]

/-- At a zero of the phase sum, the window integral tends to `c + (b - a) κ` with
`κ = coefficient N m s (2πt) ≠ 0`, so it depends on the window. -/
theorem volumeFirst_exceptional_local (N : ℕ) (m s t : ℝ) (hm : m ≠ 0)
    (h : phaseWindowSum (2 * Real.pi * t) N = 0) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    FixedCutoff.coefficient N m s (2 * Real.pi * t) ≠ 0 ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s t β) β a b) atTop
      (𝓝 ((rotorContactSusceptibility m : ℂ) +
        ((b - a : ℝ) : ℂ) * FixedCutoff.coefficient N m s (2 * Real.pi * t))) := by
  refine ⟨FixedCutoff.coefficient_ne_zero s hm h, localWindow_tendsto_of_scaled _ ?_ ha hb⟩
  simp only [cutoffVar_eq_susceptibility]
  exact FixedCutoff.linear_limit N m s t hm h

/-! ## Sectors summed first -/

/-- **Sectors summed first, twists off the half-integers:** both susceptibilities tend to the
contact coefficient. -/
theorem sumFirst_agree (m s t : ℝ) (hm : 0 < m) (ht : ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m) (connected m β s t) β) atTop
        (𝓝 (rotorContactSusceptibility m : ℂ)) ∧
      Tendsto (fun β => localWindow (rotorContactSusceptibility m) (connected m β s t) β a b)
        atTop (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  have hV := (connected_tendsto_contact_off_half_integer m s t hm ht).2
  exact ⟨globalSusc_tendsto _ hV, localWindow_tendsto _ (scaled_tendsto_zero hV) ha hb⟩

/-- The half-integer coefficient of T001-16, `-(u/(1+u)²)/(4π²m²)` with `u = e^{2πis}`. -/
noncomputable def halfCoefficient (m s : ℝ) : ℂ :=
  -(Complex.exp (2 * ↑Real.pi * Complex.I * ↑s) /
      (1 + Complex.exp (2 * ↑Real.pi * Complex.I * ↑s)) ^ 2) /
    (4 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2)

theorem sumFirst_half_coefficient_ne_zero (m s : ℝ) (hm : 0 < m)
    (hs : 1 + Complex.exp (2 * ↑Real.pi * Complex.I * ↑s) ≠ 0) : halfCoefficient m s ≠ 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  unfold halfCoefficient
  exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ hs)))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ)) (pow_ne_zero _ hmC))

/-- **Sectors summed first, half-integer twist, global:** `Re χ_glob → -∞`. -/
theorem sumFirst_half_global (m s : ℝ) (r : ℤ) (hm : 0 < m)
    (hs : 1 + Complex.exp (2 * ↑Real.pi * Complex.I * ↑s) ≠ 0) :
    Tendsto (fun β => (globalSusc (rotorContactSusceptibility m)
      (connected m β s ((r : ℝ) + 1 / 2)) β).re) atTop atBot := by
  refine (connected_real_tendsto_atBot_half_integer m s r hm hs).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [globalSusc_eq _ _ hβ]

/-- **Sectors summed first, half-integer twist, local:** the window integral tends to
`c + (b - a) λ` with `λ = halfCoefficient m s ≠ 0`, so it depends on the window. -/
theorem sumFirst_half_local (m s : ℝ) (r : ℤ) (hm : 0 < m)
    (hs : 1 + Complex.exp (2 * ↑Real.pi * Complex.I * ↑s) ≠ 0) {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) :
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (connected m β s ((r : ℝ) + 1 / 2)) β a b) atTop
      (𝓝 ((rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * halfCoefficient m s)) :=
  localWindow_tendsto_of_scaled _ (connected_scaled_tendsto_half_integer m s r hm hs).2 ha hb

/-! ## Order of limits -/

/-- **Order of limits.** For `m > 0`, a twist off the half-integers and a finite sector set with
nonzero limiting denominator: with the volume first, `χ_glob → 0`; with the sectors summed first,
`χ_glob → c ≠ 0`; the local susceptibility is `c` in both orders. -/
theorem order_of_limits (K : Finset ℤ) (m s t : ℝ) (hm : 0 < m)
    (ht : ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2) (hK : cutoffMoment K 0 0 s t ≠ 0) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) :
    rotorContactSusceptibility m ≠ 0 ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m) (cutoffVar K m s t β) β) atTop
      (𝓝 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m) (connected m β s t) β) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m) (cutoffVar K m s t β) β a b)
      atTop (𝓝 (rotorContactSusceptibility m : ℂ)) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m) (connected m β s t) β a b)
      atTop (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  have hc : rotorContactSusceptibility m ≠ 0 := by
    unfold rotorContactSusceptibility; positivity
  obtain ⟨hg, hl⟩ := sumFirst_agree m s t hm ht ha hb
  exact ⟨hc, volumeFirst_global K m s t hK, hg, volumeFirst_local K m s t hK ha hb, hl⟩

/-! ## Provenance -/

/-- Provenance: order sensitivity of the global susceptibility (`Ai:2024cnp#CLAIM-03`). -/
def t001_57_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.LocalGlobal.order_of_limits"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 84
    lineEnd := 92
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.LocalGlobal
