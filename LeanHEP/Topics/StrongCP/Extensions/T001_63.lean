/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Common.Regime
import LeanHEP.Topics.StrongCP.Extensions.T001_57
import Mathlib.NumberTheory.Real.Irrational

/-!
# T001-63: Large-window and outer-cutoff limits of the rotor local susceptibility

Source: `Ai:2024cnp` (`arXiv:2404.16026v2`), `reply_to_recents.tex:L84–L92` (`#DEF-02`, `#DEF-03`,
`#CLAIM-03`). This file extends T001-57 (`LocalGlobal`), which compared the global
susceptibility `χ_glob = globalSusc` with the window integral `localWindow` of the
connected, sector-averaged rotor correlator. It uses the rotor model of T001-16/T001-24 with
mass `m`, endpoint shift `s`, twist `t = θ/(2π)` and contact coefficient
`c = rotorContactSusceptibility m`.

## Results

1. **Large windows after `β → ∞`.** If `V(β)/β → L`, the `β → ∞` limit of the window integral
   over `[a, b] ∋ 0` is `localLimit c L a b = c + (b - a) L`. As `a → -∞`, `b → +∞` this tends to
   `c` iff `L = 0`; for `L ≠ 0` its norm diverges (`largeWindow_tendsto_iff`,
   `largeWindow_norm_tendsto_atTop`). In the language of `IteratedLimit` (inner `β → ∞`,
   outer `(a, b) → (-∞, +∞)`), the iterated limit exists, with value `A`, iff `L = 0` and `A = c`
   (`largeWindow_iteratedLimit_iff`).
2. **Windows growing with `β`.** For the symmetric window of length `ℓ(β) ≥ 0`, if `V → L'` and
   `ℓ(β)/β → λ`, the window integral tends to `c + λ (L' - c)` (`growingWindow_tendsto`). So
   windows that grow more slowly than `β` (`λ = 0`) give `c`, and the full window `ℓ = β`
   reproduces `χ_glob` exactly for `β > 0` (`localWindow_full_eq_globalSusc`). If instead
   `V(β)/β → L ≠ 0` and `ℓ → ∞`, the norm diverges (`growingWindow_norm_tendsto_atTop`).
3. **The coefficient on the exceptional locus does not depend on `N`.** For `m ≠ 0`, at a zero
   of the phase sum `∑_{|k| ≤ N} e^{2πitk}`, T001-24's coefficient equals
   `zeroCoefficient m s t = tan²(πt) / (4π⁴m²(1 - 2is tan(πt))²)`
   (`coefficient_eq_zeroCoefficient`), which is nonzero (`zeroCoefficient_ne_zero`). The phase sum
   never vanishes at two consecutive cutoffs (`phaseWindowSum_succ_ne_zero`).
4. **Volume first at cutoff `N`.** For `m ≠ 0` and `a ≤ 0 ≤ b`, the window integral at the symmetric
   cutoff `N` tends to `volLocalLimit = c + (b - a) · [S_N = 0] · zeroCoefficient`
   (`volumeFirst_local_limit`). `χ_glob` at cutoff `N` converges iff the phase sum is nonzero
   (`volumeFirst_global_exists_iff`); its limit is then `0` (T001-57's `volumeFirst_global`).
5. **Outer cutoff `N → ∞` after `β → ∞`.** For `m ≠ 0`, the iterated limit of `χ_glob` exists, with
   value `A`, iff the phase sum is eventually nonzero in `N` and `A = 0`
   (`volumeFirst_outer_global_iff`). For `a ≤ 0 ≤ b` with `a ≠ b`, the iterated limit of the window
   integral exists, with value `A`, iff the phase sum is eventually nonzero and `A = c`
   (`volumeFirst_outer_local_iff`). For irrational `t` both iterated limits exist (values `0`
   and `c`; `volumeFirst_outer_irrational`). For `t = p/q` in lowest terms (`q > 0`) each
   exists iff `q = 1` or `q` is even (`volumeFirst_outer_rat_global_iff`,
   `volumeFirst_outer_rat_local_iff`). For odd `q ≥ 3` the cancelling cutoffs
   `N ≡ (q-1)/2 (mod q)` recur infinitely often (`frequently_zero_odd_denom`) and neither iterated
   limit exists.
6. **Sectors first.** For `m > 0`, `1 + e^{2πis} ≠ 0` and `a ≤ 0 ≤ b`, the window integral of
   T001-16's `connected` tends to `sumLocalLimit = c + (b - a) · [t ∈ ℤ + 1/2] · halfCoefficient`
   (`sumFirst_local_limit`), and `χ_glob` converges iff `t ∉ ℤ + 1/2`
   (`sumFirst_global_exists_iff`).
7. **Order of limits, unified.** Under the hypotheses of 6, with `a ≠ b` and a cutoff `N`, the two
   local limits agree iff the phase sum at `N` is nonzero and `t ∉ ℤ + 1/2`
   (`local_order_independent_iff`). Whenever both global limits exist they are `0` and `c ≠ 0`
   (`global_order_dependent`). At a half-integer twist (`order_of_limits_half_integer`) the volume
   first gives `χ_glob → 0`, local `c`, and large-window limit `c`. The sectors first give
   `Re χ_glob → -∞` and local `c + (b - a) λ` with `λ ≠ 0`, and no large-window iterated limit. At a
   cancelling cutoff of an odd-denominator twist (`order_of_limits_cancelling`) the roles are
   reversed: volume first gives `‖χ_glob‖ → ∞` and local `c + (b - a) κ` with `κ ≠ 0`, and no
   large-window iterated limit; sectors first give `χ_glob → c`, local `c`, and large-window limit `c`.

**Scope.** As in T001-57, the rotor correlator decomposition is an input, the susceptibilities are
the connected ones, and the local susceptibility is the `β → ∞` limit of the window integral at
a fixed window. No statement is made about four-dimensional Yang–Mills correlators or their
renormalization.

- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: high` (session effort xhigh;
  the repository effort scale has no xhigh value)
-/

namespace LeanHEP.Topics.StrongCP.LocalGlobalLimits

open Filter Topology Set
open LeanHEP LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.LocalGlobal

/-! ## Large windows after `β → ∞` -/

/-- The `β → ∞` limit `c + (b - a) L` of the window integral over `[a, b] ∋ 0` when
`V(β)/β → L` (T001-57's `localWindow_tendsto_of_scaled`). -/
noncomputable def localLimit (c : ℝ) (L : ℂ) (a b : ℝ) : ℂ := (c : ℂ) + ((b - a : ℝ) : ℂ) * L

theorem tendsto_window_length :
    Tendsto (fun ab : ℝ × ℝ => ab.2 - ab.1) (atBot ×ˢ atTop) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_snd (f := (atBot : Filter ℝ)) (g := atTop))
  filter_upwards [(eventually_le_atBot (0 : ℝ)).prod_inl (atTop : Filter ℝ)] with ab hab
  linarith

theorem eventually_window_contains_zero :
    ∀ᶠ ab : ℝ × ℝ in atBot ×ˢ atTop, ab.1 ≤ 0 ∧ 0 ≤ ab.2 :=
  (eventually_le_atBot 0).prod_mk (eventually_ge_atTop 0)

/-- `‖c + x L‖ ≥ x ‖L‖ - |c|`. -/
theorem norm_add_mul_ge (c : ℝ) (L : ℂ) (x : ℝ) :
    x * ‖L‖ - |c| ≤ ‖(c : ℂ) + (x : ℂ) * L‖ := by
  have h1 : ‖(x : ℂ) * L‖ ≤ ‖(c : ℂ) + (x : ℂ) * L‖ + ‖(c : ℂ)‖ := by
    simpa using norm_sub_le ((c : ℂ) + (x : ℂ) * L) (c : ℂ)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  nlinarith [le_abs_self x, norm_nonneg L]

/-- For `L ≠ 0` the large-window limit diverges in norm. -/
theorem largeWindow_norm_tendsto_atTop (c : ℝ) {L : ℂ} (hL : L ≠ 0) :
    Tendsto (fun ab : ℝ × ℝ => ‖localLimit c L ab.1 ab.2‖) (atBot ×ˢ atTop) atTop := by
  have hpos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have h := tendsto_atTop_add_const_right _ (-|c|) (tendsto_window_length.atTop_mul_const hpos)
  refine tendsto_atTop_mono (fun ab => ?_) h
  rw [← sub_eq_add_neg]
  exact norm_add_mul_ge c L (ab.2 - ab.1)

/-- The large-window limit is the contact coefficient iff `L = 0`. -/
theorem largeWindow_tendsto_iff (c : ℝ) (L : ℂ) :
    Tendsto (fun ab : ℝ × ℝ => localLimit c L ab.1 ab.2) (atBot ×ˢ atTop) (𝓝 (c : ℂ)) ↔
      L = 0 := by
  constructor
  · intro h
    by_contra hL
    exact not_tendsto_nhds_of_tendsto_atTop (largeWindow_norm_tendsto_atTop c hL) _ h.norm
  · rintro rfl
    simp [localLimit]

/-- **Large-window iterated limit.** If `V(β)/β → L`, the iterated limit (inner `β → ∞`, outer
`a → -∞`, `b → +∞`) of the window integral exists, with value `A`, iff `L = 0` and `A = c`. -/
theorem largeWindow_iteratedLimit_iff (c : ℝ) {V : ℝ → ℂ} {L : ℂ}
    (hV : Tendsto (fun β => V β / β) atTop (𝓝 L)) (A : ℂ) :
    IteratedLimit (fun (ab : ℝ × ℝ) (β : ℝ) => localWindow c (V β) β ab.1 ab.2)
      (atBot ×ˢ atTop) atTop A ↔ L = 0 ∧ A = c := by
  have hinner : ∀ᶠ ab : ℝ × ℝ in atBot ×ˢ atTop,
      Tendsto (fun β => localWindow c (V β) β ab.1 ab.2) atTop
        (𝓝 (localLimit c L ab.1 ab.2)) :=
    eventually_window_contains_zero.mono fun ab h => localWindow_tendsto_of_scaled c hV h.1 h.2
  constructor
  · rintro ⟨g, hg, hlim⟩
    have hgeq : ∀ᶠ ab : ℝ × ℝ in atBot ×ˢ atTop, g ab = localLimit c L ab.1 ab.2 :=
      (hinner.and hg).mono fun ab h => tendsto_nhds_unique h.2 h.1
    have hA : Tendsto (fun ab : ℝ × ℝ => localLimit c L ab.1 ab.2) (atBot ×ˢ atTop) (𝓝 A) :=
      hlim.congr' hgeq
    by_cases hL : L = 0
    · exact ⟨hL, tendsto_nhds_unique hA ((largeWindow_tendsto_iff c L).mpr hL)⟩
    · exact absurd hA.norm
        (not_tendsto_nhds_of_tendsto_atTop (largeWindow_norm_tendsto_atTop c hL) _)
  · rintro ⟨hL, rfl⟩
    exact ⟨fun ab => localLimit c L ab.1 ab.2, hinner, (largeWindow_tendsto_iff c L).mpr hL⟩

/-! ## Windows growing with `β` -/

theorem localWindow_sym (c : ℝ) (V : ℂ) (β : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    localWindow c V β (-ℓ / 2) (ℓ / 2) = c + (ℓ : ℂ) * ((V - c) / β) := by
  rw [localWindow_eq c V β (by linarith) (by linarith)]
  congr 2
  push_cast
  ring

/-- The window integral over the full period `[-β/2, β/2]` is the global susceptibility. -/
theorem localWindow_full_eq_globalSusc (c : ℝ) (V : ℂ) {β : ℝ} (hβ : 0 < β) :
    localWindow c V β (-β / 2) (β / 2) = globalSusc c V β := by
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [globalSusc_eq _ _ hβ, localWindow_sym c V β hβ.le]
  field_simp
  ring

/-- **Windows growing with `β`.** If `V → L'` and the window length `ℓ(β) ≥ 0` satisfies
`ℓ(β)/β → λ`, the window integral tends to `c + λ (L' - c)`. -/
theorem growingWindow_tendsto (c : ℝ) {V : ℝ → ℂ} {L' : ℂ} (hV : Tendsto V atTop (𝓝 L'))
    {ℓ : ℝ → ℝ} {lam : ℝ} (hℓ0 : ∀ᶠ β in atTop, 0 ≤ ℓ β)
    (hℓ : Tendsto (fun β => ℓ β / β) atTop (𝓝 lam)) :
    Tendsto (fun β => localWindow c (V β) β (-ℓ β / 2) (ℓ β / 2)) atTop
      (𝓝 ((c : ℂ) + (lam : ℂ) * (L' - c))) := by
  have hlamC : Tendsto (fun β => ((ℓ β / β : ℝ) : ℂ)) atTop (𝓝 (lam : ℂ)) :=
    (Complex.continuous_ofReal.tendsto lam).comp hℓ
  have h := tendsto_const_nhds (x := (c : ℂ)) |>.add
    (hlamC.mul (hV.sub (tendsto_const_nhds (x := (c : ℂ)))))
  refine h.congr' ?_
  filter_upwards [hℓ0] with β hβ
  rw [localWindow_sym c (V β) β hβ]
  push_cast
  ring

/-- If `V(β)/β → L ≠ 0` and the window length `ℓ(β) ≥ 0` tends to `∞`, the window integral
diverges in norm. -/
theorem growingWindow_norm_tendsto_atTop (c : ℝ) {V : ℝ → ℂ} {L : ℂ}
    (hV : Tendsto (fun β => V β / β) atTop (𝓝 L)) (hL : L ≠ 0) {ℓ : ℝ → ℝ}
    (hℓ0 : ∀ᶠ β in atTop, 0 ≤ ℓ β) (hℓ : Tendsto ℓ atTop atTop) :
    Tendsto (fun β => ‖localWindow c (V β) β (-ℓ β / 2) (ℓ β / 2)‖) atTop atTop := by
  have hc : Tendsto (fun β : ℝ => (c : ℂ) / β) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_ofReal.const_mul (c : ℂ)
  have hX : Tendsto (fun β => (V β - c) / β) atTop (𝓝 L) := by
    simpa [sub_div] using hV.sub hc
  have hpos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have h := tendsto_atTop_add_const_right _ (-|c|) (hℓ.atTop_mul_pos hpos hX.norm)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [hℓ0] with β hβ
  rw [localWindow_sym c (V β) β hβ, ← sub_eq_add_neg]
  exact norm_add_mul_ge c ((V β - c) / β) (ℓ β)

/-! ## The coefficient on the exceptional locus -/

/-- `tan²(πt) / (4π⁴m²(1 - 2is tan(πt))²)`: T001-24's coefficient at a zero of the phase sum. -/
noncomputable def zeroCoefficient (m s t : ℝ) : ℂ :=
  (Real.tan (Real.pi * t) : ℂ) ^ 2 /
    (4 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 2 *
      (1 - 2 * Complex.I * (s : ℂ) * (Real.tan (Real.pi * t) : ℂ)) ^ 2)

theorem one_sub_two_I_mul_ne_zero (s u : ℝ) :
    (1 : ℂ) - 2 * Complex.I * (s : ℂ) * (u : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- **`N`-independence.** For `m ≠ 0`, at a zero of `∑_{|k| ≤ N} e^{2πitk}`, T001-24's coefficient
equals `zeroCoefficient m s t`, which does not depend on `N`. -/
theorem coefficient_eq_zeroCoefficient {N : ℕ} {m : ℝ} (s t : ℝ) (hm : m ≠ 0)
    (h : phaseWindowSum (2 * Real.pi * t) N = 0) :
    FixedCutoff.coefficient N m s (2 * Real.pi * t) = zeroCoefficient m s t := by
  have hS2 := moment2_ne_zero_of_phaseWindowSum_eq_zero h
  have h1 := (div_eq_iff hS2).mp (moment1_div_moment2_eq_neg_I_tan h)
  rw [show 2 * Real.pi * t / 2 = Real.pi * t by ring] at h1
  have hd := one_sub_two_I_mul_ne_zero s (Real.tan (Real.pi * t))
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  set u : ℂ := (Real.tan (Real.pi * t) : ℂ)
  set S2 := moment2 (2 * Real.pi * t) N
  unfold FixedCutoff.coefficient FixedCutoff.shifted zeroCoefficient
  rw [h1, show S2 + 2 * (s : ℂ) * (-Complex.I * u * S2) =
    S2 * (1 - 2 * Complex.I * (s : ℂ) * u) by ring]
  rw [div_eq_div_iff (by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
        (pow_ne_zero _ hmC)) (pow_ne_zero _ (mul_ne_zero hS2 hd)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
        (pow_ne_zero _ hmC)) (pow_ne_zero _ hd))]
  linear_combination (-(u ^ 2 * S2 ^ 2 * (4 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 2 *
    (1 - 2 * Complex.I * (s : ℂ) * u) ^ 2))) * Complex.I_sq

theorem zeroCoefficient_ne_zero {N : ℕ} {m : ℝ} (s t : ℝ) (hm : m ≠ 0)
    (h : phaseWindowSum (2 * Real.pi * t) N = 0) : zeroCoefficient m s t ≠ 0 := by
  rw [← coefficient_eq_zeroCoefficient s t hm h]
  exact FixedCutoff.coefficient_ne_zero s hm h

/-- The phase sum never vanishes at two consecutive cutoffs. -/
theorem phaseWindowSum_succ_ne_zero (θ : ℝ) {N : ℕ} (h0 : phaseWindowSum θ N = 0) :
    phaseWindowSum θ (N + 1) ≠ 0 := by
  intro h1
  rw [OddRootOfUnityClassification.phaseWindowSum_eq_zero_iff] at h0 h1
  obtain ⟨hne, hN⟩ := h0
  obtain ⟨_, hN1⟩ := h1
  set w := phaseExp θ
  have h2 : w ^ 2 = 1 := by
    have : w ^ (2 * (N + 1) + 1) = w ^ (2 * N + 1) * w ^ 2 := by
      rw [← pow_add]
      ring_nf
    rw [hN1, hN, one_mul] at this
    exact this.symm
  apply hne
  calc w = (w ^ 2) ^ N * w := by rw [h2, one_pow, one_mul]
    _ = w ^ (2 * N + 1) := by rw [← pow_mul, pow_succ]
    _ = 1 := hN

/-- The phase sum is not eventually zero along `N → ∞`. -/
theorem not_eventually_zero (θ : ℝ) : ¬ ∀ᶠ N : ℕ in atTop, phaseWindowSum θ N = 0 := by
  intro h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h
  exact phaseWindowSum_succ_ne_zero θ (hN₀ N₀ le_rfl) (hN₀ (N₀ + 1) (Nat.le_succ N₀))

/-! ## Volume first at a symmetric cutoff -/

open Classical in
/-- `β → ∞` limit of the window integral at symmetric cutoff `N`:
`c + (b - a) · [S_N = 0] · zeroCoefficient m s t`. -/
noncomputable def volLocalLimit (N : ℕ) (m s t a b : ℝ) : ℂ :=
  (rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) *
    (if phaseWindowSum (2 * Real.pi * t) N = 0 then zeroCoefficient m s t else 0)

/-- **Volume first, local, at every cutoff.** For `m ≠ 0` and `a ≤ 0 ≤ b`, the window integral at
the symmetric cutoff `N` tends to `volLocalLimit N m s t a b`. -/
theorem volumeFirst_local_limit (N : ℕ) {m : ℝ} (s t : ℝ) (hm : m ≠ 0) {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) :
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s t β) β a b) atTop (𝓝 (volLocalLimit N m s t a b)) := by
  by_cases h : phaseWindowSum (2 * Real.pi * t) N = 0
  · have hl := (volumeFirst_exceptional_local N m s t hm h ha hb).2
    rw [coefficient_eq_zeroCoefficient s t hm h] at hl
    simpa only [volLocalLimit, h, ↓reduceIte] using hl
  · have hK : cutoffMoment (sectorWindow N) 0 0 s t ≠ 0 := by
      rw [FixedCutoff.denominator_zero_damping]; exact h
    simpa only [volLocalLimit, h, ↓reduceIte, mul_zero, add_zero] using
      volumeFirst_local (sectorWindow N) m s t hK ha hb

/-- **Volume first, global, at a cutoff.** For `m ≠ 0`, `χ_glob` at the symmetric cutoff `N`
converges iff the phase sum is nonzero. -/
theorem volumeFirst_global_exists_iff (N : ℕ) {m : ℝ} (s t : ℝ) (hm : m ≠ 0) :
    (∃ L : ℂ, Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s t β) β) atTop (𝓝 L)) ↔
      phaseWindowSum (2 * Real.pi * t) N ≠ 0 := by
  constructor
  · rintro ⟨L, hL⟩ h
    exact not_tendsto_nhds_of_tendsto_atTop (volumeFirst_exceptional_global N m s t hm h) _
      hL.norm
  · intro h
    have hK : cutoffMoment (sectorWindow N) 0 0 s t ≠ 0 := by
      rw [FixedCutoff.denominator_zero_damping]; exact h
    exact ⟨0, volumeFirst_global (sectorWindow N) m s t hK⟩

/-! ## Outer cutoff `N → ∞` after `β → ∞` -/

/-- **Outer cutoff, global.** For `m ≠ 0`, the iterated limit (inner `β → ∞`, outer `N → ∞`) of
`χ_glob` at symmetric cutoffs exists, with value `A`, iff the phase sum is eventually nonzero
and `A = 0`. -/
theorem volumeFirst_outer_global_iff {m : ℝ} (s t : ℝ) (hm : m ≠ 0) (A : ℂ) :
    IteratedLimit (fun (N : ℕ) (β : ℝ) => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s t β) β) atTop atTop A ↔
      (∀ᶠ N : ℕ in atTop, phaseWindowSum (2 * Real.pi * t) N ≠ 0) ∧ A = 0 := by
  constructor
  · rintro ⟨g, hg, hlim⟩
    have hne : ∀ᶠ N : ℕ in atTop, phaseWindowSum (2 * Real.pi * t) N ≠ 0 :=
      hg.mono fun N hN => (volumeFirst_global_exists_iff N s t hm).mp ⟨g N, hN⟩
    have hg0 : ∀ᶠ N : ℕ in atTop, g N = 0 := (hg.and hne).mono fun N h => by
      have hK : cutoffMoment (sectorWindow N) 0 0 s t ≠ 0 := by
        rw [FixedCutoff.denominator_zero_damping]; exact h.2
      exact tendsto_nhds_unique h.1 (volumeFirst_global (sectorWindow N) m s t hK)
    exact ⟨hne, tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hg0.mono fun N h => h.symm))⟩
  · rintro ⟨hne, rfl⟩
    refine ⟨fun _ => 0, hne.mono fun N h => ?_, tendsto_const_nhds⟩
    have hK : cutoffMoment (sectorWindow N) 0 0 s t ≠ 0 := by
      rw [FixedCutoff.denominator_zero_damping]; exact h
    exact volumeFirst_global (sectorWindow N) m s t hK

/-- **Outer cutoff, local.** For `m ≠ 0` and a window `a ≤ 0 ≤ b` with `a ≠ b`, the iterated limit
(inner `β → ∞`, outer `N → ∞`) of the window integral at symmetric cutoffs exists, with value
`A`, iff the phase sum is eventually nonzero and `A = c`. -/
theorem volumeFirst_outer_local_iff {m : ℝ} (s t : ℝ) (hm : m ≠ 0) {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) (hab : a ≠ b) (A : ℂ) :
    IteratedLimit (fun (N : ℕ) (β : ℝ) => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s t β) β a b) atTop atTop A ↔
      (∀ᶠ N : ℕ in atTop, phaseWindowSum (2 * Real.pi * t) N ≠ 0) ∧
        A = rotorContactSusceptibility m := by
  set c : ℂ := (rotorContactSusceptibility m : ℂ)
  have hlimit := fun N => volumeFirst_local_limit N s t hm ha hb
  constructor
  · rintro ⟨g, hg, hlim⟩
    have hgeq : ∀ᶠ N : ℕ in atTop, g N = volLocalLimit N m s t a b :=
      hg.mono fun N hN => tendsto_nhds_unique hN (hlimit N)
    have hA : Tendsto (fun N => volLocalLimit N m s t a b) atTop (𝓝 A) := hlim.congr' hgeq
    -- Along the (always infinite) set of non-cancelling cutoffs, the limit is `c`.
    have hfreq : ∃ᶠ N : ℕ in atTop, phaseWindowSum (2 * Real.pi * t) N ≠ 0 :=
      Filter.not_eventually.mp (not_eventually_zero _)
    have hAc : A = c := tendsto_nhds_unique_of_frequently_eq hA tendsto_const_nhds
      (hfreq.mono fun N h => by simp only [volLocalLimit, h, ↓reduceIte, mul_zero, add_zero, c])
    refine ⟨?_, hAc⟩
    by_contra hnot
    have hzero : ∃ᶠ N : ℕ in atTop, phaseWindowSum (2 * Real.pi * t) N = 0 := by
      simpa using Filter.not_eventually.mp hnot
    -- Along the cancelling cutoffs, the limit is `c + (b - a) κ` with `κ ≠ 0`.
    obtain ⟨N₀, hN₀⟩ := hzero.exists
    have hval : A = c + ((b - a : ℝ) : ℂ) * zeroCoefficient m s t :=
      tendsto_nhds_unique_of_frequently_eq hA tendsto_const_nhds
        (hzero.mono fun N h => by simp only [volLocalLimit, h, ↓reduceIte, c])
    have hκ := zeroCoefficient_ne_zero s t hm hN₀
    have hba : ((b - a : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, sub_ne_zero]; exact hab.symm
    exact mul_ne_zero hba hκ (by linear_combination hval.symm.trans hAc)
  · rintro ⟨hne, rfl⟩
    refine ⟨fun N => volLocalLimit N m s t a b, Eventually.of_forall hlimit, ?_⟩
    refine tendsto_const_nhds.congr' (hne.mono fun N h => ?_)
    simp only [volLocalLimit, h, ↓reduceIte, mul_zero, add_zero, c]

/-- For irrational `t` the phase sum never vanishes. -/
theorem phaseWindowSum_ne_zero_of_irrational_twist {t : ℝ} (ht : Irrational t) (N : ℕ) :
    phaseWindowSum (2 * Real.pi * t) N ≠ 0 := by
  refine phaseWindowSum_ne_zero_of_irrational _ (fun p q hq h => ?_) N
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have htq : t = ((p / q : ℚ) : ℝ) := by
    push_cast
    rw [mul_div_assoc] at h
    exact mul_left_cancel₀ hπ h
  exact ht ⟨_, htq.symm⟩

/-- **Irrational twists.** For `m ≠ 0`, irrational `t` and `a ≤ 0 ≤ b`, both outer-cutoff iterated
limits exist: `χ_glob` gives `0` and the window integral gives `c`. -/
theorem volumeFirst_outer_irrational {m : ℝ} (s : ℝ) {t : ℝ} (hm : m ≠ 0) (ht : Irrational t)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    IteratedLimit (fun (N : ℕ) (β : ℝ) => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s t β) β) atTop atTop 0 ∧
    IteratedLimit (fun (N : ℕ) (β : ℝ) => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s t β) β a b) atTop atTop
      (rotorContactSusceptibility m) := by
  have hne : ∀ᶠ N : ℕ in atTop, phaseWindowSum (2 * Real.pi * t) N ≠ 0 :=
    Eventually.of_forall (phaseWindowSum_ne_zero_of_irrational_twist ht)
  refine ⟨(volumeFirst_outer_global_iff s t hm 0).mpr ⟨hne, rfl⟩, ?_⟩
  refine ⟨fun N => volLocalLimit N m s t a b,
    Eventually.of_forall fun N => volumeFirst_local_limit N s t hm ha hb, ?_⟩
  refine tendsto_const_nhds.congr' (hne.mono fun N h => ?_)
  simp only [volLocalLimit, h, ↓reduceIte, mul_zero, add_zero]

/-- For `t = p/q` in lowest terms with `q` odd and `q ≥ 3`, the cancelling cutoffs
`N = qk + (q-1)/2` recur infinitely often. -/
theorem frequently_zero_odd_denom (p : ℤ) {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q)
    (hcop : Int.gcd p q = 1) :
    ∃ᶠ N : ℕ in atTop, phaseWindowSum (2 * Real.pi * ((p : ℝ) / q)) N = 0 := by
  rw [frequently_atTop]
  intro N₀
  refine ⟨q * N₀ + (q - 1) / 2, ?_, ?_⟩
  · have : N₀ ≤ q * N₀ := Nat.le_mul_of_pos_left N₀ (by omega)
    omega
  · rw [← mul_div_assoc]
    exact (phaseWindowSum_odd_rat_eq_zero_iff p hodd hq hcop _).mpr ⟨N₀, rfl⟩

/-- For `t = p/q` in lowest terms (`q > 0`), the phase sum is eventually nonzero in `N` iff
`q = 1` or `q` is even. -/
theorem eventually_ne_zero_rat_iff (p : ℤ) {q : ℕ} (hq : 0 < q) (hcop : Int.gcd p q = 1) :
    (∀ᶠ N : ℕ in atTop, phaseWindowSum (2 * Real.pi * ((p : ℝ) / q)) N ≠ 0) ↔
      q = 1 ∨ Even q := by
  constructor
  · intro h
    by_contra hq'
    rw [not_or] at hq'
    have hodd : Odd q := Nat.not_even_iff_odd.mp hq'.2
    have hq3 : 3 ≤ q := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    exact (frequently_zero_odd_denom p hodd hq3 hcop).and_eventually h |>.exists.elim
      fun N hN => hN.2 hN.1
  · rintro (rfl | heven)
    · refine Eventually.of_forall fun N => ?_
      rw [← mul_div_assoc, ne_eq, phaseWindowSum_rat_eq_zero_iff p hq hcop N]
      omega
    · refine Eventually.of_forall fun N => ?_
      rw [← mul_div_assoc]
      exact phaseWindowSum_ne_zero_of_even_denom p hq hcop heven N

/-- **Rational twists, global.** For `m ≠ 0` and `t = p/q` in lowest terms (`q > 0`), the
outer-cutoff iterated limit of `χ_glob` exists iff `q = 1` or `q` is even. -/
theorem volumeFirst_outer_rat_global_iff {m : ℝ} (s : ℝ) (hm : m ≠ 0) (p : ℤ) {q : ℕ}
    (hq : 0 < q) (hcop : Int.gcd p q = 1) :
    (∃ A : ℂ, IteratedLimit (fun (N : ℕ) (β : ℝ) => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s ((p : ℝ) / q) β) β) atTop atTop A) ↔
      q = 1 ∨ Even q := by
  rw [← eventually_ne_zero_rat_iff p hq hcop]
  constructor
  · rintro ⟨A, hA⟩
    exact ((volumeFirst_outer_global_iff s _ hm A).mp hA).1
  · intro h
    exact ⟨0, (volumeFirst_outer_global_iff s _ hm 0).mpr ⟨h, rfl⟩⟩

/-- **Rational twists, local.** For `m ≠ 0`, `a ≤ 0 ≤ b` with `a ≠ b` and `t = p/q` in lowest
terms (`q > 0`), the outer-cutoff iterated limit of the window integral exists iff `q = 1` or `q`
is even. -/
theorem volumeFirst_outer_rat_local_iff {m : ℝ} (s : ℝ) (hm : m ≠ 0) {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) (hab : a ≠ b) (p : ℤ) {q : ℕ} (hq : 0 < q) (hcop : Int.gcd p q = 1) :
    (∃ A : ℂ, IteratedLimit (fun (N : ℕ) (β : ℝ) => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s ((p : ℝ) / q) β) β a b) atTop atTop A) ↔
      q = 1 ∨ Even q := by
  rw [← eventually_ne_zero_rat_iff p hq hcop]
  constructor
  · rintro ⟨A, hA⟩
    exact ((volumeFirst_outer_local_iff s _ hm ha hb hab A).mp hA).1
  · intro h
    exact ⟨_, (volumeFirst_outer_local_iff s _ hm ha hb hab _).mpr ⟨h, rfl⟩⟩

/-! ## Sectors first -/

open Classical in
/-- `β → ∞` limit of the window integral with all sectors summed first:
`c + (b - a) · [t ∈ ℤ + 1/2] · halfCoefficient m s`. -/
noncomputable def sumLocalLimit (m s t a b : ℝ) : ℂ :=
  (rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) *
    (if ∃ r : ℤ, t = (r : ℝ) + 1 / 2 then halfCoefficient m s else 0)

/-- **Sectors first, local, at every twist.** For `m > 0`, `1 + e^{2πis} ≠ 0` and `a ≤ 0 ≤ b`, the
window integral of `connected` tends to `sumLocalLimit m s t a b`. -/
theorem sumFirst_local_limit {m : ℝ} (s t : ℝ) (hm : 0 < m)
    (hs : 1 + Complex.exp (2 * ↑Real.pi * Complex.I * ↑s) ≠ 0) {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) :
    Tendsto (fun β => localWindow (rotorContactSusceptibility m) (connected m β s t) β a b)
      atTop (𝓝 (sumLocalLimit m s t a b)) := by
  by_cases ht : ∃ r : ℤ, t = (r : ℝ) + 1 / 2
  · obtain ⟨r, rfl⟩ := ht
    have hex : ∃ r' : ℤ, (r : ℝ) + 1 / 2 = (r' : ℝ) + 1 / 2 := ⟨r, rfl⟩
    simpa only [sumLocalLimit, hex, ↓reduceIte] using sumFirst_half_local m s r hm hs ha hb
  · have ht' : ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2 := fun r h => ht ⟨r, h⟩
    simpa only [sumLocalLimit, ht, ↓reduceIte, mul_zero, add_zero] using
      (sumFirst_agree m s t hm ht' ha hb).2

/-- **Sectors first, global.** For `m > 0` and `1 + e^{2πis} ≠ 0`, `χ_glob` converges iff
`t ∉ ℤ + 1/2`. -/
theorem sumFirst_global_exists_iff {m : ℝ} (s t : ℝ) (hm : 0 < m)
    (hs : 1 + Complex.exp (2 * ↑Real.pi * Complex.I * ↑s) ≠ 0) :
    (∃ L : ℂ, Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (connected m β s t) β) atTop (𝓝 L)) ↔ ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2 := by
  constructor
  · rintro ⟨L, hL⟩ r rfl
    exact not_tendsto_nhds_of_tendsto_atBot (sumFirst_half_global m s r hm hs) _
      ((Complex.continuous_re.tendsto L).comp hL)
  · intro ht
    exact ⟨_, (sumFirst_agree m s t hm ht (le_refl 0) (le_refl 0)).1⟩

/-! ## Order of limits -/

/-- At a half-integer twist the phase sum never vanishes. -/
theorem phaseWindowSum_half_ne_zero (r : ℤ) (N : ℕ) :
    phaseWindowSum (2 * Real.pi * ((r : ℝ) + 1 / 2)) N ≠ 0 := by
  rw [ne_eq, OddRootOfUnityClassification.phaseWindowSum_eq_zero_iff_real]
  rintro ⟨_, ⟨k, hk⟩⟩
  have h2 : ((2 * (N : ℝ) + 1) * (2 * r + 1) - 2 * k) * Real.pi = 0 := by
    push_cast at hk
    linear_combination hk
  have h3 : (2 * (N : ℝ) + 1) * (2 * r + 1) = 2 * k := by
    have := (mul_eq_zero.mp h2).resolve_right Real.pi_ne_zero
    linarith
  have h4 : ((2 * (N : ℤ) + 1) * (2 * r + 1) : ℤ) = 2 * k := by exact_mod_cast h3
  have hodd : Odd ((2 * (N : ℤ) + 1) * (2 * r + 1)) :=
    (odd_two_mul_add_one _).mul (odd_two_mul_add_one _)
  rw [h4] at hodd
  exact (Int.not_even_iff_odd.mpr hodd) (even_two_mul k)

/-- A rational with odd denominator is not a half-integer. -/
theorem odd_denom_ne_half (p : ℤ) {q : ℕ} (hodd : Odd q) (r : ℤ) :
    (p : ℝ) / q ≠ (r : ℝ) + 1 / 2 := by
  intro h
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hodd.pos.ne'
  rw [div_eq_iff hq] at h
  have h2 : (2 * p : ℝ) = q * (2 * r + 1) := by linear_combination 2 * h
  have h3 : (2 * p : ℤ) = q * (2 * r + 1) := by exact_mod_cast h2
  have hodd' : Odd ((q : ℤ) * (2 * r + 1)) :=
    ((Int.odd_natCast q).mpr hodd).mul (odd_two_mul_add_one r)
  rw [← h3] at hodd'
  exact (Int.not_even_iff_odd.mpr hodd') (even_two_mul p)

/-- **Local order independence, classified.** For `m > 0`, `1 + e^{2πis} ≠ 0`, a window
`a ≤ 0 ≤ b` with `a ≠ b` and a symmetric cutoff `N`, the volume-first and sectors-first local
limits agree iff the phase sum at `N` is nonzero and `t ∉ ℤ + 1/2`. -/
theorem local_order_independent_iff {m : ℝ} (s t : ℝ) (hm : 0 < m)
    (hs : 1 + Complex.exp (2 * ↑Real.pi * Complex.I * ↑s) ≠ 0) {a b : ℝ} (hab : a ≠ b)
    (N : ℕ) :
    volLocalLimit N m s t a b = sumLocalLimit m s t a b ↔
      phaseWindowSum (2 * Real.pi * t) N ≠ 0 ∧ ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2 := by
  have hba : ((b - a : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, sub_ne_zero]; exact hab.symm
  by_cases hz : phaseWindowSum (2 * Real.pi * t) N = 0
  · have hnh : ¬ ∃ r : ℤ, t = (r : ℝ) + 1 / 2 := by
      rintro ⟨r, rfl⟩
      exact phaseWindowSum_half_ne_zero r N hz
    simp only [volLocalLimit, sumLocalLimit, hz, hnh, ↓reduceIte, mul_zero, add_zero,
      ne_eq, not_true_eq_false, false_and, iff_false, add_eq_left]
    exact mul_ne_zero hba (zeroCoefficient_ne_zero s t hm.ne' hz)
  · by_cases hh : ∃ r : ℤ, t = (r : ℝ) + 1 / 2
    · obtain ⟨r, hr⟩ := hh
      have hh' : ∃ r : ℤ, t = (r : ℝ) + 1 / 2 := ⟨r, hr⟩
      simp only [volLocalLimit, sumLocalLimit, hz, hh', ↓reduceIte, mul_zero, add_zero]
      constructor
      · intro h
        exact absurd h.symm (by
          rw [add_eq_left]
          exact mul_ne_zero hba (sumFirst_half_coefficient_ne_zero m s hm hs))
      · rintro ⟨_, hr'⟩
        exact absurd hr (hr' r)
    · have hh' : ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2 := fun r h => hh ⟨r, h⟩
      refine ⟨fun _ => ⟨hz, hh'⟩, fun _ => ?_⟩
      simp only [volLocalLimit, sumLocalLimit, hz, hh, ↓reduceIte, mul_zero, add_zero]

/-- **Global order dependence.** For `m > 0`, `1 + e^{2πis} ≠ 0` and any symmetric cutoff `N`:
whenever both the volume-first and the sectors-first `χ_glob` converge, their limits are `0` and
`c`, which differ. -/
theorem global_order_dependent {m : ℝ} (s t : ℝ) (hm : 0 < m)
    (hs : 1 + Complex.exp (2 * ↑Real.pi * Complex.I * ↑s) ≠ 0) (N : ℕ) {L₁ L₂ : ℂ}
    (h₁ : Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s t β) β) atTop (𝓝 L₁))
    (h₂ : Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (connected m β s t) β) atTop (𝓝 L₂)) :
    L₁ = 0 ∧ L₂ = rotorContactSusceptibility m ∧ L₁ ≠ L₂ := by
  have hne := (volumeFirst_global_exists_iff N s t hm.ne').mp ⟨L₁, h₁⟩
  have hK : cutoffMoment (sectorWindow N) 0 0 s t ≠ 0 := by
    rw [FixedCutoff.denominator_zero_damping]; exact hne
  have hL₁ := tendsto_nhds_unique h₁ (volumeFirst_global (sectorWindow N) m s t hK)
  have ht := (sumFirst_global_exists_iff s t hm hs).mp ⟨L₂, h₂⟩
  have hL₂ := tendsto_nhds_unique h₂
    (sumFirst_agree m s t hm ht (le_refl (0 : ℝ)) (le_refl (0 : ℝ))).1
  have hc : (rotorContactSusceptibility m : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    unfold rotorContactSusceptibility
    positivity
  refine ⟨hL₁, hL₂, ?_⟩
  rw [hL₁, hL₂]
  exact hc.symm

/-- **Order of limits at a half-integer twist.** For `m > 0`, `1 + e^{2πis} ≠ 0`, `t = r + 1/2`, a
symmetric cutoff `N` and `a ≤ 0 ≤ b`. Volume first: `χ_glob → 0`, the window integral tends to `c`,
and the large-window iterated limit is `c`. Sectors first: `Re χ_glob → -∞`, the window integral
tends to `c + (b - a) λ` with `λ = halfCoefficient m s ≠ 0`, and no large-window iterated limit
exists. -/
theorem order_of_limits_half_integer {m : ℝ} (s : ℝ) (r : ℤ) (hm : 0 < m)
    (hs : 1 + Complex.exp (2 * ↑Real.pi * Complex.I * ↑s) ≠ 0) (N : ℕ) {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) :
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s ((r : ℝ) + 1 / 2) β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s ((r : ℝ) + 1 / 2) β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) ∧
    IteratedLimit (fun (ab : ℝ × ℝ) (β : ℝ) => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m s ((r : ℝ) + 1 / 2) β) β ab.1 ab.2) (atBot ×ˢ atTop) atTop
      (rotorContactSusceptibility m : ℂ) ∧
    Tendsto (fun β => (globalSusc (rotorContactSusceptibility m)
      (connected m β s ((r : ℝ) + 1 / 2)) β).re) atTop atBot ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (connected m β s ((r : ℝ) + 1 / 2)) β a b) atTop
      (𝓝 ((rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * halfCoefficient m s)) ∧
    halfCoefficient m s ≠ 0 ∧
    ∀ A : ℂ, ¬ IteratedLimit (fun (ab : ℝ × ℝ) (β : ℝ) => localWindow
      (rotorContactSusceptibility m) (connected m β s ((r : ℝ) + 1 / 2)) β ab.1 ab.2)
      (atBot ×ˢ atTop) atTop A := by
  have hK : cutoffMoment (sectorWindow N) 0 0 s ((r : ℝ) + 1 / 2) ≠ 0 := by
    rw [FixedCutoff.denominator_zero_damping]; exact phaseWindowSum_half_ne_zero r N
  have hV := scaled_tendsto_zero (cutoffVar_tendsto_zero (sectorWindow N) m s _ hK)
  have hlam := sumFirst_half_coefficient_ne_zero m s hm hs
  refine ⟨volumeFirst_global _ m s _ hK, volumeFirst_local _ m s _ hK ha hb,
    (largeWindow_iteratedLimit_iff _ hV _).mpr ⟨rfl, rfl⟩, sumFirst_half_global m s r hm hs,
    sumFirst_half_local m s r hm hs ha hb, hlam, fun A hA => ?_⟩
  exact hlam ((largeWindow_iteratedLimit_iff _
    (connected_scaled_tendsto_half_integer m s r hm hs).2 A).mp hA).1

/-- **Order of limits at a cancelling cutoff.** For `m > 0`, `t = p/q` in lowest terms with `q` odd,
`q ≥ 3`, a cancelling cutoff `N = qk + (q-1)/2` and `a ≤ 0 ≤ b`. Volume first: `‖χ_glob‖ → ∞`, the
window integral tends to `c + (b - a) κ` with `κ = zeroCoefficient m s t ≠ 0`, and no large-window
iterated limit exists. Sectors first: `χ_glob → c`, the window integral tends to `c`, and the
large-window iterated limit is `c`. -/
theorem order_of_limits_cancelling {m : ℝ} (s : ℝ) (hm : 0 < m) (p : ℤ) {q : ℕ} (hodd : Odd q)
    (hq : 3 ≤ q) (hcop : Int.gcd p q = 1) (k : ℕ) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Tendsto (fun β => ‖globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (q * k + (q - 1) / 2)) m s ((p : ℝ) / q) β) β‖) atTop atTop ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (q * k + (q - 1) / 2)) m s ((p : ℝ) / q) β) β a b) atTop
      (𝓝 ((rotorContactSusceptibility m : ℂ) +
        ((b - a : ℝ) : ℂ) * zeroCoefficient m s ((p : ℝ) / q))) ∧
    zeroCoefficient m s ((p : ℝ) / q) ≠ 0 ∧
    (∀ A : ℂ, ¬ IteratedLimit (fun (ab : ℝ × ℝ) (β : ℝ) => localWindow
      (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (q * k + (q - 1) / 2)) m s ((p : ℝ) / q) β) β ab.1 ab.2)
      (atBot ×ˢ atTop) atTop A) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (connected m β s ((p : ℝ) / q)) β) atTop (𝓝 (rotorContactSusceptibility m : ℂ)) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (connected m β s ((p : ℝ) / q)) β a b) atTop (𝓝 (rotorContactSusceptibility m : ℂ)) ∧
    IteratedLimit (fun (ab : ℝ × ℝ) (β : ℝ) => localWindow (rotorContactSusceptibility m)
      (connected m β s ((p : ℝ) / q)) β ab.1 ab.2) (atBot ×ˢ atTop) atTop
      (rotorContactSusceptibility m : ℂ) := by
  set N := q * k + (q - 1) / 2
  have hz : phaseWindowSum (2 * Real.pi * ((p : ℝ) / q)) N = 0 := by
    rw [← mul_div_assoc]
    exact (phaseWindowSum_odd_rat_eq_zero_iff p hodd hq hcop N).mpr ⟨k, rfl⟩
  have hκ := zeroCoefficient_ne_zero s _ hm.ne' hz
  have hscaled : Tendsto (fun β => cutoffVar (sectorWindow N) m s ((p : ℝ) / q) β / β) atTop
      (𝓝 (zeroCoefficient m s ((p : ℝ) / q))) := by
    rw [← coefficient_eq_zeroCoefficient s _ hm.ne' hz]
    simp only [cutoffVar_eq_susceptibility]
    exact FixedCutoff.linear_limit N m s _ hm.ne' hz
  have hloc := (volumeFirst_exceptional_local N m s _ hm.ne' hz ha hb).2
  rw [coefficient_eq_zeroCoefficient s _ hm.ne' hz] at hloc
  have ht : ∀ r : ℤ, (p : ℝ) / q ≠ (r : ℝ) + 1 / 2 := odd_denom_ne_half p hodd
  obtain ⟨hg, hl⟩ := sumFirst_agree m s _ hm ht ha hb
  have hV := (connected_tendsto_contact_off_half_integer m s _ hm ht).2
  refine ⟨volumeFirst_exceptional_global N m s _ hm.ne' hz, hloc, hκ, fun A hA => ?_, hg, hl,
    (largeWindow_iteratedLimit_iff _ (scaled_tendsto_zero hV) _).mpr ⟨rfl, rfl⟩⟩
  exact hκ ((largeWindow_iteratedLimit_iff _ hscaled A).mp hA).1

/-! ## Provenance -/

/-- Provenance: outer limits of the rotor local susceptibility (`Ai:2024cnp#CLAIM-03`). -/
def t001_63_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.LocalGlobalLimits.local_order_independent_iff"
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
    reasoningEffort := .high
  }

end LeanHEP.Topics.StrongCP.LocalGlobalLimits
