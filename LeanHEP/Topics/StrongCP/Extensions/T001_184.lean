/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_164
import LeanHEP.Topics.StrongCP.Extensions.T001_165
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Topology.Order.IntermediateValue

/-!
# Conditional Window-Charge Weights Given Interface Holonomy in 2D Compact U(1) Lattice Models

Formalizes all five items of `T001-184` for a general strictly positive, even, `2π`-periodic
continuous plaquette weight `W : PlaquetteWeight` (reusing `T001_164.PlaquetteWeight`,
`wilsonWeight`, `modeCoeff`, `sectorIntegral`, `dirichletKernel`, `dirichletMom1`,
`dirichletMom2`, and `dirichlet_at_root`) on a two-dimensional compact `U(1)` lattice divided into
a window of `M1 ≥ 1` plaquettes and an exterior of `M2 ≥ 1` plaquettes sharing an interface of
fixed holonomy `φ ∈ (-π, π]`. The window charge `k` runs over the coset
`C_φ = {n + φ / (2 π) : n ∈ ℤ}`, and `ρ_{M1}(k)` denotes the constrained window plaquette integral
(`rho W M1 k`, bridged for `M1 = k + 2 ≥ 2` to the `(M1 - 1)`-dimensional constrained integral
`constrainedIntegral W k y` via `rho_eq_constrainedIntegral`, and to `T001_164.sectorIntegral` at
integer arguments for `M1 ≥ 1` via `rho_int_eq_sectorIntegral`).

No claim is made about four-dimensional Yang–Mills or QCD; all results are proved for the
two-dimensional compact `U(1)` lattice model (and, in Section 6, for abstract non-factorized joint
weights `J : ℕ → ℤ → ℤ → ℝ` isolating the role of two-dimensional factorization).

1. **Part (1) — Unrestricted finite-volume integral at angle `g` (Section 2):**
   - Exact factorization for `M2 ≥ 1`: `condWeightUnrestricted W M1 M2 g φ n = extFactor W M2 g φ * ρ_{M1}(k_n) * exp(i g k_n)`
     (`condWeightUnrestricted_eq`), giving `g' = g` whenever `extFactor W M2 g φ ≠ 0` (uniquely
     mod `2π` for real `g'` whenever `M1 ≥ 3` or `M1 = 2, φ ≠ 0`, and undetermined for all `g' : ℂ`
     on the 1-point support `M1 = 1` via `expConditionalForm_nonunique_single_support`).
   - Exact Poisson dual sum for `M2 ≥ 2`: `extFactor W M2 g φ = ∑'_{q : ℤ} (modeCoeff W (q - g/(2π)))^M2 * exp(-i q φ)`
     (`extFactor_eq_dual_tsum`).
   - Exact failure-locus and non-vanishing classification: universal zero `extFactor W M2 π π = 0`
     for EVERY `W` and EVERY `M2 ≥ 2` (`extFactor_pi_pi_eq_zero`), causing exponential-form failure
     for all `M1 ≥ 2, M2 ≥ 2` (`part1_fails_at_pi_pi`), contrasted with `M2 = 1` where
     `extFactor W 1 g φ ≠ 0` on `φ ∈ (-π, π]`, equaling `W.w(φ) * exp(-i g φ/(2π))` for `φ < π`
     and `W.w(π) * exp(i g / 2)` at `φ = π` (`extFactor_one_eq`, `extFactor_one_ne_zero`);
     universal positive real part and non-vanishing at `g = 0` for all `M2 ≥ 1, φ ∈ (-π, π]`
     (`extFactor_zero_angle_pos`) and even `M2 ≥ 2` at `φ = 0` (`extFactor_even_zero_pos`); and a
     non-unimodal antiferromagnetic Wilson zero at `β = -15, M2 = 2, g = π` for some `φ_* ∈ (0, π)`
     (`antiferro_wilson_extFactor_zero_away_from_pi`).

2. **Part (2) — Fixed total charge `Q ∈ ℤ` as `M2 → ∞` (Section 3):**
   - Master quantitative `O(M₂⁻¹)` Local Central Limit Theorem (`scaledRho_first_order_bound`) and
     uniform global bound (`scaledRho_uniform_bound`, for `M ≥ 2`) for ANY `PlaquetteWeight W`
     (proved via `AddCircle` Parseval + Tonelli `L²` integrability and Fourier inversion, without
     any `C¹` assumption on `W`).
   - Pointwise convergence `normCondFixedQ W M1 M2 g φ Q n → p0Cond W M1 φ n` (independent of `g, Q`,
     with effective angle `g' = 0` independent of `g, Q, φ, W`, and strictly positive denominator
     `windowNormZero W M1 φ > 0`, `part2_normCondFixedQ_tendsto`,
     `part2_limit_hasRealExpConditionalForm_zero`), plus the exact `O(M₂⁻¹)` finite-volume
     correction (`part2_leading_correction`).

3. **Part (3) — Cut or regulated total-charge sums with `M2 → ∞` first (Section 4):**
   - **Non-vanishing leading sum (3a):** for any nonnegative summable regulator `r` (no higher
     moments needed) with `S₀ = regMom r g 0 ≠ 0`, `normCondReg → p0Cond` (`g' = 0`,
     `part3a_normCondReg_tendsto`).
   - **Vanishing leading sum (3b):** for nonnegative summable `r` with summable `r(Q) * Q^4`,
     `S₀ = 0`, and `S₂ - 2 S₁ ⟨k⟩₀ ≠ 0`, `normCondReg → p_0(n) (S₂ - 2 S₁ k_n) / (S₂ - 2 S₁ ⟨k⟩₀)`
     (`part3b_normCondReg_tendsto`). Even vanishing order (`S₀ = S₁ = 0, S₂ ≠ 0`, witnessed by
     `binomialReg` at `g = π`) still recovers `g' = 0` (`part3b_even_order_recovers_zero_angle`,
     `part3b_binomialReg_at_pi`).
   - **Sharp symmetric cutoff `r_N` at Dirichlet roots `g_p = 2π p / (2N + 1)` (`1 ≤ N, 1 ≤ p ≤ 2N`):**
     denominator `1 + 2 i tan(g_p/2) ⟨k⟩₀` never vanishes (`re = 1`), and limit is
     `p_0(n) (1 + 2 i tan(g_p/2) k_n) / (1 + 2 i tan(g_p/2) ⟨k⟩₀)` (`part3_sharpReg_at_root`).
     Exponential-form classification across all `|S_{M1}(φ)| ≥ 2` cases
     (`part3_sharpReg_at_root_exp_classification`; full complex exclusion for `|S_{M1}(φ)| ≥ 3`
     and real-angle classification for `|S_{M1}(φ)| = 2`): for `|S_{M1}(φ)| ≥ 3` (`M1 ≥ 4` any `φ`,
     or `M1 = 3, φ < π`), NO `g' ∈ ℂ` fits (`not_expConditionalForm_of_affine_three_support`);
     exceptionally at `M1 ∈ {2, 3}, φ = π`, real `g' = g_p` fits; at `M1 = 2, φ ∈ (-π, π) \ {0}`,
     no real `g'` fits.
   - **Order-of-limits contrast & vanishing leading denominator witnesses:** taking `N → ∞` first
     at fixed `M1, M2 ≥ 1` eventually stabilizes identically to Part (1)
     (`part3_sharpReg_N_first_stabilizes`), whereas taking `M2 → ∞` first at `g = 2π/3` oscillates
     in `N` for some support point `n : ℤ` whenever `M1 ≥ 3` or `(M1 = 2 ∧ φ ≠ 0)`
     (`part3_sharpReg_outer_oscillates_two_pi_div_three`). Exact `0/0` breakdown (both numerator
     and denominator of `normCondReg` vanish identically for all `M2 ≥ 2`, giving Lean totalized
     `0 / 0 = 0`) is witnessed at `g = π, M1 = 1, φ = π` by `asymTwoPointReg`
     (`part3b_asymTwoPointReg_exact_zero`), and `O(1/M₂)` denominator vanishing
     (`scaledNum → c ≠ 0`, `scaledDen → 0`) with unbounded norm blowup whenever the denominator is
     nonzero (`den = 0 ∨ B ≤ ‖normCondReg‖`) by `degenerateEvenReg` at `g = 5π/6, φ = 0, M1 ≥ 3`
     (`part3b_vanishing_leading_denom_blowup`).

4. **Part (4) — Comparison with source subvolume phases before and after exterior removal (Section 5):**
   - Incorporating intrinsic subvolume/exterior phases `exp(i β_W k)` and `exp(i β_E (Q - k))`
     (including the source determinant phase `β = α + N_f π` from `Ai:2024cnp#EQ-12, #EQ-13` and
     `Ai:2020ptm#EQ-14, #EQ-15`) reduces algebraically (for `M2 ≥ 1` in
     `condWeightUnrestrictedPhased_eq`) to effective angle `g + β_E` times local factor
     `exp(i (β_W - β_E) k)` (`exp_mul_jointWeightWithPhase`, `condWeightUnrestrictedPhased_eq`).
   - For equal intrinsic phase `β_W = β_E = β` (`part4_source_phase_comparison`): Part (1) gives
     net angle `g + β` matching the pre-exterior source phase (`EQ-10`, `#ASSUMP-05`) away from
     `extFactor W M2 (g + β) φ = 0`; Parts (2) and (3a) (for nonnegative summable `r` with
     `regMom r (g + β) 0 ≠ 0`) give net angle `0` (and `(3b-even)` likewise via
     `normCondRegPhased_eq_of_equal_phase` + `part3b_even_order_recovers_zero_angle`), canceling
     BOTH `g` and `β` and matching the post-exterior source compensating phase `exp(-i β k)`
     (`EQ-13`, `Ai:2020ptm#EQ-14, #EQ-15`, whereas naive `g = 0` without `exp(-i β k)` disagrees
     whenever `β ∉ 2πℤ` and `M1 ≥ 3 ∨ (M1 = 2 ∧ φ ≠ 0)`,
     `part4_naive_zero_angle_disagrees_with_post_exterior`); and Part (3b-odd) at a shifted
     Dirichlet root `g + β = 2π p / (2N + 1)` (`1 ≤ N, 1 ≤ p ≤ 2N`) matches NEITHER pre-exterior
     `g + β` NOR post-exterior `0` when `M1 ≥ 4` or `(M1 = 3 ∧ φ < π)` (and matches pre-exterior
     `g + β` when `M1 ∈ {2, 3}, φ = π`).

5. **Part (5) — Role of two-dimensional factorization (Section 6):**
   - Positive sufficiency theorems without 2D i.i.d. factorization: Part (1) needs ONLY conditional
     factorization `J(n, Q) = ρ_W(n) E(Q - n)` (`part5_part1_of_conditional_factorization`); Parts
     (2) and (3a) need NEITHER conditional factorization NOR 2D convolution — only finite window
     support `S`, nonzero normalization `∑_{m ∈ S} ρ_W m ≠ 0`, and weak exterior scaling
     `(Weak-FixQ)` / dominated `(Weak-Reg)` (plus nonnegative summable `r` with `S₀ ≠ 0` for 3a)
     (`part5_part2_without_factorization`, `part5_part3a_without_factorization`); Part (4)'s phase
     reduction uses only `k + (Q - k) = Q` (`part5_part4_algebraic_without_factorization`).
   - Three explicit non-factorized counterexamples: hidden interface mode `J_hid` preserves
     Parts (2) and (3a) (`g' = 0`) while breaking Part (1) at `g = π/2` for all even `M2 ≥ 2`
     (`part5_counterexample_hidden_mode`); weak `O(1/M₂)` cross-coupling `J_weak` preserves Part
     (2) and Part (3a) for `sharpReg N` away from Dirichlet zeros while rescaling the Part (3b-odd)
     Dirichlet-root affine slope by `1 + λ * varW W / (4π²)` (`part5_counterexample_weak_coupling`)
     and canceling it at `λ = -4π² / varW W` (`part5_counterexample_weak_coupling_cancels_root`);
     and `O(1)` cross-coupling `J_O1` breaks both Part (2) (distinct `Q = 0` vs `Q = 1` limits) and
     Part (3a) for `sharpReg 1` (distinct `g = 0` vs `g = π/2` limits)
     (`part5_counterexample_O1_coupling`).

Links to `Ai:2024cnp#EQ-08`, `#EQ-10`, `#EQ-13`, `#ASSUMP-04`, `#ASSUMP-05` and
`Ai:2020ptm#EQ-14`, `#EQ-15`. Note that normalized weight definitions (`normCondUnrestricted`,
`normCondFixedQ`, `normCondReg`, and their phased/general counterparts) use Lean totalized division
(`a / 0 = 0`); every converging limit theorem explicitly proves or assumes a nonzero limiting
denominator (hence eventually nonzero as `M2 → ∞`; finite-`M2` denominators can vanish at `M2 = 0`
or small `M2`) and every normalized exponential-form theorem guarantees a nonzero denominator
(while `part3b_asymTwoPointReg_exact_zero` proves `condWeightReg = 0` identically for all `n` and
`M2 ≥ 2` — hence both numerator and denominator vanish — and `part3b_vanishing_leading_denom_blowup`
explicitly tracks `den = 0`, and `normCondUnrestricted_eq` / `part3_sharpReg_N_first_stabilizes`
hold as totalized-division identities).

Signed by @Jorge-Alda | model: gemini-4-neon | effort: xhigh.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_184

noncomputable section

open Complex Real MeasureTheory Filter Topology Set Finset FourierTransform
open scoped Convolution
open LeanHEP.Topics.StrongCP.Extensions.T001_164

/-! ## Section 1: Coset Kinematics, Constrained Plaquette Integral `rho`, and Fourier Duality -/

/-- Flat (constant `1`) plaquette weight. -/
def flatWeight : PlaquetteWeight where
  w := fun _ => 1
  pos := fun _ => zero_lt_one
  even := fun _ => rfl
  periodic := fun _ => rfl
  cont := continuous_const

/-- Unimodality predicate for a plaquette weight: non-increasing on `[0, π]`. -/
def IsUnimodal (W : PlaquetteWeight) : Prop :=
  AntitoneOn W.w (Set.Icc 0 Real.pi)

theorem flatWeight_unimodal : IsUnimodal flatWeight := by
  intro x _ y _ _; exact le_rfl

theorem wilsonWeight_unimodal {β : ℝ} (hβ : 0 ≤ β) : IsUnimodal (wilsonWeight β) := by
  intro x hx y hy hxy
  dsimp [wilsonWeight]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.strictAntiOn_cos.antitoneOn hx hy hxy) hβ)

/-- Window charge on the coset `C_φ = ℤ + φ / (2 π)` indexed by `n : ℤ`. -/
def cosetCharge (φ : ℝ) (n : ℤ) : ℝ :=
  (n : ℝ) + φ / (2 * Real.pi)

/-- Exterior charge `Q - k_n = (Q - n) - φ / (2 π)` on the complementary coset `C_{-φ}`. -/
def extCosetCharge (φ : ℝ) (Q n : ℤ) : ℝ :=
  (Q : ℝ) - cosetCharge φ n

lemma cosetCharge_add_extCosetCharge (φ : ℝ) (Q n : ℤ) :
    cosetCharge φ n + extCosetCharge φ Q n = (Q : ℝ) := by
  unfold extCosetCharge cosetCharge; ring

lemma extCosetCharge_eq_cosetCharge_neg (φ : ℝ) (Q n : ℤ) :
    extCosetCharge φ Q n = cosetCharge (-φ) (Q - n) := by
  unfold extCosetCharge cosetCharge; push_cast; ring

/-- Kinematics lemma connecting the 2D lattice plaquette sum with fixed interface holonomy `φ`
and integer total charge `Q` to the cosets `C_φ` and `C_{-φ}`: if `∑_{p ∈ W} x_p - φ ∈ 2 π ℤ` and
`∑_{p ∈ W} x_p + ∑_{q ∈ E} y_q = 2 π Q`, then the window charge lies in `cosetCharge φ` and the
exterior charge equals `extCosetCharge φ Q n`. -/
theorem window_exterior_coset_kinematics {M1 M2 : ℕ} (x : Fin M1 → ℝ) (y : Fin M2 → ℝ)
    (φ : ℝ) (Q : ℤ)
    (h_iface : ∃ n : ℤ, (∑ p : Fin M1, x p) - φ = 2 * Real.pi * (n : ℝ))
    (h_tot : (∑ p : Fin M1, x p) + (∑ q : Fin M2, y q) = 2 * Real.pi * (Q : ℝ)) :
    ∃ n : ℤ, totalCharge x = cosetCharge φ n ∧ totalCharge y = extCosetCharge φ Q n := by
  obtain ⟨n, hn⟩ := h_iface
  refine ⟨n, ?_, ?_⟩
  · unfold totalCharge cosetCharge
    have hsum : ∑ p : Fin M1, x p = 2 * Real.pi * (n : ℝ) + φ := by linarith
    rw [hsum]
    field_simp [Real.pi_ne_zero]
  · unfold totalCharge extCosetCharge cosetCharge
    have hsumx : ∑ p : Fin M1, x p = 2 * Real.pi * (n : ℝ) + φ := by linarith
    have hsumy : ∑ q : Fin M2, y q = 2 * Real.pi * (Q : ℝ) - (2 * Real.pi * (n : ℝ) + φ) := by
      linarith
    rw [hsumy]
    field_simp [Real.pi_ne_zero]

/-- Single-plaquette charge density `p_W(t) = 1_{(-1/2, 1/2]}(t) · W.w(2 π t)`. -/
def baseDensity (W : PlaquetteWeight) (t : ℝ) : ℝ :=
  if -1 / 2 < t ∧ t ≤ 1 / 2 then W.w (2 * Real.pi * t) else 0

/-- Constrained `M`-plaquette weight `ρ_M(y)` at arbitrary real charge `y : ℝ`, defined as the
`M`-fold linear convolution of `baseDensity W`. For `M ≥ 1` and integers `q : ℤ`, `rho W M q`
coincides with `T001_164.sectorIntegral W M q`. -/
def rho (W : PlaquetteWeight) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, y => baseDensity W y
  | M + 2, y => ∫ t : ℝ, rho W (M + 1) t * baseDensity W (y - t)

/-- Explicit `(k + 1)`-dimensional constrained plaquette integral at arbitrary real target charge
`y : ℝ`, generalizing `T001_164.sectorIntegral W (k + 2) q` from integers `q` to real coset values
`y ∈ C_φ`. -/
def constrainedIntegral (W : PlaquetteWeight) (k : ℕ) (y : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(k + 1 : ℤ)) *
    ∫ φ : Fin (k + 1) → ℝ in Set.univ.pi (fun _ => Set.Ioc (-Real.pi) Real.pi),
      if -Real.pi < 2 * Real.pi * y - ∑ j : Fin (k + 1), φ j ∧
          2 * Real.pi * y - ∑ j : Fin (k + 1), φ j ≤ Real.pi then
        (∏ j : Fin (k + 1), W.w (φ j)) * W.w (2 * Real.pi * y - ∑ j : Fin (k + 1), φ j)
      else 0

lemma constrainedIntegral_int (W : PlaquetteWeight) (k : ℕ) (q : ℤ) :
    constrainedIntegral W k (q : ℝ) = sectorIntegral W (k + 2) q := rfl

lemma baseDensity_nonneg (W : PlaquetteWeight) (t : ℝ) : 0 ≤ baseDensity W t := by
  unfold baseDensity
  split_ifs
  · exact (W.pos _).le
  · exact le_rfl

lemma baseDensity_eq_zero_of_not_mem (W : PlaquetteWeight) {t : ℝ}
    (ht : ¬ (-1 / 2 < t ∧ t ≤ 1 / 2)) : baseDensity W t = 0 := by
  unfold baseDensity; exact ite_eq_right_iff.mpr (fun h => absurd h ht)

lemma baseDensity_eq_zero_of_abs_gt (W : PlaquetteWeight) {t : ℝ} (ht : 1 / 2 < |t|) :
    baseDensity W t = 0 := by
  apply baseDensity_eq_zero_of_not_mem
  rintro ⟨h1, h2⟩
  have : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, h2⟩
  linarith

lemma baseDensity_measurable (W : PlaquetteWeight) : Measurable (baseDensity W) := by
  unfold baseDensity
  have hW : Measurable (fun t : ℝ => W.w (2 * Real.pi * t)) :=
    (W.cont.comp (continuous_const.mul continuous_id)).measurable
  exact Measurable.ite measurableSet_Ioc hW measurable_const

/-- Positive lower and upper bounds `0 < m ≤ W.w φ ≤ M` on `ℝ` (by `2π`-periodicity and continuity
on compact `[-π, π]`). -/
lemma exists_plaquetteWeight_bounds (W : PlaquetteWeight) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ φ : ℝ, m ≤ W.w φ ∧ W.w φ ≤ M := by
  have hcomp : IsCompact (Set.Icc (-Real.pi) Real.pi) := isCompact_Icc
  have hne : (Set.Icc (-Real.pi) Real.pi).Nonempty := ⟨0, by linarith [Real.pi_pos], Real.pi_pos.le⟩
  obtain ⟨φmin, _, hmin⟩ := hcomp.exists_isMinOn hne W.cont.continuousOn
  obtain ⟨φmax, _, hmax⟩ := hcomp.exists_isMaxOn hne W.cont.continuousOn
  refine ⟨W.w φmin, W.w φmax, W.pos φmin, ?_, fun φ => ?_⟩
  · exact hmin ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩ |> fun h =>
      le_trans (hmin ⟨(by linarith [Real.pi_pos] : -Real.pi ≤ 0), Real.pi_pos.le⟩)
        (hmax ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)
  · obtain ⟨k, hk⟩ := wrap_sub_eq_int_mul φ
    have hper : ∀ m : ℤ, ∀ x : ℝ, W.w (x + 2 * Real.pi * (m : ℝ)) = W.w x := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        have heq : x + 2 * Real.pi * (((n : ℤ) + 1 : ℤ) : ℝ) =
            (x + 2 * Real.pi * ((n : ℤ) : ℝ)) + 2 * Real.pi := by push_cast; ring
        rw [heq, W.periodic, ih]
      | pred n ih =>
        intro x
        have heq : x + 2 * Real.pi * ((-(n : ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi =
            x + 2 * Real.pi * ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
        rw [← W.periodic, heq, ih]
    have hφeq : φ = wrap φ + 2 * Real.pi * (k : ℝ) := by linarith
    rw [hφeq, hper k (wrap φ)]
    have hwmem : wrap φ ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨(wrap_gt_neg_pi φ).le, wrap_le_pi φ⟩
    exact ⟨hmin hwmem, hmax hwmem⟩

lemma baseDensity_integrable (W : PlaquetteWeight) : Integrable (baseDensity W) volume := by
  obtain ⟨_, M, hm, hle, hbound⟩ := exists_plaquetteWeight_bounds W
  have hdom : Integrable ((Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ => M)) volume :=
    (integrableOn_const (C := M) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioc
  refine hdom.mono' (baseDensity_measurable W).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  unfold baseDensity
  by_cases ht : t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
  · simp only [Set.mem_Ioc] at ht
    rw [ite_eq_left_iff.mpr (fun h => absurd ht h), Set.indicator_of_mem ht,
      Real.norm_of_nonneg (W.pos _).le]
    exact (hbound _).2
  · simp only [Set.mem_Ioc] at ht
    rw [ite_eq_right_iff.mpr (fun h => absurd h ht), Set.indicator_of_notMem ht, norm_zero]

lemma baseDensity_neg_ae (W : PlaquetteWeight) :
    (fun t => baseDensity W (-t)) =ᵐ[volume] baseDensity W := by
  have hnull : (volume : Measure ℝ) ({-1 / 2, 1 / 2} : Set ℝ) = 0 :=
    (Set.toFinite ({-1 / 2, 1 / 2} : Set ℝ)).measure_zero volume
  have hae : ∀ᵐ t : ℝ ∂volume, t ∉ ({-1 / 2, 1 / 2} : Set ℝ) := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]; exact hnull
  filter_upwards [hae] with t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  unfold baseDensity
  by_cases h1 : -1 / 2 < t ∧ t ≤ 1 / 2
  · have h2 : -1 / 2 < -t ∧ -t ≤ 1 / 2 := by
      refine ⟨?_, by linarith⟩
      rcases lt_or_eq_of_le h1.2 with hlt | heq
      · linarith
      · exact absurd heq ht.2
    rw [ite_eq_left_iff.mpr (fun h => absurd h2 h), ite_eq_left_iff.mpr (fun h => absurd h1 h),
      mul_neg, W.even]
  · have h2 : ¬ (-1 / 2 < -t ∧ -t ≤ 1 / 2) := by
      rintro ⟨a, b⟩
      apply h1
      refine ⟨?_, by linarith⟩
      rcases lt_or_eq_of_le b with hlt | heq
      · linarith
      · exact absurd (by linarith : t = -1 / 2) ht.1
    rw [ite_eq_right_iff.mpr (fun h => absurd h h2), ite_eq_right_iff.mpr (fun h => absurd h h1)]

lemma rho_nonneg (W : PlaquetteWeight) (M : ℕ) (y : ℝ) : 0 ≤ rho W M y := by
  match M with
  | 0 => simp [rho]
  | 1 => exact baseDensity_nonneg W y
  | k + 2 =>
    simp only [rho]
    exact integral_nonneg fun t => mul_nonneg (rho_nonneg W (k + 1) t) (baseDensity_nonneg W (y - t))

lemma rho_eq_zero_of_abs_gt (W : PlaquetteWeight) :
    ∀ {M : ℕ}, 1 ≤ M → ∀ {y : ℝ}, (M : ℝ) / 2 < |y| → rho W M y = 0 := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ k ih =>
    intro _ y hy
    cases k with
    | zero =>
      have hy' : 1 / 2 < |y| := by simpa using hy
      exact baseDensity_eq_zero_of_abs_gt W hy'
    | succ m =>
      change ∫ t : ℝ, rho W (m + 1) t * baseDensity W (y - t) = 0
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [Pi.zero_apply]
      by_cases ht : ((m + 1 : ℕ) : ℝ) / 2 < |t|
      · rw [ih (by omega) ht, zero_mul]
      · push Not at ht
        have hyt : 1 / 2 < |y - t| := by
          have htri : |y| ≤ |y - t| + |t| := by
            simpa using abs_add_le (y - t) t
          push_cast at hy ht ⊢
          linarith
        rw [baseDensity_eq_zero_of_abs_gt W hyt, mul_zero]

lemma rho_eq_zero_of_abs_ge (W : PlaquetteWeight) {M : ℕ} (hM : 2 ≤ M) {y : ℝ}
    (hy : (M : ℝ) / 2 ≤ |y|) : rho W M y = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
  change ∫ t : ℝ, rho W (k + 1) t * baseDensity W (y - t) = 0
  have hnull : (volume : Measure ℝ) ({y - 1 / 2, y + 1 / 2} : Set ℝ) = 0 :=
    (Set.toFinite ({y - 1 / 2, y + 1 / 2} : Set ℝ)).measure_zero volume
  have hae : ∀ᵐ t : ℝ ∂volume, t ∉ ({y - 1 / 2, y + 1 / 2} : Set ℝ) := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]; exact hnull
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with t ht
  dsimp only [Pi.zero_apply]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  by_cases hyt : 1 / 2 < |y - t|
  · rw [baseDensity_eq_zero_of_abs_gt W hyt, mul_zero]
  · push Not at hyt
    have hlt : |y - t| < 1 / 2 := by
      rcases lt_or_eq_of_le hyt with h | h
      · exact h
      · rcases abs_cases (y - t) with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact absurd (by linarith : t = y - 1 / 2) ht.1
        · exact absurd (by linarith : t = y + 1 / 2) ht.2
    have hgt : ((k + 1 : ℕ) : ℝ) / 2 < |t| := by
      have htri : |y| ≤ |y - t| + |t| := by simpa using abs_add_le (y - t) t
      push_cast at hy ⊢
      linarith
    rw [rho_eq_zero_of_abs_gt W (by omega) hgt, zero_mul]

/-- Substitution form `rho W (M + 2) y = ∫ u in (-1/2)..(1/2), rho W (M + 1) (y - u) * W.w (2π u)`. -/
lemma rho_succ_succ_eq_intervalIntegral (W : PlaquetteWeight) (M : ℕ) (y : ℝ) :
    rho W (M + 2) y = ∫ u in (-1 / 2 : ℝ)..(1 / 2), rho W (M + 1) (y - u) * W.w (2 * Real.pi * u) := by
  simp only [rho]
  rw [← MeasureTheory.integral_sub_left_eq_self (fun t => rho W (M + 1) t * baseDensity W (y - t)) volume y]
  have hrew : ∀ u : ℝ, rho W (M + 1) (y - u) * baseDensity W (y - (y - u)) =
      (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator
        (fun u => rho W (M + 1) (y - u) * W.w (2 * Real.pi * u)) u := by
    intro u
    rw [sub_sub_cancel]
    unfold baseDensity
    by_cases hu : u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
    · simp only [Set.mem_Ioc] at hu
      rw [ite_eq_left_iff.mpr (fun h => absurd hu h), Set.indicator_of_mem hu]
    · simp only [Set.mem_Ioc] at hu
      rw [ite_eq_right_iff.mpr (fun h => absurd h hu), mul_zero, Set.indicator_of_notMem hu]
  simp_rw [hrew]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]

/-- If `0 ≤ B` and `W.w φ ≤ B` for all `φ`, then `rho W M y ≤ B ^ M` for every `M ≥ 1` and `y : ℝ`. -/
lemma rho_le_pow_bound (W : PlaquetteWeight) {B : ℝ} (hB : 0 ≤ B) (hW : ∀ φ, W.w φ ≤ B) :
    ∀ M : ℕ, 1 ≤ M → ∀ y : ℝ, rho W M y ≤ B ^ M := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ k ih =>
    intro _ y
    cases k with
    | zero =>
      simp only [Nat.zero_add, rho, pow_one, baseDensity]
      split_ifs
      · exact hW _
      · exact hB
    | succ m =>
      rw [rho_succ_succ_eq_intervalIntegral]
      have hle : ∀ u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
          rho W (m + 1) (y - u) * W.w (2 * Real.pi * u) ≤ B ^ (m + 1) * B := fun u _ =>
        mul_le_mul (ih (by omega) (y - u)) (hW _) (W.pos _).le (pow_nonneg hB _)
      by_cases hint : IntervalIntegrable (fun u => rho W (m + 1) (y - u) * W.w (2 * Real.pi * u))
          volume (-1 / 2) (1 / 2)
      · have hconst : ∫ _u in (-1 / 2 : ℝ)..(1 / 2), B ^ (m + 1) * B = B ^ (m + 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hconst]
        exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hint
          intervalIntegrable_const (fun u hu => hle u ⟨hu.1, hu.2.le⟩)
      · rw [intervalIntegral.integral_undef hint]
        exact pow_nonneg hB _

lemma rho_continuous (W : PlaquetteWeight) : ∀ {M : ℕ}, 2 ≤ M → Continuous (rho W M) := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ k ih =>
    intro hM
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        -- Base case `M = 2`: `rho W 2 y = ∫ u in max (-1/2) (y - 1/2) .. min (1/2) (y + 1/2), ...`
        -- Prove continuity at every `y₀` by Dominated Convergence on `[-1/2, 1/2]`.
        rw [continuous_iff_continuousAt]
        intro y₀
        obtain ⟨_, B, hm, hle, hbound⟩ := exists_plaquetteWeight_bounds W
        have hB : 0 ≤ B := le_trans hm.le hle
        let F : ℝ → ℝ → ℝ := fun y u =>
          (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator
            (fun u => baseDensity W (y - u) * W.w (2 * Real.pi * u)) u
        have hEq : ∀ y : ℝ, rho W 2 y = ∫ u : ℝ, F y u := by
          intro y
          rw [rho_succ_succ_eq_intervalIntegral,
            intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
            ← MeasureTheory.integral_indicator measurableSet_Ioc]
          rfl
        change ContinuousAt (fun y => rho W 2 y) y₀
        simp_rw [hEq]
        refine MeasureTheory.continuousAt_of_dominated (F := F)
          (bound := (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ => B * B))
          ?_ ?_ ?_ ?_
        · refine Filter.Eventually.of_forall fun y => ?_
          have hmeas : Measurable (fun u => baseDensity W (y - u) * W.w (2 * Real.pi * u)) :=
            ((baseDensity_measurable W).comp (measurable_const.sub measurable_id)).mul
              ((W.cont.comp (continuous_const.mul continuous_id)).measurable)
          exact (hmeas.indicator measurableSet_Ioc).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun y => Filter.Eventually.of_forall fun u => ?_
          dsimp only [F]
          by_cases hu : u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
          · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu,
              Real.norm_of_nonneg (mul_nonneg (baseDensity_nonneg W _) (W.pos _).le)]
            have h1 : baseDensity W (y - u) ≤ B := by
              unfold baseDensity; split_ifs
              · exact (hbound _).2
              · exact hB
            exact mul_le_mul h1 (hbound _).2 (W.pos _).le hB
          · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, norm_zero]
        · exact (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
            measurableSet_Ioc
        · have hnull : (volume : Measure ℝ) ({y₀ - 1 / 2, y₀ + 1 / 2} : Set ℝ) = 0 :=
            (Set.toFinite ({y₀ - 1 / 2, y₀ + 1 / 2} : Set ℝ)).measure_zero volume
          have hae : ∀ᵐ u : ℝ ∂volume, u ∉ ({y₀ - 1 / 2, y₀ + 1 / 2} : Set ℝ) := by
            rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]; exact hnull
          filter_upwards [hae] with u hu
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
          dsimp only [F]
          by_cases hmem : u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
          · simp_rw [Set.indicator_of_mem hmem]
            have hbase_cont : ContinuousAt (fun y : ℝ => baseDensity W (y - u)) y₀ := by
              by_cases hin : -1 / 2 < y₀ - u ∧ y₀ - u < 1 / 2
              · have hev : (fun y => baseDensity W (y - u)) =ᶠ[𝓝 y₀]
                    (fun y => W.w (2 * Real.pi * (y - u))) := by
                  have hopen : IsOpen ({y : ℝ | -1 / 2 < y - u} ∩ {y : ℝ | y - u < 1 / 2}) :=
                    (isOpen_lt continuous_const (by fun_prop : Continuous fun y : ℝ => y - u)).inter
                      (isOpen_lt (by fun_prop : Continuous fun y : ℝ => y - u) continuous_const)
                  filter_upwards [hopen.mem_nhds hin] with y hy
                  unfold baseDensity; exact ite_eq_left_iff.mpr (fun h => absurd ⟨hy.1, hy.2.le⟩ h)
                exact (W.cont.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt.congr
                  hev.symm
              · have hout : y₀ - u < -1 / 2 ∨ 1 / 2 < y₀ - u := by
                  by_contra hnot
                  push Not at hnot
                  rcases lt_or_eq_of_le hnot.1 with h1 | h1
                  · rcases lt_or_eq_of_le hnot.2 with h2 | h2
                    · exact hin ⟨h1, h2⟩
                    · exact hu.1 (by linarith)
                  · exact hu.2 (by linarith)
                have hev : (fun y => baseDensity W (y - u)) =ᶠ[𝓝 y₀] (fun _ => (0 : ℝ)) := by
                  rcases hout with hlt | hgt
                  · have hopen : IsOpen {y : ℝ | y - u < -1 / 2} :=
                      isOpen_lt (by fun_prop : Continuous fun y : ℝ => y - u) continuous_const
                    filter_upwards [hopen.mem_nhds hlt] with y hy
                    unfold baseDensity; exact ite_eq_right_iff.mpr (by rintro ⟨h1, _⟩; linarith)
                  · have hopen : IsOpen {y : ℝ | 1 / 2 < y - u} :=
                      isOpen_lt continuous_const (by fun_prop : Continuous fun y : ℝ => y - u)
                    filter_upwards [hopen.mem_nhds hgt] with y hy
                    unfold baseDensity; exact ite_eq_right_iff.mpr (by rintro ⟨_, h2⟩; linarith)
                exact continuousAt_const.congr hev.symm
            exact hbase_cont.mul continuousAt_const
          · simp_rw [Set.indicator_of_notMem hmem]
            exact continuousAt_const
      | succ n =>
        -- Inductive step `M = n + 3 ≥ 3`: `rho W (n + 2)` is already continuous!
        have hcont_prev : Continuous (rho W (n + 2)) := ih (by omega)
        rw [continuous_iff_continuousAt]
        intro y₀
        obtain ⟨_, B, hm, hle, hbound⟩ := exists_plaquetteWeight_bounds W
        have hB : 0 ≤ B := le_trans hm.le hle
        let F : ℝ → ℝ → ℝ := fun y u =>
          (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator
            (fun u => rho W (n + 2) (y - u) * W.w (2 * Real.pi * u)) u
        have hEq : ∀ y : ℝ, rho W (n + 3) y = ∫ u : ℝ, F y u := by
          intro y
          rw [rho_succ_succ_eq_intervalIntegral,
            intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
            ← MeasureTheory.integral_indicator measurableSet_Ioc]
        change ContinuousAt (fun y => rho W (n + 3) y) y₀
        simp_rw [hEq]
        refine MeasureTheory.continuousAt_of_dominated (F := F)
          (bound := (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ => B ^ (n + 2) * B))
          ?_ ?_ ?_ ?_
        · refine Filter.Eventually.of_forall fun y => ?_
          have hmeas : Measurable (fun u => rho W (n + 2) (y - u) * W.w (2 * Real.pi * u)) :=
            ((hcont_prev.comp (continuous_const.sub continuous_id)).mul
              (W.cont.comp (continuous_const.mul continuous_id))).measurable
          exact (hmeas.indicator measurableSet_Ioc).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun y => Filter.Eventually.of_forall fun u => ?_
          dsimp only [F]
          by_cases hu : u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
          · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu,
              Real.norm_of_nonneg (mul_nonneg (rho_nonneg W (n + 2) _) (W.pos _).le)]
            exact mul_le_mul (rho_le_pow_bound W hB (fun φ => (hbound φ).2) (n + 2) (by omega) _)
              (hbound _).2 (W.pos _).le (pow_nonneg hB _)
          · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, norm_zero]
        · exact (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
            measurableSet_Ioc
        · refine Filter.Eventually.of_forall fun u => ?_
          dsimp only [F]
          by_cases hu : u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
          · simp_rw [Set.indicator_of_mem hu]
            exact (hcont_prev.comp (continuous_id.sub continuous_const)).continuousAt.mul continuousAt_const
          · simp_rw [Set.indicator_of_notMem hu]
            exact continuousAt_const

lemma rho_integrable (W : PlaquetteWeight) (M : ℕ) : Integrable (rho W M) volume := by
  match M with
  | 0 => simp [rho]
  | 1 => exact baseDensity_integrable W
  | k + 2 =>
    have hcont : Continuous (rho W (k + 2)) := rho_continuous W (by omega)
    have hsupp : HasCompactSupport (rho W (k + 2)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(((k + 2 : ℕ) : ℝ) / 2)) (b := ((k + 2 : ℕ) : ℝ) / 2)) ?_
      intro y hy
      simp only [Function.mem_support] at hy
      by_contra hnot
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      have hgt : ((k + 2 : ℕ) : ℝ) / 2 < |y| := by
        rcases hnot with h1 | h2
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs y)
        · exact lt_of_lt_of_le h2 (le_abs_self y)
      exact hy (rho_eq_zero_of_abs_gt W (by omega) hgt)
    exact hcont.integrable_of_hasCompactSupport hsupp

lemma baseDensity_sub_neg_ae (W : PlaquetteWeight) (y : ℝ) :
    (fun t => baseDensity W (-(y - t))) =ᵐ[volume] (fun t => baseDensity W (y - t)) := by
  have hnull : (volume : Measure ℝ) ({y - 1 / 2, y + 1 / 2} : Set ℝ) = 0 :=
    (Set.toFinite ({y - 1 / 2, y + 1 / 2} : Set ℝ)).measure_zero volume
  have hae : ∀ᵐ t : ℝ ∂volume, t ∉ ({y - 1 / 2, y + 1 / 2} : Set ℝ) := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]; exact hnull
  filter_upwards [hae] with t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  unfold baseDensity
  by_cases h1 : -1 / 2 < y - t ∧ y - t ≤ 1 / 2
  · have h2 : -1 / 2 < -(y - t) ∧ -(y - t) ≤ 1 / 2 := by
      refine ⟨?_, by linarith⟩
      rcases lt_or_eq_of_le h1.2 with hlt | heq
      · linarith
      · exact absurd (by linarith : t = y - 1 / 2) ht.1
    rw [ite_eq_left_iff.mpr (fun h => absurd h2 h), ite_eq_left_iff.mpr (fun h => absurd h1 h),
      mul_neg, W.even]
  · have h2 : ¬ (-1 / 2 < -(y - t) ∧ -(y - t) ≤ 1 / 2) := by
      rintro ⟨a, b⟩
      apply h1
      refine ⟨?_, by linarith⟩
      rcases lt_or_eq_of_le b with hlt | heq
      · linarith
      · exact absurd (by linarith : t = y + 1 / 2) ht.2
    rw [ite_eq_right_iff.mpr (fun h => absurd h h2), ite_eq_right_iff.mpr (fun h => absurd h h1)]

/-- Exact evenness `rho W M (-y) = rho W M y` for all `M ≥ 2` (in contrast to `M = 1`, where
`rho W 1 (1/2) = W.w π > 0` while `rho W 1 (-1/2) = 0`). -/
theorem rho_even (W : PlaquetteWeight) : ∀ {M : ℕ}, 2 ≤ M → ∀ y : ℝ, rho W M (-y) = rho W M y := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ k ih =>
    intro hM y
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        change ∫ t : ℝ, baseDensity W t * baseDensity W (-y - t) =
          ∫ t : ℝ, baseDensity W t * baseDensity W (y - t)
        rw [← MeasureTheory.integral_neg_eq_self (fun t => baseDensity W t * baseDensity W (-y - t)) volume]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [baseDensity_neg_ae W, baseDensity_sub_neg_ae W y] with t ht1 ht2
        have heq : -y - -t = -(y - t) := by ring
        rw [heq, ht1, ht2]
      | succ n =>
        change ∫ t : ℝ, rho W (n + 2) t * baseDensity W (-y - t) =
          ∫ t : ℝ, rho W (n + 2) t * baseDensity W (y - t)
        rw [← MeasureTheory.integral_neg_eq_self (fun t => rho W (n + 2) t * baseDensity W (-y - t)) volume]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [baseDensity_sub_neg_ae W y] with t ht2
        have heq : -y - -t = -(y - t) := by ring
        rw [heq, ih (by omega) t, ht2]

/-- Explicit `M = 1` boundary asymmetry at `y = ±1/2` (from the half-open principal branch `(-π, π]`). -/
theorem rho_one_boundary_asymmetry (W : PlaquetteWeight) :
    rho W 1 (1 / 2) = W.w Real.pi ∧ rho W 1 (-1 / 2) = 0 ∧ rho W 1 (-1 / 2) ≠ rho W 1 (1 / 2) := by
  have h1 : rho W 1 (1 / 2) = W.w Real.pi := by
    simp only [rho, baseDensity]
    rw [ite_eq_left_iff.mpr (by intro h; exfalso; apply h; norm_num)]
    congr 1; ring
  have h2 : rho W 1 (-1 / 2) = 0 := by
    simp only [rho, baseDensity]
    exact ite_eq_right_iff.mpr (by norm_num)
  exact ⟨h1, h2, by rw [h1, h2]; exact (W.pos Real.pi).ne⟩

/-- Strict positivity `rho W M y > 0` for all `M ≥ 2` and `|y| < M / 2`. -/
theorem rho_pos_of_abs_lt (W : PlaquetteWeight) :
    ∀ {M : ℕ}, 2 ≤ M → ∀ {y : ℝ}, |y| < (M : ℝ) / 2 → 0 < rho W M y := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ k ih =>
    intro hM y hy
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        -- `M = 2`: `|y| < 1`
        have hy' : |y| < 1 := by norm_num at hy; exact hy
        obtain ⟨mW, _, hmW, _, hbound⟩ := exists_plaquetteWeight_bounds W
        rw [rho_succ_succ_eq_intervalIntegral]
        let a : ℝ := max (-1 / 2) (y - 1 / 2)
        let b : ℝ := min (1 / 2) (y + 1 / 2)
        have hab : a < b := by
          dsimp only [a, b]
          have ⟨h1, h2⟩ := abs_lt.mp hy'
          simp only [max_lt_iff, lt_min_iff]
          constructor <;> constructor <;> linarith
        have ha_ge : -1 / 2 ≤ a := le_max_left _ _
        have hb_le : b ≤ 1 / 2 := min_le_left _ _
        have hstep1 : ∫ u in a..b, mW * mW ≤
            ∫ u in a..b, baseDensity W (y - u) * W.w (2 * Real.pi * u) := by
          have hint : IntervalIntegrable (fun u => baseDensity W (y - u) * W.w (2 * Real.pi * u))
              volume a b := by
            have hfull : IntegrableOn (fun u => baseDensity W (y - u) * W.w (2 * Real.pi * u))
                (Set.Ioc (-1 / 2) (1 / 2)) volume := by
              obtain ⟨_, B, hm, hle, hbd⟩ := exists_plaquetteWeight_bounds W
              have hB : 0 ≤ B := le_trans hm.le hle
              refine (integrableOn_const (C := B * B) (hs := by
                rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
                (((baseDensity_measurable W).comp (measurable_const.sub measurable_id)).mul
                  (W.cont.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
                (Filter.Eventually.of_forall fun u => ?_)
              rw [Real.norm_of_nonneg (mul_nonneg (baseDensity_nonneg W _) (W.pos _).le)]
              have h1 : baseDensity W (y - u) ≤ B := by
                unfold baseDensity; split_ifs
                · exact (hbd _).2
                · exact hB
              exact mul_le_mul h1 (hbd _).2 (W.pos _).le hB
            have hsub : Set.Ioc a b ⊆ Set.Ioc (-1 / 2) (1 / 2) := fun u hu =>
              ⟨lt_of_le_of_lt ha_ge hu.1, le_trans hu.2 hb_le⟩
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (hfull.mono_set hsub)
          refine intervalIntegral.integral_mono_on_of_le_Ioo hab.le intervalIntegrable_const hint
            fun u hu => ?_
          have h1 : y - 1 / 2 < u := lt_of_le_of_lt (le_max_right _ _) hu.1
          have h2 : u < y + 1 / 2 := lt_of_lt_of_le hu.2 (min_le_right _ _)
          have hbd : baseDensity W (y - u) = W.w (2 * Real.pi * (y - u)) := by
            unfold baseDensity; exact ite_eq_left_iff.mpr (fun h => absurd ⟨by linarith, by linarith⟩ h)
          rw [hbd]
          exact mul_le_mul (hbound _).1 (hbound _).1 hmW.le (W.pos _).le
        have hstep2 : ∫ u in a..b, baseDensity W (y - u) * W.w (2 * Real.pi * u) ≤
            ∫ u in (-1 / 2 : ℝ)..(1 / 2), baseDensity W (y - u) * W.w (2 * Real.pi * u) := by
          rw [intervalIntegral.integral_of_le hab.le,
            intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
          have hfull : IntegrableOn (fun u => baseDensity W (y - u) * W.w (2 * Real.pi * u))
              (Set.Ioc (-1 / 2) (1 / 2)) volume := by
            obtain ⟨_, B, hm, hle, hbd⟩ := exists_plaquetteWeight_bounds W
            have hB : 0 ≤ B := le_trans hm.le hle
            refine (integrableOn_const (C := B * B) (hs := by
              rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
              (((baseDensity_measurable W).comp (measurable_const.sub measurable_id)).mul
                (W.cont.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
              (Filter.Eventually.of_forall fun u => ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (baseDensity_nonneg W _) (W.pos _).le)]
            have h1 : baseDensity W (y - u) ≤ B := by
              unfold baseDensity; split_ifs
              · exact (hbd _).2
              · exact hB
            exact mul_le_mul h1 (hbd _).2 (W.pos _).le hB
          exact setIntegral_mono_set hfull
            (Filter.Eventually.of_forall fun u => mul_nonneg (baseDensity_nonneg W _) (W.pos _).le)
            (Filter.Eventually.of_forall fun u hu => ⟨lt_of_le_of_lt ha_ge hu.1, le_trans hu.2 hb_le⟩)
        have hconst : ∫ _u in a..b, mW * mW = (b - a) * (mW * mW) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        have hpos : 0 < (b - a) * (mW * mW) := mul_pos (sub_pos.mpr hab) (mul_pos hmW hmW)
        change 0 < ∫ u in (-1 / 2 : ℝ)..(1 / 2), baseDensity W (y - u) * W.w (2 * Real.pi * u)
        linarith
      | succ n =>
        -- `M = n + 3 ≥ 3`: integrand `u ↦ rho W (n + 2) (y - u) * W.w (2π u)` is continuous and ≥ 0
        rw [rho_succ_succ_eq_intervalIntegral]
        have hcont : Continuous (fun u : ℝ => rho W (n + 2) (y - u) * W.w (2 * Real.pi * u)) :=
          ((rho_continuous W (by omega)).comp (continuous_const.sub continuous_id)).mul
            (W.cont.comp (continuous_const.mul continuous_id))
        let u₀ : ℝ := y / ((n + 3 : ℕ) : ℝ)
        have hden : (0 : ℝ) < (n + 3 : ℕ) := by positivity
        have hu₀_abs : |u₀| < 1 / 2 := by
          dsimp only [u₀]
          rw [abs_div, abs_of_pos hden, div_lt_iff₀ hden]
          linarith
        have hyu₀_abs : |y - u₀| < ((n + 2 : ℕ) : ℝ) / 2 := by
          have heq : y - u₀ = ((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) * y := by
            dsimp only [u₀]; push_cast; field_simp [hden.ne']; ring
          rw [heq, abs_mul, abs_of_pos (by positivity)]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          have hpos2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
          nlinarith
        refine intervalIntegral.integral_pos (by norm_num : (-1 / 2 : ℝ) < 1 / 2) hcont.continuousOn
          (fun u _ => mul_nonneg (rho_nonneg W (n + 2) _) (W.pos _).le)
          ⟨u₀, ⟨by linarith [(abs_lt.mp hu₀_abs).1], (abs_lt.mp hu₀_abs).2.le⟩,
            mul_pos (ih (by omega) hyu₀_abs) (W.pos _)⟩

/-- `rho W 1 (q : ℝ) = sectorIntegral W 1 q`. -/
theorem rho_one_int (W : PlaquetteWeight) (q : ℤ) :
    rho W 1 (q : ℝ) = sectorIntegral W 1 q := by
  simp only [rho, baseDensity, sectorIntegral]
  by_cases hq : q = 0
  · subst hq
    rw [Int.cast_zero, mul_zero, ite_eq_left_iff.mpr (by intro h; exfalso; apply h; norm_num),
      ite_eq_left_iff.mpr (by intro h; exact absurd rfl h)]
  · have hnot : ¬ (-1 / 2 < (q : ℝ) ∧ (q : ℝ) ≤ 1 / 2) := by
      rintro ⟨h1, h2⟩
      have : (q : ℤ) = 0 := by
        have hq1 : (-1 : ℤ) < q := by
          by_contra h; push Not at h
          have : (q : ℝ) ≤ -1 := by exact_mod_cast h
          linarith
        have hq2 : q < (1 : ℤ) := by
          by_contra h; push Not at h
          have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
          linarith
        omega
      exact hq this
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), ite_eq_right_iff.mpr (fun h => absurd h hq)]

/-- Bridge between the recursive convolution `rho W (k + 2) y` and the explicit `(k + 1)`-dimensional
constrained plaquette integral `constrainedIntegral W k y` (hence `rho W M q = sectorIntegral W M q`
for all `M ≥ 1` and `q : ℤ`). -/
theorem rho_eq_constrainedIntegral (W : PlaquetteWeight) :
    ∀ k : ℕ, ∀ y : ℝ, rho W (k + 2) y = constrainedIntegral W k y := by
  intro k
  induction k with
  | zero =>
    intro y
    rw [rho_succ_succ_eq_intervalIntegral]
    unfold constrainedIntegral
    simp only [Nat.zero_add]
    -- Collapse `Fin 1 → ℝ` to `ℝ` via `MeasurableEquiv.funUnique`
    let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hpre : e ⁻¹' Set.Ioc (-Real.pi) Real.pi =
        Set.univ.pi (fun _ : Fin 1 => Set.Ioc (-Real.pi) Real.pi) := by
      ext φ
      simp only [e, Set.mem_preimage, MeasurableEquiv.funUnique_apply, Set.mem_univ_pi]
      exact ⟨fun h j => by rw [Subsingleton.elim j 0]; exact h, fun h => h 0⟩
    have h1D :
        (∫ φ : Fin 1 → ℝ in Set.univ.pi (fun _ : Fin 1 => Set.Ioc (-Real.pi) Real.pi),
          if -Real.pi < 2 * Real.pi * y - ∑ j : Fin 1, φ j ∧
              2 * Real.pi * y - ∑ j : Fin 1, φ j ≤ Real.pi then
            (∏ j : Fin 1, W.w (φ j)) * W.w (2 * Real.pi * y - ∑ j : Fin 1, φ j)
          else 0) =
        ∫ φ : ℝ in Set.Ioc (-Real.pi) Real.pi,
          if -Real.pi < 2 * Real.pi * y - φ ∧ 2 * Real.pi * y - φ ≤ Real.pi then
            W.w φ * W.w (2 * Real.pi * y - φ)
          else 0 := by
      rw [← hpre]
      have hset := hmp.setIntegral_preimage_emb e.measurableEmbedding
        (fun φ : ℝ => if -Real.pi < 2 * Real.pi * y - φ ∧ 2 * Real.pi * y - φ ≤ Real.pi then
          W.w φ * W.w (2 * Real.pi * y - φ) else 0)
        (Set.Ioc (-Real.pi) Real.pi)
      rw [← hset]
      refine MeasureTheory.setIntegral_congr_fun
        (hpre.symm ▸ MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun φ _ => ?_
      simp [e]
    rw [h1D, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    -- Substitute `φ = 2 π u`
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun φ : ℝ => if -Real.pi < 2 * Real.pi * y - φ ∧ 2 * Real.pi * y - φ ≤ Real.pi then
        W.w φ * W.w (2 * Real.pi * y - φ) else 0)
      (a := -1 / 2) (b := 1 / 2) (c := 2 * Real.pi)
    have hlo : 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi := by ring
    have hhi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [hlo, hhi, smul_eq_mul] at hcomp
    have hzpow0 : (2 * Real.pi) ^ (-(↑(0 : ℕ) + 1 : ℤ)) = (2 * Real.pi)⁻¹ := by norm_num
    rw [hzpow0, ← hcomp (by positivity)]
    congr 1; ext u
    have hcond : (-Real.pi < 2 * Real.pi * y - 2 * Real.pi * u ∧
        2 * Real.pi * y - 2 * Real.pi * u ≤ Real.pi) ↔
        (-1 / 2 < y - u ∧ y - u ≤ 1 / 2) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith [Real.pi_pos]
    simp only [rho, baseDensity]
    by_cases hu : -1 / 2 < y - u ∧ y - u ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr (fun h => absurd hu h),
        ite_eq_left_iff.mpr (fun h => absurd (hcond.mpr hu) h)]
      have heq : 2 * Real.pi * (y - u) = 2 * Real.pi * y - 2 * Real.pi * u := by ring
      rw [heq]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hu),
        ite_eq_right_iff.mpr (fun h => absurd h (fun hc => hu (hcond.mp hc))), zero_mul]
  | succ m ih =>
    intro y
    rw [rho_succ_succ_eq_intervalIntegral]
    simp_rw [ih]
    unfold constrainedIntegral
    -- Pull `(2π)^{-(m+1)}` out and rewrite the `u`-integral as a `φ₀ ∈ (-π, π]` integral
    have hrew_u : ∀ u : ℝ,
        ((2 * Real.pi) ^ (-(m + 1 : ℤ)) *
          ∫ φ : Fin (m + 1) → ℝ in Set.univ.pi (fun _ => Set.Ioc (-Real.pi) Real.pi),
            if -Real.pi < 2 * Real.pi * (y - u) - ∑ j, φ j ∧
                2 * Real.pi * (y - u) - ∑ j, φ j ≤ Real.pi then
              (∏ j, W.w (φ j)) * W.w (2 * Real.pi * (y - u) - ∑ j, φ j) else 0) *
          W.w (2 * Real.pi * u) =
        (2 * Real.pi) ^ (-(m + 1 : ℤ)) *
          ∫ φ : Fin (m + 1) → ℝ in Set.univ.pi (fun _ => Set.Ioc (-Real.pi) Real.pi),
            if -Real.pi < 2 * Real.pi * y - (2 * Real.pi * u + ∑ j, φ j) ∧
                2 * Real.pi * y - (2 * Real.pi * u + ∑ j, φ j) ≤ Real.pi then
              (W.w (2 * Real.pi * u) * ∏ j, W.w (φ j)) *
                W.w (2 * Real.pi * y - (2 * Real.pi * u + ∑ j, φ j)) else 0 := by
      intro u
      rw [mul_assoc, ← MeasureTheory.integral_mul_const]
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
      dsimp only
      have heq : 2 * Real.pi * (y - u) - ∑ j, φ j = 2 * Real.pi * y - (2 * Real.pi * u + ∑ j, φ j) := by
        ring
      rw [heq]; split_ifs <;> ring
    simp_rw [hrew_u, intervalIntegral.integral_const_mul]
    -- Change variable `φ₀ = 2 π u` in the outer integral
    let G : ℝ → (Fin (m + 1) → ℝ) → ℝ := fun φ₀ φ =>
      if -Real.pi < 2 * Real.pi * y - (φ₀ + ∑ j, φ j) ∧
          2 * Real.pi * y - (φ₀ + ∑ j, φ j) ≤ Real.pi then
        (W.w φ₀ * ∏ j, W.w (φ j)) * W.w (2 * Real.pi * y - (φ₀ + ∑ j, φ j))
      else 0
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun φ₀ : ℝ => ∫ φ in Set.univ.pi (fun _ : Fin (m + 1) => Set.Ioc (-Real.pi) Real.pi), G φ₀ φ)
      (a := -1 / 2) (b := 1 / 2) (c := 2 * Real.pi)
    have hlo : 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi := by ring
    have hhi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [hlo, hhi, smul_eq_mul] at hcomp
    change (2 * Real.pi) ^ (-(m + 1 : ℤ)) *
        ∫ u in (-1 / 2 : ℝ)..(1 / 2),
          (fun φ₀ => ∫ φ in Set.univ.pi (fun _ : Fin (m + 1) => Set.Ioc (-Real.pi) Real.pi), G φ₀ φ)
            (2 * Real.pi * u) = _
    rw [hcomp (by positivity)]
    have hzpow : (2 * Real.pi) ^ (-(m + 1 : ℤ)) * (2 * Real.pi)⁻¹ =
        (2 * Real.pi) ^ (-(((m + 1 : ℕ) : ℤ) + 1)) := by
      have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [← zpow_neg_one, ← zpow_add₀ hne]
      have hexp : -(m + 1 : ℤ) + -1 = -(((m + 1 : ℕ) : ℤ) + 1) := by omega
      rw [hexp]
    rw [← mul_assoc, hzpow]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    -- Combine product integral into `Fin (m + 2) → ℝ` via `volume_preserving_piFinSuccAbove`
    let I1 : Set ℝ := Set.Ioc (-Real.pi) Real.pi
    let Im : Set (Fin (m + 1) → ℝ) := Set.univ.pi (fun _ => I1)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0
    have hpre : e ⁻¹' (I1 ×ˢ Im) = Set.univ.pi (fun _ : Fin (m + 2) => I1) := by
      ext ψ
      simp only [e, Im, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · rintro ⟨h0, htail⟩ j
        exact Fin.cases h0 (fun i => htail i) j
      · intro h
        exact ⟨h 0, fun i => h i.succ⟩
    have hG_int : Integrable (Function.uncurry G) ((volume.restrict I1).prod (volume.restrict Im)) := by
      obtain ⟨_, B, hm, hle, hbound⟩ := exists_plaquetteWeight_bounds W
      have hB : 0 ≤ B := le_trans hm.le hle
      have hI1_fin : volume I1 < ⊤ := by
        dsimp only [I1]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      have hIm_fin : volume Im < ⊤ := by
        dsimp only [Im]
        change Measure.pi (fun _ : Fin (m + 1) => (volume : Measure ℝ)) _ < ⊤
        rw [Measure.pi_pi]
        exact ENNReal.prod_lt_top fun _ _ => hI1_fin
      have hprod_fin : IsFiniteMeasure ((volume.restrict I1).prod (volume.restrict Im)) := by
        refine ⟨?_⟩
        rw [← Set.univ_prod_univ, Measure.prod_prod]
        simp only [Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top hI1_fin hIm_fin
      have hmeas : Measurable (Function.uncurry G) := by
        have hW := W.cont
        have hcond : MeasurableSet {p : ℝ × (Fin (m + 1) → ℝ) |
            -Real.pi < 2 * Real.pi * y - (p.1 + ∑ j, p.2 j) ∧
              2 * Real.pi * y - (p.1 + ∑ j, p.2 j) ≤ Real.pi} :=
          (by fun_prop : Continuous fun p : ℝ × (Fin (m + 1) → ℝ) =>
            2 * Real.pi * y - (p.1 + ∑ j, p.2 j)).measurable measurableSet_Ioc
        have hval : Continuous fun p : ℝ × (Fin (m + 1) → ℝ) =>
            (W.w p.1 * ∏ j, W.w (p.2 j)) * W.w (2 * Real.pi * y - (p.1 + ∑ j, p.2 j)) := by
          fun_prop
        exact Measurable.ite hcond hval.measurable measurable_const
      refine (integrable_const (B ^ (m + 3)) (μ := (volume.restrict I1).prod (volume.restrict Im))).mono'
        hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨φ₀, φ⟩ => ?_)
      dsimp only [Function.uncurry, G]
      split_ifs
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (W.pos _).le
          (Finset.prod_nonneg fun _ _ => (W.pos _).le)) (W.pos _).le)]
        have h1 : W.w φ₀ * ∏ j : Fin (m + 1), W.w (φ j) ≤ B * B ^ (m + 1) :=
          mul_le_mul (hbound _).2 (by
            calc (∏ j : Fin (m + 1), W.w (φ j)) ≤ ∏ _j : Fin (m + 1), B :=
                  Finset.prod_le_prod₀ (fun _ _ => (W.pos _).le) (fun _ _ => (hbound _).2)
              _ = B ^ (m + 1) := by simp)
            (Finset.prod_nonneg fun _ _ => (W.pos _).le) hB
        calc (W.w φ₀ * ∏ j, W.w (φ j)) * W.w (2 * Real.pi * y - (φ₀ + ∑ j, φ j))
            ≤ (B * B ^ (m + 1)) * B := mul_le_mul h1 (hbound _).2 (W.pos _).le (by positivity)
          _ = B ^ (m + 3) := by ring
      · rw [norm_zero]; exact pow_nonneg hB _
    have hprod_eq : (∫ φ₀ in I1, ∫ φ in Im, G φ₀ φ) =
        ∫ p in I1 ×ˢ Im, Function.uncurry G p ∂(volume.prod volume) := by
      have h1 := (MeasureTheory.integral_prod (f := Function.uncurry G) hG_int).symm
      rwa [Measure.prod_restrict] at h1
    change (∫ φ₀ in I1, ∫ φ in Im, G φ₀ φ) = _
    rw [hprod_eq]
    have hset := hmp.setIntegral_preimage_emb e.measurableEmbedding (Function.uncurry G) (I1 ×ˢ Im)
    rw [← hset, hpre]
    refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
      fun ψ _ => ?_
    simp only [Function.uncurry, G, e, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.sum_univ_succ, Fin.prod_univ_succ]
    rfl

theorem rho_int_eq_sectorIntegral (W : PlaquetteWeight) {M : ℕ} (hM : 1 ≤ M) (q : ℤ) :
    rho W M (q : ℝ) = sectorIntegral W M q := by
  match M with
  | 0 => omega
  | 1 => exact rho_one_int W q
  | k + 2 => exact rho_eq_constrainedIntegral W k (q : ℝ)

/-! ### Fourier Transform, Parseval `L²` Summability/Integrability, and Fourier Inversion -/

/-- Exact Fourier transform of `baseDensity W`: `𝓕 (baseDensity W) ξ = modeCoeff W ξ`. -/
theorem fourier_baseDensity (W : PlaquetteWeight) (ξ : ℝ) :
    𝓕 (fun t : ℝ => (baseDensity W t : ℂ)) ξ = (modeCoeff W ξ : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hrew : ∀ t : ℝ,
      Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) • (baseDensity W t : ℂ) =
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator
          (fun t => (W.w (2 * Real.pi * t) : ℂ) *
            Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) * ((2 * Real.pi * t : ℝ) : ℂ))) t := by
    intro t
    unfold baseDensity
    by_cases ht : t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
    · have ht' : -1 / 2 < t ∧ t ≤ 1 / 2 := ht
      rw [ite_eq_left_iff.mpr (fun h => absurd ht' h), Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
      congr 2; push_cast; ring
    · have ht' : ¬ (-1 / 2 < t ∧ t ≤ 1 / 2) := ht
      rw [ite_eq_right_iff.mpr (fun h => absurd h ht'), Complex.ofReal_zero, smul_zero,
        Set.indicator_of_notMem ht]
  simp_rw [hrew]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun φ : ℝ => (W.w φ : ℂ) * Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) * (φ : ℂ)))
    (a := -1 / 2) (b := 1 / 2) (c := 2 * Real.pi)
  have hlo : 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi := by ring
  have hhi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [hlo, hhi, Complex.real_smul] at hcomp
  rw [hcomp (by positivity)]
  have h1 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; rw [one_div]
  rw [h1, complex_modeCoeff_eq W (-ξ), modeCoeff_even W ξ]

/-- Exact Fourier transform of `rho W M`: `𝓕 (rho W M) ξ = (modeCoeff W ξ) ^ M` for all `M ≥ 1`. -/
theorem fourier_rho (W : PlaquetteWeight) :
    ∀ {M : ℕ}, 1 ≤ M → ∀ ξ : ℝ,
      𝓕 (fun y : ℝ => (rho W M y : ℂ)) ξ = ((modeCoeff W ξ : ℂ)) ^ M := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ k ih =>
    intro _ ξ
    cases k with
    | zero =>
      change 𝓕 (fun y : ℝ => (baseDensity W y : ℂ)) ξ = ((modeCoeff W ξ : ℂ)) ^ 1
      rw [pow_one]
      exact fourier_baseDensity W ξ
    | succ m =>
      have hconv : (fun y : ℝ => (rho W (m + 2) y : ℂ)) =
          (fun t : ℝ => (rho W (m + 1) t : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ]
            (fun t : ℝ => (baseDensity W t : ℂ)) := by
        ext y
        simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        change Complex.ofRealCLM (∫ t : ℝ, rho W (m + 1) t * baseDensity W (y - t)) =
          ∫ t : ℝ, (rho W (m + 1) t : ℂ) * (baseDensity W (y - t) : ℂ)
        have hint : Integrable (fun t : ℝ => rho W (m + 1) t * baseDensity W (y - t)) volume := by
          obtain ⟨_, B, hm, hle, hbound⟩ := exists_plaquetteWeight_bounds W
          have hB : 0 ≤ B := le_trans hm.le hle
          have hdom : Integrable (fun t => B * |rho W (m + 1) t|) volume :=
            (rho_integrable W (m + 1)).abs.const_mul B
          refine hdom.mono' (((rho_integrable W (m + 1)).aestronglyMeasurable).mul
            ((baseDensity_measurable W).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun t => ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (baseDensity_nonneg W _), mul_comm]
          have hle1 : baseDensity W (y - t) ≤ B := by
            unfold baseDensity; split_ifs
            · exact (hbound _).2
            · exact hB
          exact mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
        rw [← Complex.ofRealCLM.integral_comp_comm hint]
        simp [Complex.ofRealCLM_apply]
      have hf1 : Integrable (fun t : ℝ => (rho W (m + 1) t : ℂ)) volume :=
        (rho_integrable W (m + 1)).ofReal
      have hf2 : Integrable (fun t : ℝ => (baseDensity W t : ℂ)) volume :=
        (baseDensity_integrable W).ofReal
      rw [hconv, Real.fourier_smul_convolution_eq (E := ℝ) (F₁ := ℂ) hf1 hf2 ξ,
        ih (by omega) ξ, fourier_baseDensity W ξ, smul_eq_mul]
      ring

/-- Parseval identity for shifted `modeCoeff`: for every `u : ℝ`,
`∑' n : ℤ, (modeCoeff W (n - u))² = (1 / (2 π)) ∫_{-π}^{π} W.w(φ)² dφ`. -/
theorem hasSum_modeCoeff_sq_shift (W : PlaquetteWeight) (u : ℝ) :
    HasSum (fun n : ℤ => (modeCoeff W ((n : ℝ) - u)) ^ 2)
      ((1 / (2 * Real.pi)) * ∫ φ in (-Real.pi)..Real.pi, (W.w φ) ^ 2) := by
  have hab : (-Real.pi : ℝ) < Real.pi := by linarith [Real.pi_pos]
  let f : ℝ → ℂ := fun φ => (W.w φ : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (φ : ℂ))
  have hf_cont : Continuous f :=
    (Complex.continuous_ofReal.comp W.cont).mul
      (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))
  have hL2 : MemLp f 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    obtain ⟨_, B, hm, hle, hbound⟩ := exists_plaquetteWeight_bounds W
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.of_bound hf_cont.aestronglyMeasurable B (Filter.Eventually.of_forall fun φ => ?_)
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (W.pos φ).le]
    have hunit : ‖Complex.exp (Complex.I * (u : ℂ) * (φ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hunit, mul_one]
    exact (hbound φ).2
  have hP := hasSum_sq_fourierCoeffOn hab hL2
  have hcoeff : ∀ n : ℤ, ‖fourierCoeffOn hab f n‖ ^ 2 = (modeCoeff W ((n : ℝ) - u)) ^ 2 := by
    intro n
    rw [fourierCoeffOn_eq_integral f n hab]
    have hlen : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
    have heq : (1 / (Real.pi - -Real.pi)) •
        ∫ x in (-Real.pi)..Real.pi,
          fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) • f x =
        (modeCoeff W ((n : ℝ) - u) : ℂ) := by
      rw [Complex.real_smul, hlen]
      have h1 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; rfl
      have hneg : modeCoeff W ((n : ℝ) - u) = modeCoeff W (u - (n : ℝ)) := by
        rw [← modeCoeff_even W ((n : ℝ) - u)]; congr 1; ring
      rw [h1, hneg, ← complex_modeCoeff_eq W (u - (n : ℝ))]
      congr 1
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp only [f]
      rw [fourier_coe_apply, smul_eq_mul]
      have harg : 2 * Real.pi * Complex.I * ↑(-n) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
          -Complex.I * (n : ℂ) * (x : ℂ) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        push_cast; field_simp [hpi]
      rw [harg]
      calc Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) *
            ((W.w x : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)))
          = (W.w x : ℂ) * (Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) *
              Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))) := by ring
        _ = (W.w x : ℂ) * Complex.exp (Complex.I * ((u - (n : ℝ) : ℝ) : ℂ) * (x : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm : ∀ x : ℝ, ‖f x‖ ^ 2 = (W.w x) ^ 2 := by
    intro x
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (W.pos x).le]
    have hunit : ‖Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hunit, mul_one]
  simp_rw [hcoeff, hnorm] at hP
  have hpre : (Real.pi - -Real.pi)⁻¹ • ∫ x in (-Real.pi)..Real.pi, W.w x ^ 2 =
      (1 / (2 * Real.pi)) * ∫ x in (-Real.pi)..Real.pi, W.w x ^ 2 := by
    rw [smul_eq_mul, one_div]; congr 2; ring
  rwa [hpre] at hP

/-- For every `PlaquetteWeight W`, `|modeCoeff W s| ≤ modeCoeff W 0` for all `s : ℝ`. -/
theorem abs_modeCoeff_le_zero (W : PlaquetteWeight) (s : ℝ) :
    |modeCoeff W s| ≤ modeCoeff W 0 := by
  unfold modeCoeff
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcos : ∀ φ : ℝ, ‖W.w φ * Real.cos (s * φ)‖ ≤ W.w φ * Real.cos (0 * φ) := by
    intro φ
    rw [zero_mul, Real.cos_zero, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (W.pos φ)]
    exact mul_le_of_le_one_right (W.pos φ).le (Real.abs_cos_le_one _)
  exact le_trans (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos]))
    (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((W.cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).abs.intervalIntegrable _ _)
      ((W.cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      (fun φ _ => by simpa [Real.norm_eq_abs] using hcos φ))

/-- Strict spectral inequality: `|modeCoeff W s| < modeCoeff W 0` for EVERY `PlaquetteWeight W`
and EVERY `s ≠ 0`. -/
theorem abs_modeCoeff_lt_zero (W : PlaquetteWeight) {s : ℝ} (hs : s ≠ 0) :
    |modeCoeff W s| < modeCoeff W 0 := by
  rw [abs_lt]
  constructor
  · -- `-modeCoeff W 0 < modeCoeff W s` ↔ `0 < ∫ W.w φ (1 + cos(s φ))`
    have hadd : 0 < ∫ φ in (-Real.pi)..Real.pi, W.w φ * (1 + Real.cos (s * φ)) := by
      refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
        (W.cont.mul (continuous_const.add (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))).continuousOn
        (fun φ _ => mul_nonneg (W.pos φ).le (by linarith [Real.neg_one_le_cos (s * φ)]))
        ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ?_⟩
      rw [mul_zero, Real.cos_zero]; linarith [W.pos 0]
    have h1 : IntervalIntegrable W.w volume (-Real.pi) Real.pi := W.cont.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun φ => W.w φ * Real.cos (s * φ)) volume (-Real.pi) Real.pi :=
      (W.cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have heq : (∫ φ in (-Real.pi)..Real.pi, W.w φ * (1 + Real.cos (s * φ))) =
        (∫ φ in (-Real.pi)..Real.pi, W.w φ) + (∫ φ in (-Real.pi)..Real.pi, W.w φ * Real.cos (s * φ)) := by
      rw [← intervalIntegral.integral_add h1 h2]; congr 1; ext φ; ring
    have hmul : 0 < (1 / (2 * Real.pi)) * (∫ φ in (-Real.pi)..Real.pi, W.w φ * (1 + Real.cos (s * φ))) :=
      mul_pos (by positivity) hadd
    rw [heq] at hmul
    unfold modeCoeff
    simp only [zero_mul, Real.cos_zero, mul_one]
    linarith
  · -- `modeCoeff W s < modeCoeff W 0` ↔ `0 < ∫ W.w φ (1 - cos(s φ))`
    -- Pick `φ₀ ∈ (0, π]` with `0 < |s| * φ₀ ≤ π / 2` so `cos(s φ₀) < 1`
    let φ₀ : ℝ := min Real.pi (Real.pi / (2 * |s|))
    have hφ₀_pos : 0 < φ₀ := lt_min Real.pi_pos (div_pos Real.pi_pos (by positivity))
    have hφ₀_le : φ₀ ≤ Real.pi := min_le_left _ _
    have hsφ₀_pos : 0 < |s| * φ₀ := mul_pos (abs_pos.mpr hs) hφ₀_pos
    have hsφ₀_le : |s| * φ₀ ≤ Real.pi / 2 := by
      calc |s| * φ₀ ≤ |s| * (Real.pi / (2 * |s|)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg s)
        _ = Real.pi / 2 := by field_simp [(abs_pos.mpr hs).ne']
    have hcos_lt : Real.cos (s * φ₀) < 1 := by
      have hcos_abs : Real.cos (s * φ₀) = Real.cos (|s| * φ₀) := by
        rcases le_or_gt 0 s with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, neg_mul, Real.cos_neg]
      rw [hcos_abs]
      have hlt : Real.cos (|s| * φ₀) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hsφ₀_pos.le, by linarith [Real.pi_pos]⟩ hsφ₀_pos
      simpa using hlt
    have hsub : 0 < ∫ φ in (-Real.pi)..Real.pi, W.w φ * (1 - Real.cos (s * φ)) := by
      refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
        (W.cont.mul (continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))).continuousOn
        (fun φ _ => mul_nonneg (W.pos φ).le (sub_nonneg.mpr (Real.cos_le_one _)))
        ⟨φ₀, ⟨by linarith [Real.pi_pos], hφ₀_le⟩, mul_pos (W.pos φ₀) (sub_pos.mpr hcos_lt)⟩
    have h1 : IntervalIntegrable W.w volume (-Real.pi) Real.pi := W.cont.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun φ => W.w φ * Real.cos (s * φ)) volume (-Real.pi) Real.pi :=
      (W.cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have heq : (∫ φ in (-Real.pi)..Real.pi, W.w φ * (1 - Real.cos (s * φ))) =
        (∫ φ in (-Real.pi)..Real.pi, W.w φ) - (∫ φ in (-Real.pi)..Real.pi, W.w φ * Real.cos (s * φ)) := by
      rw [← intervalIntegral.integral_sub h1 h2]; congr 1; ext φ; ring
    have hmul : 0 < (1 / (2 * Real.pi)) * (∫ φ in (-Real.pi)..Real.pi, W.w φ * (1 - Real.cos (s * φ))) :=
      mul_pos (by positivity) hsub
    rw [heq] at hmul
    unfold modeCoeff
    simp only [zero_mul, Real.cos_zero, mul_one]
    linarith

theorem modeCoeff_continuous (W : PlaquetteWeight) : Continuous (modeCoeff W) := by
  have hF : (fun s : ℝ => (modeCoeff W s : ℂ)) = 𝓕 (fun t : ℝ => (baseDensity W t : ℂ)) := by
    ext s; exact (fourier_baseDensity W s).symm
  have hcontC : Continuous (fun s : ℝ => (modeCoeff W s : ℂ)) := by
    rw [hF]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ ((baseDensity_integrable W).ofReal)
  exact Complex.continuous_re.comp hcontC

/-- Summability of `n ↦ (modeCoeff W (n - u)) ^ M` for every `M ≥ 2` and `u : ℝ`. -/
theorem summable_modeCoeff_pow_shift (W : PlaquetteWeight) {M : ℕ} (hM : 2 ≤ M) (u : ℝ) :
    Summable (fun n : ℤ => (modeCoeff W ((n : ℝ) - u)) ^ M) := by
  have hsq : Summable (fun n : ℤ => (modeCoeff W ((n : ℝ) - u)) ^ 2) :=
    (hasSum_modeCoeff_sq_shift W u).summable
  have hZ0 : 0 ≤ modeCoeff W 0 := (modeCoeff_zero_pos W).le
  refine Summable.of_norm_bounded (g := fun n : ℤ =>
      (modeCoeff W 0) ^ (M - 2) * (modeCoeff W ((n : ℝ) - u)) ^ 2)
    (hsq.mul_left _) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hsplit : |modeCoeff W ((n : ℝ) - u)| ^ M =
      |modeCoeff W ((n : ℝ) - u)| ^ (M - 2) * |modeCoeff W ((n : ℝ) - u)| ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, sq_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_modeCoeff_le_zero W _) _) (sq_nonneg _)

/-- `L²(ℝ)` integrability of `modeCoeff W` (proved directly from `AddCircle` Parseval + Tonelli). -/
theorem integrable_modeCoeff_sq (W : PlaquetteWeight) :
    Integrable (fun s : ℝ => (modeCoeff W s) ^ 2) volume := by
  have hcont : Continuous (fun s : ℝ => (modeCoeff W s) ^ 2) :=
    (modeCoeff_continuous W).pow 2
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun s => sq_nonneg _)]
  -- Partition `ℝ = ⋃_{n : ℤ} Ioc (n - 1) n`
  let S : ℤ → Set ℝ := fun n => Set.Ioc ((n : ℝ) - 1) (n : ℝ)
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro n m hnm
    change Disjoint (S n) (S m)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1 with ⟨hx1l, hx1r⟩
    rcases hx2 with ⟨hx2l, hx2r⟩
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have : (n : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    · have : (m : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hgt
      linarith
  have hunion : (⋃ n : ℤ, S n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_Ioc]
    refine ⟨⌈x⌉, ?_, Int.le_ceil x⟩
    have := Int.ceil_lt_add_one x
    linarith
  have hmeas : ∀ n : ℤ, MeasurableSet (S n) := fun _ => measurableSet_Ioc
  rw [← setLIntegral_univ, ← hunion, lintegral_iUnion hmeas hdisj]
  -- Change variable `s = n - u` on each `S n`
  let C : ℝ := (1 / (2 * Real.pi)) * ∫ φ in (-Real.pi)..Real.pi, (W.w φ) ^ 2
  have hC_nonneg : 0 ≤ C := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => sq_nonneg _)
  have hshift : ∀ n : ℤ,
      ∫⁻ s in S n, ENNReal.ofReal ((modeCoeff W s) ^ 2) =
        ∫⁻ u in Set.Ico (0 : ℝ) 1, ENNReal.ofReal ((modeCoeff W ((n : ℝ) - u)) ^ 2) := by
    intro n
    have hmp : MeasurePreserving (fun u : ℝ => (n : ℝ) - u) volume volume :=
      Measure.measurePreserving_sub_left volume (n : ℝ)
    have hpre : (fun u : ℝ => (n : ℝ) - u) ⁻¹' S n = Set.Ico (0 : ℝ) 1 := by
      ext u; simp only [Set.mem_preimage, S, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [← hpre]
    exact (hmp.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subLeft (n : ℝ)).measurableEmbedding
      (fun s => ENNReal.ofReal ((modeCoeff W s) ^ 2)) (S n)).symm
  simp_rw [hshift]
  have htsum_swap :
      (∑' n : ℤ, ∫⁻ u in Set.Ico (0 : ℝ) 1, ENNReal.ofReal ((modeCoeff W ((n : ℝ) - u)) ^ 2)) =
        ∫⁻ u in Set.Ico (0 : ℝ) 1, ∑' n : ℤ, ENNReal.ofReal ((modeCoeff W ((n : ℝ) - u)) ^ 2) := by
    symm
    exact lintegral_tsum fun n : ℤ =>
      ((ENNReal.continuous_ofReal.comp ((modeCoeff_continuous W).comp
        (continuous_const.sub continuous_id) |>.pow 2)).measurable).aemeasurable
  rw [htsum_swap]
  have htsum_eq : ∀ u : ℝ,
      ∑' n : ℤ, ENNReal.ofReal ((modeCoeff W ((n : ℝ) - u)) ^ 2) = ENNReal.ofReal C := by
    intro u
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hasSum_modeCoeff_sq_shift W u).summable,
      (hasSum_modeCoeff_sq_shift W u).tsum_eq]
  simp_rw [htsum_eq]
  rw [setLIntegral_const, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one]
  exact ENNReal.ofReal_lt_top

/-- `L¹(ℝ)` integrability of `s ↦ (modeCoeff W s) ^ M` for every `M ≥ 2`. -/
theorem integrable_modeCoeff_pow (W : PlaquetteWeight) {M : ℕ} (hM : 2 ≤ M) :
    Integrable (fun s : ℝ => (modeCoeff W s) ^ M) volume := by
  have hZ0 : 0 ≤ modeCoeff W 0 := (modeCoeff_zero_pos W).le
  refine ((integrable_modeCoeff_sq W).const_mul ((modeCoeff W 0) ^ (M - 2))).mono'
    ((modeCoeff_continuous W).pow M).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hsplit : |modeCoeff W s| ^ M = |modeCoeff W s| ^ (M - 2) * |modeCoeff W s| ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, sq_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_modeCoeff_le_zero W s) _) (sq_nonneg _)

/-- **Exact complex Fourier inversion for `rho W M y` (`M ≥ 2`):**
`(rho W M y : ℂ) = ∫ s : ℝ, (modeCoeff W s)^M * exp(2 π i s y)`. -/
theorem rho_eq_fourier_integral_complex (W : PlaquetteWeight) {M : ℕ} (hM : 2 ≤ M) (y : ℝ) :
    (rho W M y : ℂ) =
      ∫ s : ℝ, ((modeCoeff W s : ℂ)) ^ M * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (y : ℂ)) := by
  have hcont : Continuous (fun t : ℝ => (rho W M t : ℂ)) :=
    Complex.continuous_ofReal.comp (rho_continuous W hM)
  have hint : Integrable (fun t : ℝ => (rho W M t : ℂ)) volume :=
    (rho_integrable W M).ofReal
  have hf_eq : 𝓕 (fun t : ℝ => (rho W M t : ℂ)) = fun s : ℝ => ((modeCoeff W s : ℂ)) ^ M := by
    ext s; exact fourier_rho W (by omega) s
  have h'int : Integrable (𝓕 (fun t : ℝ => (rho W M t : ℂ))) volume := by
    rw [hf_eq]
    have hpow : (fun s : ℝ => ((modeCoeff W s : ℂ)) ^ M) =
        fun s : ℝ => (((modeCoeff W s) ^ M : ℝ) : ℂ) := by ext s; push_cast; rfl
    rw [hpow]
    exact (integrable_modeCoeff_pow W hM).ofReal
  have hinv := congr_fun (hcont.fourierInv_fourier_eq hint h'int) y
  rw [← hinv, fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, hf_eq]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 1; congr 1; push_cast; ring

/-- **Exact real Fourier inversion for `rho W M y` (`M ≥ 2`):**
`rho W M y = ∫ s : ℝ, (modeCoeff W s)^M * cos(2 π s y)`. -/
theorem rho_eq_fourier_integral (W : PlaquetteWeight) {M : ℕ} (hM : 2 ≤ M) (y : ℝ) :
    rho W M y = ∫ s : ℝ, (modeCoeff W s) ^ M * Real.cos (2 * Real.pi * s * y) := by
  have hC := rho_eq_fourier_integral_complex W hM y
  have hre := congr_arg Complex.re hC
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have hintC : Integrable (fun s : ℝ =>
      ((modeCoeff W s : ℂ)) ^ M * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (y : ℂ))) volume := by
    refine ((integrable_modeCoeff_pow W hM).norm).mono'
      ((((Complex.continuous_ofReal.comp (modeCoeff_continuous W)).pow M).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real]
    have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (y : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hunit, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  change Complex.reCLM (∫ s : ℝ, ((modeCoeff W s : ℂ)) ^ M *
      Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (y : ℂ))) = _
  rw [← Complex.reCLM.integral_comp_comm hintC]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only [Complex.reCLM_apply]
  have hpow : ((modeCoeff W s : ℂ)) ^ M = (((modeCoeff W s) ^ M : ℝ) : ℂ) := by push_cast; rfl
  have hexp : 2 * Real.pi * Complex.I * (s : ℂ) * (y : ℂ) = ((2 * Real.pi * s * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hpow, hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-! ### Exponential Conditional Weight Form & Support Uniqueness -/

/-- A conditional weight `wt : ℤ → ℂ` on the coset `C_φ` has exponential form with complex angle `g'`
if `wt n = C · ρ_{M1}(k_n) · exp(i g' k_n)` for some nonzero `k`-independent constant `C ∈ ℂˣ`. -/
def HasExpConditionalForm (W : PlaquetteWeight) (M1 : ℕ) (φ : ℝ) (wt : ℤ → ℂ) (g' : ℂ) : Prop :=
  ∃ C : ℂ, C ≠ 0 ∧ ∀ n : ℤ,
    wt n = C * (rho W M1 (cosetCharge φ n) : ℂ) * Complex.exp (Complex.I * g' * (cosetCharge φ n : ℂ))

/-- Real-angle specialization of `HasExpConditionalForm`. -/
def HasRealExpConditionalForm (W : PlaquetteWeight) (M1 : ℕ) (φ : ℝ) (wt : ℤ → ℂ) (g' : ℝ) : Prop :=
  HasExpConditionalForm W M1 φ wt (g' : ℂ)

/-- Whenever the window support `S_{M1}(φ)` contains two consecutive coset points `n` and `n + 1`,
the angle `g'` in `HasExpConditionalForm` is uniquely determined modulo `2 π` (`exp(i g₁) = exp(i g₂)`). -/
theorem expConditionalForm_unique_of_adjacent_support {W : PlaquetteWeight} {M1 : ℕ} {φ : ℝ}
    {wt : ℤ → ℂ} {g1 g2 : ℂ}
    (h1 : HasExpConditionalForm W M1 φ wt g1) (h2 : HasExpConditionalForm W M1 φ wt g2)
    (n : ℤ) (hn0 : 0 < rho W M1 (cosetCharge φ n)) (hn1 : 0 < rho W M1 (cosetCharge φ (n + 1))) :
    Complex.exp (Complex.I * g1) = Complex.exp (Complex.I * g2) := by
  obtain ⟨C1, hC1, hw1⟩ := h1
  obtain ⟨C2, hC2, hw2⟩ := h2
  have eq0 : C1 * Complex.exp (Complex.I * g1 * (cosetCharge φ n : ℂ)) =
      C2 * Complex.exp (Complex.I * g2 * (cosetCharge φ n : ℂ)) := by
    have h := (hw1 n).symm.trans (hw2 n)
    have hr : (rho W M1 (cosetCharge φ n) : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have h' : (rho W M1 (cosetCharge φ n) : ℂ) *
        (C1 * Complex.exp (Complex.I * g1 * (cosetCharge φ n : ℂ))) =
        (rho W M1 (cosetCharge φ n) : ℂ) *
        (C2 * Complex.exp (Complex.I * g2 * (cosetCharge φ n : ℂ))) := by linear_combination h
    exact mul_left_cancel₀ hr h'
  have eq1 : C1 * Complex.exp (Complex.I * g1 * (cosetCharge φ (n + 1) : ℂ)) =
      C2 * Complex.exp (Complex.I * g2 * (cosetCharge φ (n + 1) : ℂ)) := by
    have h := (hw1 (n + 1)).symm.trans (hw2 (n + 1))
    have hr : (rho W M1 (cosetCharge φ (n + 1)) : ℂ) ≠ 0 := by exact_mod_cast hn1.ne'
    have h' : (rho W M1 (cosetCharge φ (n + 1)) : ℂ) *
        (C1 * Complex.exp (Complex.I * g1 * (cosetCharge φ (n + 1) : ℂ))) =
        (rho W M1 (cosetCharge φ (n + 1)) : ℂ) *
        (C2 * Complex.exp (Complex.I * g2 * (cosetCharge φ (n + 1) : ℂ))) := by linear_combination h
    exact mul_left_cancel₀ hr h'
  have hstep : ∀ g : ℂ,
      Complex.exp (Complex.I * g * (cosetCharge φ (n + 1) : ℂ)) =
        Complex.exp (Complex.I * g * (cosetCharge φ n : ℂ)) * Complex.exp (Complex.I * g) := by
    intro g
    rw [← Complex.exp_add]; congr 1
    unfold cosetCharge; push_cast; ring
  rw [hstep g1, hstep g2, ← mul_assoc, ← mul_assoc, eq0] at eq1
  have hne : C2 * Complex.exp (Complex.I * g2 * (cosetCharge φ n : ℂ)) ≠ 0 :=
    mul_ne_zero hC2 (Complex.exp_ne_zero _)
  exact mul_left_cancel₀ hne eq1

/-- For real angles `g1, g2`, adjacent support implies `g1 - g2 ∈ 2 π ℤ`. -/
theorem realExpConditionalForm_unique_mod_two_pi {W : PlaquetteWeight} {M1 : ℕ} {φ : ℝ}
    {wt : ℤ → ℂ} {g1 g2 : ℝ}
    (h1 : HasRealExpConditionalForm W M1 φ wt g1) (h2 : HasRealExpConditionalForm W M1 φ wt g2)
    (n : ℤ) (hn0 : 0 < rho W M1 (cosetCharge φ n)) (hn1 : 0 < rho W M1 (cosetCharge φ (n + 1))) :
    ∃ m : ℤ, g1 - g2 = 2 * Real.pi * (m : ℝ) := by
  have hexp := expConditionalForm_unique_of_adjacent_support h1 h2 n hn0 hn1
  have hmul : Complex.exp (((g1 - g2 : ℝ) : ℂ) * Complex.I) = 1 := by
    have hsub : ((g1 - g2 : ℝ) : ℂ) * Complex.I = Complex.I * (g1 : ℂ) - Complex.I * (g2 : ℂ) := by
      push_cast; ring
    rw [hsub, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at hmul
  obtain ⟨m, hm⟩ := hmul
  refine ⟨m, ?_⟩
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hm' : ((g1 - g2 : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    calc ((g1 - g2 : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      _ = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  exact_mod_cast mul_right_cancel₀ hI hm'

/-- Two adjacent support points exist whenever `M1 ≥ 3` (for any `φ ∈ (-π, π]`), or `M1 = 2` with
`φ ∈ (-π, π] \ {0}`. -/
theorem exists_adjacent_support (W : PlaquetteWeight) {M1 : ℕ} {φ : ℝ}
    (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi)
    (hcase : 3 ≤ M1 ∨ (M1 = 2 ∧ φ ≠ 0)) :
    ∃ n : ℤ, 0 < rho W M1 (cosetCharge φ n) ∧ 0 < rho W M1 (cosetCharge φ (n + 1)) := by
  have hα_lo : -1 / 2 < φ / (2 * Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hα_hi : φ / (2 * Real.pi) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rcases hcase with hM3 | ⟨rfl, hφ0⟩
  · -- `M1 ≥ 3`: pick `n = -1` if `φ ≥ 0` (points `-1 + α, α ∈ (-3/2, 3/2)`) else `n = 0` (`α, 1 + α`)
    rcases le_or_gt 0 φ with hφpos | hφneg
    · have hα_nonneg : 0 ≤ φ / (2 * Real.pi) := div_nonneg hφpos (by positivity)
      refine ⟨-1, rho_pos_of_abs_lt W (by omega) ?_, rho_pos_of_abs_lt W (by omega) ?_⟩
      · unfold cosetCharge; push_cast
        rw [abs_lt]; constructor <;> linarith [show (3 : ℝ) ≤ (M1 : ℝ) by exact_mod_cast hM3]
      · unfold cosetCharge; push_cast
        rw [abs_lt]; constructor <;> linarith [show (3 : ℝ) ≤ (M1 : ℝ) by exact_mod_cast hM3]
    · have hα_neg : φ / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos hφneg (by positivity)
      refine ⟨0, rho_pos_of_abs_lt W (by omega) ?_, rho_pos_of_abs_lt W (by omega) ?_⟩
      · unfold cosetCharge; push_cast
        rw [abs_lt]; constructor <;> linarith [show (3 : ℝ) ≤ (M1 : ℝ) by exact_mod_cast hM3]
      · unfold cosetCharge; push_cast
        rw [abs_lt]; constructor <;> linarith [show (3 : ℝ) ≤ (M1 : ℝ) by exact_mod_cast hM3]
  · -- `M1 = 2` and `φ ≠ 0`
    rcases lt_or_gt_of_ne hφ0 with hneg | hpos
    · have hα_neg : φ / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      refine ⟨0, rho_pos_of_abs_lt W (by omega) ?_, rho_pos_of_abs_lt W (by omega) ?_⟩
      · unfold cosetCharge; push_cast; norm_num; rw [abs_lt]; constructor <;> linarith
      · unfold cosetCharge; push_cast; norm_num; rw [abs_lt]; constructor <;> linarith
    · have hα_pos : 0 < φ / (2 * Real.pi) := div_pos hpos (by positivity)
      refine ⟨-1, rho_pos_of_abs_lt W (by omega) ?_, rho_pos_of_abs_lt W (by omega) ?_⟩
      · unfold cosetCharge; push_cast; norm_num; rw [abs_lt]; constructor <;> linarith
      · unfold cosetCharge; push_cast; norm_num; rw [abs_lt]; constructor <;> linarith

/-- Three consecutive support points exist whenever `M1 ≥ 4` (for any `φ ∈ (-π, π]`), or `M1 = 3`
with `φ ∈ (-π, π)`. -/
theorem exists_three_consecutive_support (W : PlaquetteWeight) {M1 : ℕ} {φ : ℝ}
    (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi)
    (hcase : 4 ≤ M1 ∨ (M1 = 3 ∧ φ < Real.pi)) :
    ∃ n : ℤ,
      0 < rho W M1 (cosetCharge φ n) ∧
      0 < rho W M1 (cosetCharge φ (n + 1)) ∧
      0 < rho W M1 (cosetCharge φ (n + 2)) := by
  have hα_lo : -1 / 2 < φ / (2 * Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hα_hi : φ / (2 * Real.pi) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rcases hcase with hM4 | ⟨rfl, hφlt⟩
  · have hM4R : (4 : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hM4
    refine ⟨-1, rho_pos_of_abs_lt W (by omega) ?_, rho_pos_of_abs_lt W (by omega) ?_,
      rho_pos_of_abs_lt W (by omega) ?_⟩
    · unfold cosetCharge; push_cast; rw [abs_lt]; constructor <;> linarith
    · unfold cosetCharge; push_cast; rw [abs_lt]; constructor <;> linarith
    · unfold cosetCharge; push_cast; rw [abs_lt]; constructor <;> linarith
  · have hα_lt : φ / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    refine ⟨-1, rho_pos_of_abs_lt W (by omega) ?_, rho_pos_of_abs_lt W (by omega) ?_,
      rho_pos_of_abs_lt W (by omega) ?_⟩
    · unfold cosetCharge; push_cast; rw [abs_lt]; constructor <;> linarith
    · unfold cosetCharge; push_cast; rw [abs_lt]; constructor <;> linarith
    · unfold cosetCharge; push_cast; rw [abs_lt]; constructor <;> linarith

/-- When `M1 = 1` (single-point support `n = 0` for `φ ∈ (-π, π]`), given any existing
`HasExpConditionalForm W 1 φ wt g0`, the angle `g'` is completely undetermined: ANY `g' : ℂ` fits. -/
theorem expConditionalForm_nonunique_single_support (W : PlaquetteWeight) {φ : ℝ}
    (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) {wt : ℤ → ℂ} {g0 : ℂ}
    (h0 : HasExpConditionalForm W 1 φ wt g0) (g' : ℂ) :
    HasExpConditionalForm W 1 φ wt g' := by
  obtain ⟨C0, hC0, hw0⟩ := h0
  refine ⟨C0 * Complex.exp (Complex.I * (g0 - g') * (cosetCharge φ 0 : ℂ)),
    mul_ne_zero hC0 (Complex.exp_ne_zero _), fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    rw [hw0 0]
    have hexp : Complex.exp (Complex.I * (g0 - g') * (cosetCharge φ 0 : ℂ)) *
        Complex.exp (Complex.I * g' * (cosetCharge φ 0 : ℂ)) =
        Complex.exp (Complex.I * g0 * (cosetCharge φ 0 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc C0 * (rho W 1 (cosetCharge φ 0) : ℂ) * Complex.exp (Complex.I * g0 * (cosetCharge φ 0 : ℂ))
        = C0 * (rho W 1 (cosetCharge φ 0) : ℂ) *
            (Complex.exp (Complex.I * (g0 - g') * (cosetCharge φ 0 : ℂ)) *
              Complex.exp (Complex.I * g' * (cosetCharge φ 0 : ℂ))) := by rw [hexp]
      _ = _ := by ring
  · have hα_lo : -1 / 2 < φ / (2 * Real.pi) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hα_hi : φ / (2 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hzero : rho W 1 (cosetCharge φ n) = 0 := by
      apply baseDensity_eq_zero_of_not_mem
      rintro ⟨a, b⟩
      unfold cosetCharge at a b
      have h1 : (-1 : ℤ) < n := by
        by_contra h; push Not at h
        have : (n : ℝ) ≤ -1 := by exact_mod_cast h
        linarith
      have h2 : n < (1 : ℤ) := by
        by_contra h; push Not at h
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
        linarith
      exact hn (by omega)
    rw [hw0 n, hzero, Complex.ofReal_zero]; simp

/-! ## Section 2: Part (1) — Unrestricted Sum Over `Q ∈ ℤ` at Finite Volume `(M1, M2)` -/

/-- Factorized joint conditional weight of `(k_n, Q - k_n)` given interface holonomy `φ`. -/
def jointWeight (W : PlaquetteWeight) (M1 M2 : ℕ) (φ : ℝ) (n Q : ℤ) : ℝ :=
  rho W M1 (cosetCharge φ n) * rho W M2 (extCosetCharge φ Q n)

/-- Exterior coset partition factor
`F_{M2}(g, φ) = ∑'_{m : ℤ} exp(i g (m - φ / (2 π))) · ρ_{M2}(m - φ / (2 π))`. -/
def extFactor (W : PlaquetteWeight) (M2 : ℕ) (g φ : ℝ) : ℂ :=
  ∑' m : ℤ,
    Complex.exp (Complex.I * (g : ℂ) * (((m : ℝ) - φ / (2 * Real.pi) : ℝ) : ℂ)) *
      (rho W M2 ((m : ℝ) - φ / (2 * Real.pi)) : ℂ)

/-- Unrestricted finite-volume conditional weight of window charge `k_n ∈ C_φ` at angle `g`. -/
def condWeightUnrestricted (W : PlaquetteWeight) (M1 M2 : ℕ) (g φ : ℝ) (n : ℤ) : ℂ :=
  ∑' Q : ℤ, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (jointWeight W M1 M2 φ n Q : ℂ)

/-- Normalized unrestricted finite-volume conditional weight of `k_n ∈ C_φ`. -/
def normCondUnrestricted (W : PlaquetteWeight) (M1 M2 : ℕ) (g φ : ℝ) (n : ℤ) : ℂ :=
  condWeightUnrestricted W M1 M2 g φ n / ∑' n' : ℤ, condWeightUnrestricted W M1 M2 g φ n'

/-- Finite support of `m ↦ rho W M (m + c)` for every `M ≥ 1` and `c : ℝ`. -/
lemma finite_support_rho_shift (W : PlaquetteWeight) {M : ℕ} (hM : 1 ≤ M) (c : ℝ) :
    (Function.support fun m : ℤ => rho W M ((m : ℝ) + c)).Finite := by
  let R : ℤ := ⌈(M : ℝ) / 2 + |c|⌉ + 1
  refine (Set.finite_Icc (-R) R).subset fun m hm => ?_
  simp only [Function.mem_support] at hm
  simp only [Set.mem_Icc]
  have hle : |(m : ℝ) + c| ≤ (M : ℝ) / 2 := by
    by_contra hgt; push Not at hgt
    exact hm (rho_eq_zero_of_abs_gt W hM hgt)
  have hmabs : |(m : ℝ)| ≤ (M : ℝ) / 2 + |c| := by
    have := abs_sub_abs_le_abs_add (m : ℝ) c
    have htri : |(m : ℝ)| ≤ |(m : ℝ) + c| + |c| := by
      have hsub := abs_add_le ((m : ℝ) + c) (-c)
      simpa using hsub
    linarith
  have hR : (M : ℝ) / 2 + |c| ≤ (R : ℝ) := by
    dsimp only [R]; push_cast; linarith [Int.le_ceil ((M : ℝ) / 2 + |c|)]
  have habs_le : |(m : ℝ)| ≤ (R : ℝ) := le_trans hmabs hR
  have ⟨h1, h2⟩ := abs_le.mp habs_le
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma summable_extFactor (W : PlaquetteWeight) {M2 : ℕ} (hM2 : 1 ≤ M2) (g φ : ℝ) :
    Summable fun m : ℤ =>
      Complex.exp (Complex.I * (g : ℂ) * (((m : ℝ) - φ / (2 * Real.pi) : ℝ) : ℂ)) *
        (rho W M2 ((m : ℝ) - φ / (2 * Real.pi)) : ℂ) := by
  refine summable_of_ne_finset_zero (s := (finite_support_rho_shift W hM2 (-(φ / (2 * Real.pi)))).toFinset)
    fun m hm => ?_
  simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm
  have heq : (m : ℝ) - φ / (2 * Real.pi) = (m : ℝ) + -(φ / (2 * Real.pi)) := by ring
  rw [heq, hm, Complex.ofReal_zero, mul_zero]

lemma summable_condWeightUnrestricted_Q (W : PlaquetteWeight) {M2 : ℕ} (hM2 : 1 ≤ M2)
    (M1 : ℕ) (g φ : ℝ) (n : ℤ) :
    Summable fun Q : ℤ =>
      Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (jointWeight W M1 M2 φ n Q : ℂ) := by
  refine summable_of_ne_finset_zero
    (s := (finite_support_rho_shift W hM2 (-cosetCharge φ n)).toFinset) fun Q hQ => ?_
  simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hQ
  unfold jointWeight extCosetCharge
  have heq : (Q : ℝ) - cosetCharge φ n = (Q : ℝ) + -cosetCharge φ n := by ring
  rw [heq, hQ, mul_zero, Complex.ofReal_zero, mul_zero]

/-- **Part (1) exact factorization theorem:** at every finite `(M1, M2)` (`M2 ≥ 1`) and every
`g, φ : ℝ`, `n : ℤ`,
`condWeightUnrestricted W M1 M2 g φ n = extFactor W M2 g φ * ρ_{M1}(k_n) * exp(i g k_n)`.
Thus whenever `extFactor W M2 g φ ≠ 0`, `g' = g` identically (independent of `M2, φ, W`). -/
theorem condWeightUnrestricted_eq (W : PlaquetteWeight) (M1 : ℕ) {M2 : ℕ} (_hM2 : 1 ≤ M2)
    (g φ : ℝ) (n : ℤ) :
    condWeightUnrestricted W M1 M2 g φ n =
      extFactor W M2 g φ * (rho W M1 (cosetCharge φ n) : ℂ) *
        Complex.exp (Complex.I * (g : ℂ) * (cosetCharge φ n : ℂ)) := by
  unfold condWeightUnrestricted extFactor jointWeight
  rw [← Equiv.tsum_eq (Equiv.addRight n)]
  have hrew : ∀ m : ℤ,
      Complex.exp (Complex.I * (g : ℂ) * ((m + n : ℤ) : ℂ)) *
          ((rho W M1 (cosetCharge φ n) * rho W M2 (extCosetCharge φ (m + n) n) : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (g : ℂ) * (((m : ℝ) - φ / (2 * Real.pi) : ℝ) : ℂ)) *
          (rho W M2 ((m : ℝ) - φ / (2 * Real.pi)) : ℂ)) *
          ((rho W M1 (cosetCharge φ n) : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (cosetCharge φ n : ℂ))) := by
    intro m
    have hext : extCosetCharge φ (m + n) n = (m : ℝ) - φ / (2 * Real.pi) := by
      unfold extCosetCharge cosetCharge; push_cast; ring
    have hexp : Complex.exp (Complex.I * (g : ℂ) * ((m + n : ℤ) : ℂ)) =
        Complex.exp (Complex.I * (g : ℂ) * (((m : ℝ) - φ / (2 * Real.pi) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (g : ℂ) * (cosetCharge φ n : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      unfold cosetCharge; push_cast; ring
    rw [hext, hexp, Complex.ofReal_mul]; ring
  change ∑' m : ℤ,
      Complex.exp (Complex.I * (g : ℂ) * ((m + n : ℤ) : ℂ)) *
        ((rho W M1 (cosetCharge φ n) * rho W M2 (extCosetCharge φ (m + n) n) : ℝ) : ℂ) = _
  rw [tsum_congr hrew, tsum_mul_right]
  ring

theorem part1_hasRealExpConditionalForm (W : PlaquetteWeight) (M1 : ℕ) {M2 : ℕ} (hM2 : 1 ≤ M2)
    (g φ : ℝ) (hF : extFactor W M2 g φ ≠ 0) :
    HasRealExpConditionalForm W M1 φ (condWeightUnrestricted W M1 M2 g φ) g :=
  ⟨extFactor W M2 g φ, hF, fun n => condWeightUnrestricted_eq W M1 hM2 g φ n⟩

/-- Exact normalization denominator of Part (1) (for `M1 ≥ 1, M2 ≥ 1`):
`∑'_n W^{(1)}(n) = extFactor W M2 g φ * extFactor W M1 g (-φ)`. -/
theorem tsum_condWeightUnrestricted (W : PlaquetteWeight) {M1 M2 : ℕ} (_hM1 : 1 ≤ M1) (hM2 : 1 ≤ M2)
    (g φ : ℝ) :
    (∑' n : ℤ, condWeightUnrestricted W M1 M2 g φ n) =
      extFactor W M2 g φ * extFactor W M1 g (-φ) := by
  have hrew : ∀ n : ℤ,
      condWeightUnrestricted W M1 M2 g φ n =
        extFactor W M2 g φ *
          ((rho W M1 (cosetCharge φ n) : ℂ) *
            Complex.exp (Complex.I * (g : ℂ) * (cosetCharge φ n : ℂ))) := fun n => by
    rw [condWeightUnrestricted_eq W M1 hM2 g φ n]; ring
  rw [tsum_congr hrew, tsum_mul_left]
  congr 1
  unfold extFactor cosetCharge
  refine tsum_congr fun n => ?_
  have h1 : (n : ℝ) - -φ / (2 * Real.pi) = (n : ℝ) + φ / (2 * Real.pi) := by ring
  rw [h1]; ring

/-- For `M1 ≥ 1, M2 ≥ 1` and `extFactor W M2 g φ ≠ 0`, the normalized conditional weight cancels
`extFactor W M2 g φ` (as a totalized-division identity, and as a bona fide ratio whenever
`extFactor W M1 g (-φ) ≠ 0`). -/
theorem normCondUnrestricted_eq (W : PlaquetteWeight) {M1 M2 : ℕ} (hM1 : 1 ≤ M1) (hM2 : 1 ≤ M2)
    (g φ : ℝ) (hF2 : extFactor W M2 g φ ≠ 0) (n : ℤ) :
    normCondUnrestricted W M1 M2 g φ n =
      (rho W M1 (cosetCharge φ n) : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (cosetCharge φ n : ℂ)) /
        extFactor W M1 g (-φ) := by
  unfold normCondUnrestricted
  rw [condWeightUnrestricted_eq W M1 hM2 g φ n, tsum_condWeightUnrestricted W hM1 hM2 g φ,
    mul_assoc, mul_div_mul_left _ _ hF2]

/-- **Exact Poisson summation dual representation of `extFactor W M2 g φ` (`M2 ≥ 2`):**
`extFactor W M2 g φ = ∑'_{n : ℤ} (modeCoeff W (n - g / (2 π)))^{M2} * exp(-i n φ)`. -/
theorem extFactor_eq_dual_tsum (W : PlaquetteWeight) {M2 : ℕ} (hM2 : 2 ≤ M2) (g φ : ℝ) :
    extFactor W M2 g φ =
      ∑' n : ℤ, ((modeCoeff W ((n : ℝ) - g / (2 * Real.pi)) : ℂ)) ^ M2 *
        Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) := by
  let fC : C(ℝ, ℂ) :=
    ⟨fun t => Complex.exp (Complex.I * (g : ℂ) * (t : ℂ)) * (rho W M2 t : ℂ),
      (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp (rho_continuous W hM2))⟩
  have hf_fourier : ∀ n : ℤ,
      𝓕 (fC : ℝ → ℂ) (n : ℝ) = ((modeCoeff W ((n : ℝ) - g / (2 * Real.pi)) : ℂ)) ^ M2 := by
    intro n
    rw [Real.fourier_real_eq_integral_exp_smul, ← fourier_rho W (by omega) ((n : ℝ) - g / (2 * Real.pi)),
      Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext t
    dsimp only [fC, ContinuousMap.coe_mk]
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp [hpi]; ring
  have h_norm : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ => ‖(fC.comp (ContinuousMap.addRight (n : ℝ))).restrict K‖ := by
    intro K
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let B : ℤ := ⌈(M2 : ℝ) / 2 + R⌉ + 1
    refine summable_of_ne_finset_zero (s := Finset.Icc (-B) B) fun n hn => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rw [norm_eq_zero]
    ext ⟨x, hx⟩
    have hx_abs : |x| ≤ R := by
      have := hR hx
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hn_abs : (M2 : ℝ) / 2 + R < |(n : ℝ)| := by
      have hB : (M2 : ℝ) / 2 + R < (B : ℝ) := by
        dsimp only [B]; push_cast; linarith [Int.le_ceil ((M2 : ℝ) / 2 + R)]
      rcases hn with h1 | h2
      · have hle : (n : ℝ) ≤ -(B : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt h1
        have : (B : ℝ) + 1 ≤ |(n : ℝ)| := le_trans (by linarith) (neg_le_abs _)
        linarith
      · have hge : (B : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h2
        have : (B : ℝ) + 1 ≤ |(n : ℝ)| := le_trans hge (le_abs_self _)
        linarith
    have hgt : (M2 : ℝ) / 2 < |x + (n : ℝ)| := by
      have htri : |(n : ℝ)| ≤ |x + (n : ℝ)| + |x| := by
        have := abs_add_le (x + (n : ℝ)) (-x)
        simpa using this
      linarith
    simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addRight,
      ContinuousMap.zero_apply, fC, ContinuousMap.coe_mk]
    rw [rho_eq_zero_of_abs_gt W (by omega) hgt, Complex.ofReal_zero, mul_zero]
  have h_sum : Summable fun n : ℤ => 𝓕 (fC : ℝ → ℂ) (n : ℝ) := by
    simp_rw [hf_fourier]
    have hreal : Summable fun n : ℤ => (((modeCoeff W ((n : ℝ) - g / (2 * Real.pi))) ^ M2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.summable (summable_modeCoeff_pow_shift W hM2 (g / (2 * Real.pi)))
    exact hreal.congr fun n => by push_cast; rfl
  have hP := Real.tsum_eq_tsum_fourier (f := fC) h_norm h_sum (-(φ / (2 * Real.pi)))
  unfold extFactor
  have hlhs : ∀ m : ℤ,
      Complex.exp (Complex.I * (g : ℂ) * (((m : ℝ) - φ / (2 * Real.pi) : ℝ) : ℂ)) *
          (rho W M2 ((m : ℝ) - φ / (2 * Real.pi)) : ℂ) =
        fC (-(φ / (2 * Real.pi)) + (m : ℝ)) := by
    intro m
    dsimp only [fC, ContinuousMap.coe_mk]
    have h1 : (m : ℝ) - φ / (2 * Real.pi) = -(φ / (2 * Real.pi)) + (m : ℝ) := by ring
    rw [h1]
  rw [tsum_congr hlhs, hP]
  refine tsum_congr fun n => ?_
  rw [hf_fourier n]
  congr 1
  have hf1 : fourier n ((-(φ / (2 * Real.pi)) : ℝ) : UnitAddCircle) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((-(φ / (2 * Real.pi)) : ℝ) : ℂ) / (1 : ℝ)) :=
    fourier_coe_apply (T := (1 : ℝ))
  rw [hf1]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp [hpi]

/-- **Universal Part (1) failure locus:** for EVERY `PlaquetteWeight W` and EVERY `M2 ≥ 2`,
`extFactor W M2 π π = 0` (hence for every `M1 ≥ 2`, `condWeightUnrestricted W M1 M2 π π n = 0`
identically and NO exponential representation with `C ≠ 0` exists; see `part1_fails_at_pi_pi`). -/
theorem extFactor_pi_pi_eq_zero (W : PlaquetteWeight) {M2 : ℕ} (hM2 : 2 ≤ M2) :
    extFactor W M2 Real.pi Real.pi = 0 := by
  rw [extFactor_eq_dual_tsum W hM2 Real.pi Real.pi]
  let f : ℤ → ℂ := fun n =>
    ((modeCoeff W ((n : ℝ) - Real.pi / (2 * Real.pi)) : ℂ)) ^ M2 *
      Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ))
  have hsum : Summable f := by
    have hbase := (summable_modeCoeff_pow_shift W hM2 (Real.pi / (2 * Real.pi))).norm
    refine Summable.of_norm_bounded (g := fun n : ℤ => ‖(modeCoeff W ((n : ℝ) - Real.pi / (2 * Real.pi))) ^ M2‖)
      hbase fun n => ?_
    dsimp only [f]
    rw [norm_mul, norm_pow, Complex.norm_real]
    have hunit : ‖Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hunit, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hpair : ∀ n : ℤ, f (1 - n) = -f n := by
    intro n
    dsimp only [f]
    have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    rw [hhalf]
    have harg : ((1 - n : ℤ) : ℝ) - 1 / 2 = -((n : ℝ) - 1 / 2) := by push_cast; ring
    rw [harg, modeCoeff_even]
    have hexp : Complex.exp (-Complex.I * ((1 - n : ℤ) : ℂ) * (Real.pi : ℂ)) =
        -Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ)) := by
      have hdiff : -Complex.I * ((1 - n : ℤ) : ℂ) * (Real.pi : ℂ) =
          (-Complex.I * (n : ℂ) * (Real.pi : ℂ)) + (2 * (n : ℂ) - 1) * (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [hdiff, Complex.exp_add]
      have hodd : Complex.exp ((2 * (n : ℂ) - 1) * (Real.pi : ℂ) * Complex.I) = -1 := by
        have h1 : (2 * (n : ℂ) - 1) * (Real.pi : ℂ) * Complex.I =
            (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) - (Real.pi : ℂ) * Complex.I := by ring
        rw [h1, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
        norm_num
      rw [hodd]; ring
    rw [hexp]; ring
  have heq : (∑' n : ℤ, f n) = -(∑' n : ℤ, f n) := by
    calc ∑' n : ℤ, f n = ∑' n : ℤ, f (1 - n) := (Equiv.tsum_eq (Equiv.subLeft (1 : ℤ)) f).symm
      _ = ∑' n : ℤ, -f n := by congr 1; ext n; exact hpair n
      _ = -(∑' n : ℤ, f n) := tsum_neg
  -- From `S = -S`, deduce `S = 0`
  have h2 : (2 : ℂ) * (∑' n : ℤ, f n) = 0 := by linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem part1_fails_at_pi_pi (W : PlaquetteWeight) {M1 M2 : ℕ} (hM1 : 2 ≤ M1) (hM2 : 2 ≤ M2) :
    (∀ n : ℤ, condWeightUnrestricted W M1 M2 Real.pi Real.pi n = 0) ∧
    (¬ ∃ g' : ℂ, HasExpConditionalForm W M1 Real.pi (condWeightUnrestricted W M1 M2 Real.pi Real.pi) g') := by
  have hall : ∀ n : ℤ, condWeightUnrestricted W M1 M2 Real.pi Real.pi n = 0 := fun n => by
    rw [condWeightUnrestricted_eq W M1 (by omega), extFactor_pi_pi_eq_zero W hM2, zero_mul, zero_mul]
  refine ⟨hall, ?_⟩
  rintro ⟨g', C, hC, hw⟩
  have h0 := (hall 0).symm.trans (hw 0)
  have hr : 0 < rho W M1 (cosetCharge Real.pi 0) := by
    apply rho_pos_of_abs_lt W hM1
    unfold cosetCharge
    have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    rw [Int.cast_zero, zero_add, hhalf, abs_of_pos (by norm_num)]
    have : (2 : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hM1
    linarith
  have hne : C * (rho W M1 (cosetCharge Real.pi 0) : ℂ) *
      Complex.exp (Complex.I * g' * (cosetCharge Real.pi 0 : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hC (by exact_mod_cast hr.ne')) (Complex.exp_ne_zero _)
  exact hne h0.symm

/-- Contrast at `M2 = 1`: `extFactor W 1 g φ ≠ 0` for ALL `g : ℝ` and `φ ∈ (-π, π]`,
including `extFactor W 1 π π = i W.w(π) ≠ 0`! -/
theorem extFactor_one_eq (W : PlaquetteWeight) (g : ℝ) {φ : ℝ}
    (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) :
    extFactor W 1 g φ =
      if φ < Real.pi then
        Complex.exp (Complex.I * (g : ℂ) * ((-(φ / (2 * Real.pi)) : ℝ) : ℂ)) * (W.w φ : ℂ)
      else
        Complex.exp (Complex.I * (g : ℂ) * ((1 / 2 : ℝ) : ℂ)) * (W.w Real.pi : ℂ) := by
  have hα_lo : -1 / 2 < φ / (2 * Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hα_hi : φ / (2 * Real.pi) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  unfold extFactor
  split_ifs with hlt
  · have hα_lt : φ / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [tsum_eq_single (0 : ℤ)]
    · simp only [Int.cast_zero, zero_sub, rho, baseDensity]
      rw [ite_eq_left_iff.mpr (by intro h; exact absurd ⟨by linarith, by linarith⟩ h)]
      have harg : 2 * Real.pi * -(φ / (2 * Real.pi)) = -φ := by field_simp [Real.pi_ne_zero]
      rw [harg, W.even]
    · intro m hm
      have hzero : rho W 1 ((m : ℝ) - φ / (2 * Real.pi)) = 0 := by
        apply baseDensity_eq_zero_of_not_mem
        rintro ⟨a, b⟩
        have h1 : (-1 : ℤ) < m := by
          by_contra h; push Not at h
          have : (m : ℝ) ≤ -1 := by exact_mod_cast h
          linarith
        have h2 : m < (1 : ℤ) := by
          by_contra h; push Not at h
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
          linarith
        exact hm (by omega)
      rw [hzero, Complex.ofReal_zero, mul_zero]
  · have hφeq : φ = Real.pi := le_antisymm hφ_hi (not_lt.mp hlt)
    subst hφeq
    have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    rw [tsum_eq_single (1 : ℤ)]
    · simp only [Int.cast_one, hhalf, rho, baseDensity]
      have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hsub, ite_eq_left_iff.mpr (by intro h; exfalso; apply h; norm_num),
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring]
    · intro m hm
      have hzero : rho W 1 ((m : ℝ) - Real.pi / (2 * Real.pi)) = 0 := by
        rw [hhalf]
        apply baseDensity_eq_zero_of_not_mem
        rintro ⟨a, b⟩
        have h1 : (0 : ℤ) < m := by
          by_contra h; push Not at h
          have : (m : ℝ) ≤ 0 := by exact_mod_cast h
          linarith
        have h2 : m < (2 : ℤ) := by
          by_contra h; push Not at h
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
          linarith
        exact hm (by omega)
      rw [hzero, Complex.ofReal_zero, mul_zero]

theorem extFactor_one_ne_zero (W : PlaquetteWeight) (g : ℝ) {φ : ℝ}
    (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) :
    extFactor W 1 g φ ≠ 0 := by
  rw [extFactor_one_eq W g hφ_lo hφ_hi]
  split_ifs
  · exact mul_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (W.pos φ).ne')
  · exact mul_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (W.pos Real.pi).ne')

/-- Universal non-vanishing for even `M2 = 2 * m ≥ 2` at `φ = 0` for ALL `PlaquetteWeight W` and
ALL `g : ℝ`: `(extFactor W (2 * m) g 0).re > 0`. -/
theorem extFactor_even_zero_pos (W : PlaquetteWeight) {m : ℕ} (hm : 1 ≤ m) (g : ℝ) :
    0 < (extFactor W (2 * m) g 0).re ∧ extFactor W (2 * m) g 0 ≠ 0 := by
  have h2m : 2 ≤ 2 * m := by omega
  rw [extFactor_eq_dual_tsum W h2m g 0]
  have hrew : ∀ n : ℤ,
      ((modeCoeff W ((n : ℝ) - g / (2 * Real.pi)) : ℂ)) ^ (2 * m) *
          Complex.exp (-Complex.I * (n : ℂ) * ((0 : ℝ) : ℂ)) =
        (((modeCoeff W ((n : ℝ) - g / (2 * Real.pi))) ^ (2 * m) : ℝ) : ℂ) := by
    intro n; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; push_cast; rfl
  simp_rw [hrew]
  have hsumR := summable_modeCoeff_pow_shift W h2m (g / (2 * Real.pi))
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  -- At least one `n` has `modeCoeff W (n - g / (2π)) ≠ 0`, since `∑ (modeCoeff ...)^2 > 0`
  have hsq := hasSum_modeCoeff_sq_shift W (g / (2 * Real.pi))
  have hCpos : 0 < (1 / (2 * Real.pi)) * ∫ φ in (-Real.pi)..Real.pi, (W.w φ) ^ 2 := by
    apply mul_pos (by positivity)
    exact intervalIntegral.integral_pos (by linarith [Real.pi_pos]) (W.cont.pow 2).continuousOn
      (fun _ _ => sq_nonneg _) ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, sq_pos_of_pos (W.pos 0)⟩
  have hex : ∃ n₀ : ℤ, modeCoeff W ((n₀ : ℝ) - g / (2 * Real.pi)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (∑' n : ℤ, (modeCoeff W ((n : ℝ) - g / (2 * Real.pi))) ^ 2) = 0 := by
      simp [hall]
    rw [hsq.tsum_eq] at h0
    linarith
  obtain ⟨n₀, hn₀⟩ := hex
  have hterm_nonneg : ∀ n : ℤ, 0 ≤ (modeCoeff W ((n : ℝ) - g / (2 * Real.pi))) ^ (2 * m) := fun n => by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have hterm_pos : 0 < (modeCoeff W ((n₀ : ℝ) - g / (2 * Real.pi))) ^ (2 * m) := by
    rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hn₀) m
  have hpos : 0 < ∑' n : ℤ, (modeCoeff W ((n : ℝ) - g / (2 * Real.pi))) ^ (2 * m) :=
    lt_of_lt_of_le hterm_pos (hsumR.le_tsum n₀ fun n _ => hterm_nonneg n)
  exact ⟨hpos, by exact_mod_cast hpos.ne'⟩

/-- Universal positive real part and non-vanishing at `g = 0` for all `M2 ≥ 1` and `φ ∈ (-π, π]`. -/
theorem extFactor_zero_angle_pos (W : PlaquetteWeight) {M2 : ℕ} (hM2 : 1 ≤ M2) {φ : ℝ}
    (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) :
    0 < (extFactor W M2 0 φ).re ∧ extFactor W M2 0 φ ≠ 0 := by
  cases M2 with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      rw [extFactor_one_eq W 0 hφ_lo hφ_hi]
      split_ifs
      · simp [W.pos φ, (W.pos φ).ne']
      · simp [W.pos Real.pi, (W.pos Real.pi).ne']
    | succ m =>
      unfold extFactor
      have hrew : ∀ n : ℤ,
          Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (((n : ℝ) - φ / (2 * Real.pi) : ℝ) : ℂ)) *
              (rho W (m + 2) ((n : ℝ) - φ / (2 * Real.pi)) : ℂ) =
            (rho W (m + 2) ((n : ℝ) - φ / (2 * Real.pi)) : ℂ) := by
        intro n; simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
      simp_rw [hrew]
      have hsumR : Summable (fun n : ℤ => rho W (m + 2) ((n : ℝ) - φ / (2 * Real.pi))) := by
        refine summable_of_ne_finset_zero
          (s := (finite_support_rho_shift W (by omega) (-(φ / (2 * Real.pi)))).toFinset) fun n hn => ?_
        simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hn
        have h1 : (n : ℝ) - φ / (2 * Real.pi) = (n : ℝ) + -(φ / (2 * Real.pi)) := by ring
        rwa [h1]
      rw [← Complex.ofReal_tsum, Complex.ofReal_re]
      have h0 : 0 < rho W (m + 2) ((0 : ℤ) - φ / (2 * Real.pi)) := by
        apply rho_pos_of_abs_lt W (by omega)
        have hα_lo : -1 / 2 < φ / (2 * Real.pi) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
        have hα_hi : φ / (2 * Real.pi) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        simp only [Int.cast_zero, zero_sub, abs_neg]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        rw [abs_lt]; constructor <;> push_cast <;> linarith
      have hpos : 0 < ∑' n : ℤ, rho W (m + 2) ((n : ℝ) - φ / (2 * Real.pi)) :=
        lt_of_lt_of_le h0 (hsumR.le_tsum 0 fun n _ => rho_nonneg W (m + 2) _)
      exact ⟨hpos, by exact_mod_cast hpos.ne'⟩

/-- **Non-unimodal counterexample (Part 1):** for the anti-ferromagnetic Wilson weight
`wilsonWeight (-15)` at `M2 = 2, g = π`, there exists `φ_* ∈ (0, π)` (strictly away from `φ = π`)
where `extFactor (wilsonWeight (-15)) 2 π φ_* = 0`. -/
theorem antiferro_wilson_extFactor_zero_away_from_pi :
    ∃ φ : ℝ, 0 < φ ∧ φ < Real.pi ∧ extFactor (wilsonWeight (-15)) 2 Real.pi φ = 0 := by
  let W := wilsonWeight (-15)
  let h : ℝ → ℝ := fun φ => rho W 2 (φ / (2 * Real.pi)) - rho W 2 (1 - φ / (2 * Real.pi))
  have hcont : Continuous h :=
    ((rho_continuous W le_rfl).comp (continuous_id.div_const _)).sub
      ((rho_continuous W le_rfl).comp (continuous_const.sub (continuous_id.div_const _)))
  have h0_pos : 0 < h 0 := by
    dsimp only [h]
    rw [zero_div, sub_zero, rho_eq_zero_of_abs_ge W le_rfl (by norm_num : (2 : ℝ) / 2 ≤ |(1 : ℝ)|),
      sub_zero]
    exact rho_pos_of_abs_lt W le_rfl (by norm_num)
  have hpi2_neg : h (Real.pi / 2) < 0 := by
    dsimp only [h]
    have hq1 : (Real.pi / 2) / (2 * Real.pi) = 1 / 4 := by field_simp [Real.pi_ne_zero]; ring
    rw [hq1, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
    -- Upper bound: `rho W 2 (1/4) ≤ exp 15`
    have hup : rho W 2 (1 / 4) ≤ Real.exp 15 := by
      rw [rho_succ_succ_eq_intervalIntegral]
      have hle : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
          rho W 1 (1 / 4 - u) * W.w (2 * Real.pi * u) ≤ Real.exp 15 := by
        intro u hu
        simp only [rho, baseDensity]
        split_ifs with hcond
        · dsimp only [W, wilsonWeight]
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : 2 * Real.pi * (1 / 4 - u) = Real.pi / 2 - 2 * Real.pi * u := by ring
          rw [h1, Real.cos_pi_div_two_sub]
          have ha_lo : -Real.pi / 2 ≤ 2 * Real.pi * u := by nlinarith [hcond.2, Real.pi_pos]
          have ha_hi : 2 * Real.pi * u ≤ Real.pi := by nlinarith [hu.2, Real.pi_pos]
          have hsum_ge : -1 ≤ Real.sin (2 * Real.pi * u) + Real.cos (2 * Real.pi * u) := by
            rcases le_or_gt (2 * Real.pi * u) (Real.pi / 2) with hle2 | hgt2
            · have hcos_nn : 0 ≤ Real.cos (2 * Real.pi * u) :=
                Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle2⟩
              linarith [Real.neg_one_le_sin (2 * Real.pi * u)]
            · have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * u) :=
                Real.sin_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha_hi⟩
              linarith [Real.neg_one_le_cos (2 * Real.pi * u)]
          linarith
        · rw [zero_mul]; exact (Real.exp_pos 15).le
      have hint : IntervalIntegrable (fun u => rho W 1 (1 / 4 - u) * W.w (2 * Real.pi * u))
          volume (-1 / 2) (1 / 2) := by
        refine (intervalIntegrable_const (c := Real.exp 15)).mono_fun'
          (((baseDensity_measurable W).comp (measurable_const.sub measurable_id)).mul
            (W.cont.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hu
        rw [Real.norm_of_nonneg (mul_nonneg (rho_nonneg W 1 _) (W.pos _).le)]
        exact hle u ⟨hu.1.le, hu.2⟩
      have hconst : ∫ _u in (-1 / 2 : ℝ)..(1 / 2), Real.exp 15 = Real.exp 15 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by norm_num) hint intervalIntegrable_const hle
    -- Lower bound: `rho W 2 (3/4) ≥ (1/8) * exp 18` on `u ∈ [5/16, 7/16]`
    have hlo : (1 / 8 : ℝ) * Real.exp 18 ≤ rho W 2 (3 / 4) := by
      rw [rho_succ_succ_eq_intervalIntegral]
      have hfull : IntegrableOn (fun u => rho W 1 (3 / 4 - u) * W.w (2 * Real.pi * u))
          (Set.Ioc (-1 / 2) (1 / 2)) volume := by
        obtain ⟨_, B, hm, hle, hbd⟩ := exists_plaquetteWeight_bounds W
        have hB : 0 ≤ B := le_trans hm.le hle
        refine (integrableOn_const (C := B * B) (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
          (((baseDensity_measurable W).comp (measurable_const.sub measurable_id)).mul
            (W.cont.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (rho_nonneg W 1 _) (W.pos _).le)]
        have h1 : rho W 1 (3 / 4 - u) ≤ B := by
          simp only [rho, baseDensity]; split_ifs
          · exact (hbd _).2
          · exact hB
        exact mul_le_mul h1 (hbd _).2 (W.pos _).le hB
      have hsub : Set.Ioc (5 / 16 : ℝ) (7 / 16) ⊆ Set.Ioc (-1 / 2) (1 / 2) := fun u hu =>
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hstep1 : ∫ u in (5 / 16 : ℝ)..(7 / 16), Real.exp 18 ≤
          ∫ u in (5 / 16 : ℝ)..(7 / 16), rho W 1 (3 / 4 - u) * W.w (2 * Real.pi * u) := by
        refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr (hfull.mono_set hsub))
          fun u hu => ?_
        simp only [rho, baseDensity]
        rw [ite_eq_left_iff.mpr (by intro h; exact absurd ⟨by linarith [hu.2], by linarith [hu.1]⟩ h)]
        dsimp only [W, wilsonWeight]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hcos_eq : Real.cos (2 * Real.pi * (3 / 4 - u)) + Real.cos (2 * Real.pi * u) =
            -(Real.sqrt 2 * Real.cos (2 * Real.pi * u - 3 * Real.pi / 4)) := by
          have h2 : Real.cos (2 * Real.pi * (3 / 4 - u)) = -Real.sin (2 * Real.pi * u) := by
            have h3 : 2 * Real.pi * (3 / 4 - u) = (Real.pi / 2 - 2 * Real.pi * u) + Real.pi := by ring
            rw [h3, Real.cos_add_pi, Real.cos_pi_div_two_sub]
          have hcos34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
            have h3 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
            rw [h3, Real.cos_pi_sub, Real.cos_pi_div_four]
          have hsin34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
            have h3 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
            rw [h3, Real.sin_pi_sub, Real.sin_pi_div_four]
          rw [h2, Real.cos_sub, hcos34, hsin34]
          ring_nf
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          ring
        rw [show -15 * Real.cos (2 * Real.pi * (3 / 4 - u)) + -15 * Real.cos (2 * Real.pi * u) =
            -15 * (Real.cos (2 * Real.pi * (3 / 4 - u)) + Real.cos (2 * Real.pi * u)) by ring,
          hcos_eq]
        have harg_le : |2 * Real.pi * u - 3 * Real.pi / 4| ≤ Real.pi / 6 := by
          rw [abs_le]; constructor <;> nlinarith [hu.1, hu.2, Real.pi_pos]
        have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos (2 * Real.pi * u - 3 * Real.pi / 4) := by
          rw [← Real.cos_abs, ← Real.cos_pi_div_six]
          exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, le_trans harg_le (by linarith [Real.pi_pos])⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ harg_le
        have hprod : (6 : ℝ) / 5 ≤ Real.sqrt 2 * (Real.sqrt 3 / 2) := by
          have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hnn : 0 ≤ Real.sqrt 2 * (Real.sqrt 3 / 2) := by positivity
          nlinarith [sq_nonneg (Real.sqrt 2 * (Real.sqrt 3 / 2) - 6 / 5),
            show (Real.sqrt 2 * (Real.sqrt 3 / 2)) ^ 2 = 3 / 2 by nlinarith]
        have hprod2 : (6 : ℝ) / 5 ≤ Real.sqrt 2 * Real.cos (2 * Real.pi * u - 3 * Real.pi / 4) :=
          le_trans hprod (mul_le_mul_of_nonneg_left hcos_ge (Real.sqrt_nonneg 2))
        linarith
      have hstep2 : ∫ u in (5 / 16 : ℝ)..(7 / 16), rho W 1 (3 / 4 - u) * W.w (2 * Real.pi * u) ≤
          ∫ u in (-1 / 2 : ℝ)..(1 / 2), rho W 1 (3 / 4 - u) * W.w (2 * Real.pi * u) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (5 / 16 : ℝ) ≤ 7 / 16),
          intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
        exact setIntegral_mono_set hfull
          (Filter.Eventually.of_forall fun u => mul_nonneg (baseDensity_nonneg W _) (W.pos _).le)
          (Filter.Eventually.of_forall hsub)
      have hconst : ∫ _u in (5 / 16 : ℝ)..(7 / 16), Real.exp 18 = (1 / 8 : ℝ) * Real.exp 18 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      linarith
    -- `Real.exp 3 > 8` since `e^3 = (e)^3 ≥ (2)^3 = 8` (in fact `e > 2` via `Real.add_one_lt_exp`)!
    have hexp3 : (8 : ℝ) < Real.exp 3 := by
      have he1 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [he3]
      nlinarith [sq_nonneg (Real.exp 1 - 2)]
    have hmul : Real.exp 15 < (1 / 8 : ℝ) * Real.exp 18 := by
      have h18 : Real.exp 18 = Real.exp 15 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
      rw [h18]
      nlinarith [Real.exp_pos 15]
    linarith
  -- By IVT on `[0, π / 2]`, there exists `φ_* ∈ (0, π / 2)` with `h φ_* = 0`
  have hmem : (0 : ℝ) ∈ Set.Icc (h (Real.pi / 2)) (h 0) := ⟨hpi2_neg.le, h0_pos.le⟩
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)
    hcont.continuousOn hmem
  have hφ_pos : 0 < φ := by
    rcases lt_or_eq_of_le hφ_mem.1 with h1 | h1
    · exact h1
    · rw [← h1] at hφ_eq; linarith
  have hφ_lt : φ < Real.pi := lt_of_le_of_lt hφ_mem.2 (by linarith [Real.pi_pos])
  refine ⟨φ, hφ_pos, hφ_lt, ?_⟩
  -- Express `extFactor W 2 π φ` directly as the 2-term sum `m = 0` and `m = 1`
  have hα_pos : 0 < φ / (2 * Real.pi) := div_pos hφ_pos (by positivity)
  have hα_lt : φ / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  unfold extFactor
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
  · simp only [Finset.sum_pair (zero_ne_one : (0 : ℤ) ≠ 1), Int.cast_zero, Int.cast_one, zero_sub]
    rw [rho_even W le_rfl (φ / (2 * Real.pi))]
    have heq0 : rho W 2 (φ / (2 * Real.pi)) = rho W 2 (1 - φ / (2 * Real.pi)) := sub_eq_zero.mp hφ_eq
    rw [heq0]
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ) * (((1 - φ / (2 * Real.pi) : ℝ) : ℂ))) =
        -Complex.exp (Complex.I * (Real.pi : ℂ) * (((-(φ / (2 * Real.pi)) : ℝ) : ℂ))) := by
      have h1 : Complex.I * (Real.pi : ℂ) * (((1 - φ / (2 * Real.pi) : ℝ) : ℂ)) =
          Complex.I * (Real.pi : ℂ) * (((-(φ / (2 * Real.pi)) : ℝ) : ℂ)) + (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hexp]; ring
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have hge : (2 : ℝ) / 2 ≤ |(m : ℝ) - φ / (2 * Real.pi)| := by
      norm_num
      by_cases hle0 : m ≤ -1
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast hle0
        exact le_trans (by linarith) (neg_le_abs _)
      · have hge2 : (2 : ℤ) ≤ m := by omega
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge2
        exact le_trans (by linarith) (le_abs_self _)
    rw [rho_eq_zero_of_abs_ge W le_rfl hge, Complex.ofReal_zero, mul_zero]

/-! ## Section 3: Local Central Limit Theorem (`O(M₂⁻¹)` Expansion) and Part (2) (Fixed Total Charge) -/

/-! ### Elementary Real Taylor & Gaussian Moment Helpers -/

/-- Polymorphic finite-sum limit helper for any continuous additive monoid (`ℝ`, `ℂ`, etc.). -/
lemma tendsto_finset_sum_gen {ι α G : Type*} {l : Filter α}
    [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G]
    (s : Finset ι) {f : ι → α → G} {a : ι → G}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- If `f 0 = 0`, `f' 0 = 0`, and `f'' ≥ 0` on `[0, ∞)`, then `f ≥ 0` on `[0, ∞)`. -/
lemma nonneg_on_Ici_of_second_deriv_nonneg {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x)
    (hf' : ∀ x ≥ 0, HasDerivAt f' (f'' x) x)
    (h0 : f 0 = 0) (h'0 : f' 0 = 0) (h'' : ∀ x ≥ 0, 0 ≤ f'' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  have hmono' : MonotoneOn f' (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun x hx => (hf' x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf' x (le_of_lt (by simpa [interior_Ici] using hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        rw [(hf' x hx0).deriv]; exact h'' x hx0)
  have hf'_nn : ∀ x ≥ 0, 0 ≤ f' x := fun x hx => by
    rw [← h'0]; exact hmono' (Set.mem_Ici.mpr le_rfl) hx hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (le_of_lt (by simpa [interior_Ici] using hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        rw [(hf x hx0).deriv]; exact hf'_nn x hx0)
  intro x hx
  rw [← h0]; exact hmono (Set.mem_Ici.mpr le_rfl) hx hx

/-- Elementary cosine bounds valid for ALL `x : ℝ`:
`0 ≤ cos x - (1 - x²/2) ≤ x⁴/24` and `0 ≤ (1 - x²/2 + x⁴/24) - cos x ≤ x⁶/720`. -/
lemma cos_taylor_bounds (x : ℝ) :
    (0 ≤ Real.cos x - (1 - x ^ 2 / 2) ∧ Real.cos x - (1 - x ^ 2 / 2) ≤ x ^ 4 / 24) ∧
    (0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x ∧
      (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x ≤ x ^ 6 / 720) := by
  have hnonneg : ∀ y ≥ 0,
      0 ≤ Real.cos y - (1 - y ^ 2 / 2) ∧
      0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y ∧
      0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) := by
    have h1 : ∀ y ≥ 0, 0 ≤ Real.cos y - (1 - y ^ 2 / 2) := by
      refine nonneg_on_Ici_of_second_deriv_nonneg
        (f := fun y => Real.cos y - (1 - y ^ 2 / 2))
        (f' := fun y => -Real.sin y + y)
        (f'' := fun y => 1 - Real.cos y) ?_ ?_ (by simp) (by simp)
        (fun y _ => sub_nonneg.mpr (Real.cos_le_one y))
      · intro y _
        have hd : HasDerivAt (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2))
            (-Real.sin y - (0 - (2 * y ^ 1) / 2)) y :=
          (Real.hasDerivAt_cos y).fun_sub
            ((hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 y).div_const (2 : ℝ)))
        convert hd using 1; ring
      · intro y _
        have hd : HasDerivAt (fun t : ℝ => -Real.sin t + t) (-Real.cos y + 1) y :=
          (Real.hasDerivAt_sin y).fun_neg.fun_add (hasDerivAt_id y)
        convert hd using 1; ring
    have h2 : ∀ y ≥ 0, 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y := by
      refine nonneg_on_Ici_of_second_deriv_nonneg
        (f := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
        (f' := fun y => -y + y ^ 3 / 6 + Real.sin y)
        (f'' := fun y => Real.cos y - (1 - y ^ 2 / 2)) ?_ ?_ (by simp) (by simp) h1
      · intro y _
        have hd := (((hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 y).div_const (2 : ℝ))).fun_add
          ((hasDerivAt_pow 4 y).div_const (24 : ℝ))).fun_sub (Real.hasDerivAt_cos y)
        convert hd using 1; ring
      · intro y _
        have hd := ((hasDerivAt_id y).fun_neg.fun_add
          ((hasDerivAt_pow 3 y).div_const (6 : ℝ))).fun_add (Real.hasDerivAt_sin y)
        convert hd using 1
        · ext i; simp only [id_eq]
        · norm_num [id_eq]; ring
    have h3 : ∀ y ≥ 0, 0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) := by
      refine nonneg_on_Ici_of_second_deriv_nonneg
        (f := fun y => Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
        (f' := fun y => -Real.sin y + y - y ^ 3 / 6 + y ^ 5 / 120)
        (f'' := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) ?_ ?_ (by simp) (by simp) h2
      · intro y _
        have hd := (Real.hasDerivAt_cos y).fun_sub
          ((((hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 y).div_const (2 : ℝ))).fun_add
            ((hasDerivAt_pow 4 y).div_const (24 : ℝ))).fun_sub ((hasDerivAt_pow 6 y).div_const (720 : ℝ)))
        convert hd using 1; ring
      · intro y _
        have hd := (((Real.hasDerivAt_sin y).fun_neg.fun_add (hasDerivAt_id y)).fun_sub
          ((hasDerivAt_pow 3 y).div_const (6 : ℝ))).fun_add ((hasDerivAt_pow 5 y).div_const (120 : ℝ))
        convert hd using 1
        · ext i; simp only [id_eq]
        · norm_num [id_eq]; ring
    exact fun y hy => ⟨h1 y hy, h2 y hy, h3 y hy⟩
  have ⟨ha, hb, hc⟩ := hnonneg |x| (abs_nonneg x)
  rw [Real.cos_abs, sq_abs] at ha hb hc
  have hp4 : |x| ^ 4 = x ^ 4 := by
    have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  have hp6 : |x| ^ 6 = x ^ 6 := by
    have : |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
    rw [this, sq_abs]; ring
  rw [hp4] at hb hc
  rw [hp6] at hc
  exact ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩⟩

/-- Elementary logarithm Taylor bound: for `|v| ≤ 1/2`, `|log (1 + v) - (v - v²/2)| ≤ |v|³`. -/
lemma abs_log_one_add_sub_quad_le {v : ℝ} (hv : |v| ≤ 1 / 2) :
    |Real.log (1 + v) - (v - v ^ 2 / 2)| ≤ |v| ^ 3 := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hg_deriv : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht
    have hpos : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hlin : HasDerivAt (fun s : ℝ => 1 + s) (0 + 1) t :=
      (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((0 + 1) / (1 + t)) t :=
      hlin.log hpos
    have hd2 := (hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    convert hd1.fun_sub hd2 using 1
    · ext i; dsimp only [g]; simp only [id_eq]
    · norm_num [id_eq]; field_simp [hpos]; ring
  have hmono_g : MonotoneOn g (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2 : ℝ) (1 / 2))
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hmem := interior_subset ht
        rw [(hg_deriv t hmem).deriv]
        exact div_nonneg (sq_nonneg t) (by linarith [hmem.1]))
  have hmono_diff : MonotoneOn (fun t : ℝ => t ^ 3 - g t) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2 : ℝ) (1 / 2))
      (fun t ht => ((hasDerivAt_pow 3 t).fun_sub (hg_deriv t ht)).continuousAt.continuousWithinAt)
      (fun t ht =>
        ((hasDerivAt_pow 3 t).fun_sub (hg_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hmem := interior_subset ht
        rw [((hasDerivAt_pow 3 t).fun_sub (hg_deriv t hmem)).deriv]
        have h1 : 1 / 2 ≤ 1 + t := by linarith [hmem.1]
        have hle : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by
          rw [div_le_iff₀ (by linarith : 0 < 1 + t)]; nlinarith [sq_nonneg t]
        have h3 : (↑(3 : ℕ) : ℝ) * t ^ (3 - 1) = 3 * t ^ 2 := by norm_num
        rw [h3]; nlinarith [sq_nonneg t])
  have hv_mem : v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [(abs_le.mp hv).1], (abs_le.mp hv).2⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hg0 : g 0 = 0 := by simp [g]
  rcases le_or_gt 0 v with hpos | hneg
  · have h1 : 0 ≤ g v := by rw [← hg0]; exact hmono_g h0_mem hv_mem hpos
    have h2 : g v ≤ v ^ 3 := by
      have := hmono_diff h0_mem hv_mem hpos
      simp only [zero_pow (by norm_num : 3 ≠ 0), hg0, sub_zero] at this
      linarith
    rw [abs_of_nonneg h1, abs_of_nonneg hpos]; exact h2
  · have h1 : g v ≤ 0 := by rw [← hg0]; exact hmono_g hv_mem h0_mem hneg.le
    have h2 : v ^ 3 ≤ g v := by
      have := hmono_diff hv_mem h0_mem hneg.le
      simp only [zero_pow (by norm_num : 3 ≠ 0), hg0, sub_zero] at this
      linarith
    rw [abs_of_nonpos h1, abs_of_neg hneg]
    have hneg3 : (-v) ^ 3 = -(v ^ 3) := by ring
    linarith

/-- Elementary exponential quadratic remainder bound: for ALL `w : ℝ`,
`|exp w - (1 + w)| ≤ (w² / 2) * exp |w|`. -/
lemma abs_exp_sub_one_sub_le (w : ℝ) :
    |Real.exp w - (1 + w)| ≤ w ^ 2 / 2 * Real.exp |w| := by
  have hge : 0 ≤ Real.exp w - (1 + w) := by linarith [Real.add_one_le_exp w]
  rw [abs_of_nonneg hge]
  rcases le_or_gt 0 w with hpos | hneg
  · rw [abs_of_nonneg hpos]
    have h := nonneg_on_Ici_of_second_deriv_nonneg
      (f := fun t => t ^ 2 / 2 * Real.exp t - (Real.exp t - (1 + t)))
      (f' := fun t => (t + t ^ 2 / 2) * Real.exp t - (Real.exp t - 1))
      (f'' := fun t => (2 * t + t ^ 2 / 2) * Real.exp t) ?_ ?_ (by simp) (by simp)
      (fun t ht => mul_nonneg (by nlinarith [sq_nonneg t]) (Real.exp_pos t).le) w hpos
    · linarith
    · intro t _
      have hd1 := ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).fun_mul (Real.hasDerivAt_exp t)
      have hd2 := (Real.hasDerivAt_exp t).fun_sub ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t))
      convert hd1.fun_sub hd2 using 1
      · ext i; simp only [id_eq]
      · norm_num [id_eq]; ring
    · intro t _
      have hd1 := ((hasDerivAt_id t).fun_add ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).fun_mul
        (Real.hasDerivAt_exp t)
      have hd2 := (Real.hasDerivAt_exp t).fun_sub (hasDerivAt_const t (1 : ℝ))
      convert hd1.fun_sub hd2 using 1
      · ext i; simp only [id_eq]
      · norm_num [id_eq]; ring
  · have hle_half : Real.exp w - (1 + w) ≤ w ^ 2 / 2 := by
      have h := nonneg_on_Ici_of_second_deriv_nonneg
        (f := fun t => t ^ 2 / 2 - (Real.exp (-t) - (1 - t)))
        (f' := fun t => t + Real.exp (-t) - 1)
        (f'' := fun t => 1 - Real.exp (-t)) ?_ ?_ (by simp) (by simp)
        (fun t ht => sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (-w) (by linarith)
      · have hsq : (-w) ^ 2 = w ^ 2 := by ring
        rw [neg_neg, hsq] at h
        linarith
      · intro t _
        have hd1 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        have hexp := (hasDerivAt_id t).fun_neg.exp
        have hlin := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        convert hd1.fun_sub (hexp.fun_sub hlin) using 1
        · ext i; simp only [id_eq]
        · norm_num [id_eq]; ring
      · intro t _
        have hexp := (hasDerivAt_id t).fun_neg.exp
        convert ((hasDerivAt_id t).fun_add hexp).fun_sub (hasDerivAt_const t (1 : ℝ)) using 1
        · ext i; simp only [id_eq]
        · norm_num [id_eq]; ring
    have hexp_ge : 1 ≤ Real.exp |w| := Real.one_le_exp (abs_nonneg w)
    nlinarith [sq_nonneg w]

/-- Any polynomial power `|t| ^ n * exp(-b t²)` (`b > 0`) is integrable on `ℝ`. -/
lemma integrable_abs_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun t : ℝ => |t| ^ n * Real.exp (-b * t ^ 2)) volume := by
  let C : ℝ := 1 + (Nat.factorial n : ℝ) * (2 / b) ^ n
  have hdom : Integrable (fun t : ℝ => C * Real.exp (-(b / 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (half_pos hb)).const_mul C
  refine hdom.mono' (by fun_prop : Continuous fun t : ℝ => |t| ^ n * Real.exp (-b * t ^ 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) n) (Real.exp_pos _).le)]
  have hpow : |t| ^ n ≤ 1 + |t| ^ (2 * n) := by
    rcases le_or_gt |t| 1 with hle | hgt
    · linarith [pow_le_one₀ (abs_nonneg t) hle (n := n), pow_nonneg (abs_nonneg t) (2 * n)]
    · have hle2 : |t| ^ n ≤ |t| ^ (2 * n) := pow_le_pow_right₀ hgt.le (by omega)
      linarith
  have hexp_bd : |t| ^ (2 * n) * Real.exp (-b * t ^ 2) ≤
      (Nat.factorial n : ℝ) * (2 / b) ^ n * Real.exp (-(b / 2) * t ^ 2) := by
    have hfac := Real.pow_div_factorial_le_exp (b / 2 * t ^ 2) (by positivity) n
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h1 : (b / 2 * t ^ 2) ^ n ≤ (Nat.factorial n : ℝ) * Real.exp (b / 2 * t ^ 2) := by
      have h' := (div_le_iff₀ hfac_pos).mp hfac
      linarith
    have h2 : |t| ^ (2 * n) = (2 / b) ^ n * (b / 2 * t ^ 2) ^ n := by
      rw [pow_mul, sq_abs, ← mul_pow]; congr 1; field_simp [hb.ne']
    have h3 : Real.exp (b / 2 * t ^ 2) * Real.exp (-b * t ^ 2) = Real.exp (-(b / 2) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |t| ^ (2 * n) * Real.exp (-b * t ^ 2)
        = (2 / b) ^ n * ((b / 2 * t ^ 2) ^ n * Real.exp (-b * t ^ 2)) := by rw [h2]; ring
      _ ≤ (2 / b) ^ n * (((Nat.factorial n : ℝ) * Real.exp (b / 2 * t ^ 2)) * Real.exp (-b * t ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity)
      _ = (Nat.factorial n : ℝ) * (2 / b) ^ n * Real.exp (-(b / 2) * t ^ 2) := by
          rw [mul_assoc, h3]; ring
  have h1_bd : Real.exp (-b * t ^ 2) ≤ Real.exp (-(b / 2) * t ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  dsimp only [C]
  calc |t| ^ n * Real.exp (-b * t ^ 2)
      ≤ (1 + |t| ^ (2 * n)) * Real.exp (-b * t ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp (-b * t ^ 2) + |t| ^ (2 * n) * Real.exp (-b * t ^ 2) := by ring
    _ ≤ Real.exp (-(b / 2) * t ^ 2) +
        (Nat.factorial n : ℝ) * (2 / b) ^ n * Real.exp (-(b / 2) * t ^ 2) := add_le_add h1_bd hexp_bd
    _ = (1 + (Nat.factorial n : ℝ) * (2 / b) ^ n) * Real.exp (-(b / 2) * t ^ 2) := by ring

lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun t : ℝ => t ^ n * Real.exp (-b * t ^ 2)) volume := by
  refine (integrable_abs_pow_mul_exp_neg_mul_sq hb n).mono'
    (by fun_prop : Continuous fun t : ℝ => t ^ n * Real.exp (-b * t ^ 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

/-- Standard normal moments: `∫ exp(-t²/2) = √(2π)`, `∫ t² exp(-t²/2) = √(2π)`, `∫ t⁴ exp(-t²/2) = 3 √(2π)`. -/
lemma gaussian_moments_std :
    (∫ t : ℝ, Real.exp (-(1 / 2) * t ^ 2)) = Real.sqrt (2 * Real.pi) ∧
    (∫ t : ℝ, t ^ 2 * Real.exp (-(1 / 2) * t ^ 2)) = Real.sqrt (2 * Real.pi) ∧
    (∫ t : ℝ, t ^ 4 * Real.exp (-(1 / 2) * t ^ 2)) = 3 * Real.sqrt (2 * Real.pi) := by
  have h0 : (∫ t : ℝ, Real.exp (-(1 / 2) * t ^ 2)) = Real.sqrt (2 * Real.pi) := by
    have := integral_gaussian (1 / 2 : ℝ)
    convert this using 1; congr 1; ring
  have htend : ∀ (P : ℝ → ℝ) (C : ℝ), (∀ t, |P t| ≤ C * (1 + t ^ 4)) →
      Tendsto (fun t : ℝ => P t * Real.exp (-(1 / 2) * t ^ 2)) atBot (𝓝 0) ∧
      Tendsto (fun t : ℝ => P t * Real.exp (-(1 / 2) * t ^ 2)) atTop (𝓝 0) := by
    intro P C hP
    have hbd : ∀ t : ℝ, t ≠ 0 → ‖P t * Real.exp (-(1 / 2) * t ^ 2)‖ ≤
        (|C| * (2 + 48)) / t ^ 2 := by
      intro t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (t ^ 2 / 2)]
      have h3 : (t ^ 2 / 2) ^ 3 / 6 ≤ Real.exp (t ^ 2 / 2) := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (t ^ 2 / 2) (by positivity) 3
      have hinv : Real.exp (-(1 / 2) * t ^ 2) = (Real.exp (t ^ 2 / 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have hsq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      have he1 : Real.exp (-(1 / 2) * t ^ 2) ≤ 2 / t ^ 2 := by
        rw [hinv, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
        linarith
      have he3 : t ^ 4 * Real.exp (-(1 / 2) * t ^ 2) ≤ 48 / t ^ 2 := by
        rw [hinv, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ hsq_pos]
        nlinarith [Real.exp_pos (t ^ 2 / 2)]
      have hC_nn : 0 ≤ |C| := abs_nonneg C
      have hP' : |P t| ≤ |C| * (1 + t ^ 4) := le_trans (hP t) (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      calc |P t| * Real.exp (-(1 / 2) * t ^ 2)
          ≤ |C| * (1 + t ^ 4) * Real.exp (-(1 / 2) * t ^ 2) :=
            mul_le_mul_of_nonneg_right hP' (Real.exp_pos _).le
        _ = |C| * (Real.exp (-(1 / 2) * t ^ 2) + t ^ 4 * Real.exp (-(1 / 2) * t ^ 2)) := by ring
        _ ≤ |C| * (2 / t ^ 2 + 48 / t ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add he1 he3) hC_nn
        _ = |C| * (2 + 48) / t ^ 2 := by ring
    have hinv_top : Tendsto (fun t : ℝ => |C| * (2 + 48) / t ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
        (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp tendsto_id
      simpa using tendsto_const_nhds.div_atTop hsq
    have hinv_bot : Tendsto (fun t : ℝ => |C| * (2 + 48) / t ^ 2) atBot (𝓝 0) := by
      have hsq : Tendsto (fun t : ℝ => t ^ 2) atBot atTop := by
        have := (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
        simpa [Function.comp_def, neg_sq] using this
      simpa using tendsto_const_nhds.div_atTop hsq
    constructor
    · refine squeeze_zero_norm' ?_ hinv_bot
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      exact hbd t ht.ne
    · refine squeeze_zero_norm' ?_ hinv_top
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact hbd t ht.ne'
  have h2 : (∫ t : ℝ, t ^ 2 * Real.exp (-(1 / 2) * t ^ 2)) = Real.sqrt (2 * Real.pi) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -s * Real.exp (-(1 / 2) * s ^ 2))
        ((t ^ 2 - 1) * Real.exp (-(1 / 2) * t ^ 2)) t := by
      intro t
      have harg := (hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))
      convert (hasDerivAt_id t).fun_neg.fun_mul harg.exp using 1
      · ext i; simp only [id_eq]
      · norm_num [id_eq]; ring
    have hint : Integrable (fun t : ℝ => (t ^ 2 - 1) * Real.exp (-(1 / 2) * t ^ 2)) volume := by
      have hrew : (fun t : ℝ => (t ^ 2 - 1) * Real.exp (-(1 / 2) * t ^ 2)) =
          (fun t => t ^ 2 * Real.exp (-(1 / 2) * t ^ 2)) - (fun t => Real.exp (-(1 / 2) * t ^ 2)) := by
        ext t; simp [sub_mul]
      rw [hrew]
      exact (integrable_pow_mul_exp_neg_mul_sq (by norm_num) 2).sub (integrable_exp_neg_mul_sq (by norm_num))
    have ⟨hbot, htop⟩ := htend (fun t => -t) 1 (fun t => by
      rw [abs_neg, one_mul]
      rcases le_or_gt |t| 1 with h | h
      · linarith [pow_nonneg (sq_nonneg t) 2, show (t ^ 2) ^ 2 = t ^ 4 by ring]
      · have : |t| ≤ |t| ^ 4 := by
          calc |t| = |t| ^ 1 := (pow_one _).symm
            _ ≤ |t| ^ 4 := pow_le_pow_right₀ h.le (by norm_num)
        have h4 : |t| ^ 4 = t ^ 4 := by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
        linarith)
    have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hd hint hbot htop
    rw [sub_self] at hzero
    have hsub : (∫ t : ℝ, (t ^ 2 - 1) * Real.exp (-(1 / 2) * t ^ 2)) =
        (∫ t : ℝ, t ^ 2 * Real.exp (-(1 / 2) * t ^ 2)) - (∫ t : ℝ, Real.exp (-(1 / 2) * t ^ 2)) := by
      have hrew : ∀ t : ℝ, (t ^ 2 - 1) * Real.exp (-(1 / 2) * t ^ 2) =
          t ^ 2 * Real.exp (-(1 / 2) * t ^ 2) - Real.exp (-(1 / 2) * t ^ 2) := fun t => by ring
      simp_rw [hrew]
      exact integral_sub (integrable_pow_mul_exp_neg_mul_sq (by norm_num) 2)
        (integrable_exp_neg_mul_sq (by norm_num))
    linarith
  have h4 : (∫ t : ℝ, t ^ 4 * Real.exp (-(1 / 2) * t ^ 2)) = 3 * Real.sqrt (2 * Real.pi) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -(s ^ 3 + 3 * s) * Real.exp (-(1 / 2) * s ^ 2))
        ((t ^ 4 - 3) * Real.exp (-(1 / 2) * t ^ 2)) t := by
      intro t
      have hpoly := ((hasDerivAt_pow 3 t).fun_add ((hasDerivAt_id t).const_mul 3)).fun_neg
      have harg := (hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))
      convert hpoly.fun_mul harg.exp using 1
      · ext i; simp only [id_eq]
      · norm_num [id_eq]; ring
    have hint : Integrable (fun t : ℝ => (t ^ 4 - 3) * Real.exp (-(1 / 2) * t ^ 2)) volume := by
      have hrew : (fun t : ℝ => (t ^ 4 - 3) * Real.exp (-(1 / 2) * t ^ 2)) =
          (fun t => t ^ 4 * Real.exp (-(1 / 2) * t ^ 2)) - (fun t => 3 * Real.exp (-(1 / 2) * t ^ 2)) := by
        ext t; simp [sub_mul]
      rw [hrew]
      exact (integrable_pow_mul_exp_neg_mul_sq (by norm_num) 4).sub
        ((integrable_exp_neg_mul_sq (by norm_num)).const_mul 3)
    have ⟨hbot, htop⟩ := htend (fun t => -(t ^ 3 + 3 * t)) 4 (fun t => by
      rw [abs_neg]
      have htri : |t ^ 3 + 3 * t| ≤ |t| ^ 3 + 3 * |t| := by
        calc |t ^ 3 + 3 * t| ≤ |t ^ 3| + |3 * t| := abs_add_le _ _
          _ = |t| ^ 3 + 3 * |t| := by rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h1 : |t| ≤ 1 + t ^ 4 := by
        rcases le_or_gt |t| 1 with h | h
        · linarith [pow_nonneg (sq_nonneg t) 2, show (t ^ 2) ^ 2 = t ^ 4 by ring]
        · have : |t| ≤ |t| ^ 4 := by
            calc |t| = |t| ^ 1 := (pow_one _).symm
              _ ≤ |t| ^ 4 := pow_le_pow_right₀ h.le (by norm_num)
          have h4' : |t| ^ 4 = t ^ 4 := by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
          linarith
      have h3 : |t| ^ 3 ≤ 1 + t ^ 4 := by
        rcases le_or_gt |t| 1 with h | h
        · linarith [pow_le_one₀ (abs_nonneg t) h (n := 3), pow_nonneg (sq_nonneg t) 2,
            show (t ^ 2) ^ 2 = t ^ 4 by ring]
        · have : |t| ^ 3 ≤ |t| ^ 4 := pow_le_pow_right₀ h.le (by norm_num)
          have h4' : |t| ^ 4 = t ^ 4 := by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
          linarith
      linarith)
    have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hd hint hbot htop
    rw [sub_self] at hzero
    have hsub : (∫ t : ℝ, (t ^ 4 - 3) * Real.exp (-(1 / 2) * t ^ 2)) =
        (∫ t : ℝ, t ^ 4 * Real.exp (-(1 / 2) * t ^ 2)) - 3 * (∫ t : ℝ, Real.exp (-(1 / 2) * t ^ 2)) := by
      have hrew : ∀ t : ℝ, (t ^ 4 - 3) * Real.exp (-(1 / 2) * t ^ 2) =
          t ^ 4 * Real.exp (-(1 / 2) * t ^ 2) - 3 * Real.exp (-(1 / 2) * t ^ 2) := fun t => by ring
      simp_rw [hrew]
      rw [integral_sub (integrable_pow_mul_exp_neg_mul_sq (by norm_num) 4)
        ((integrable_exp_neg_mul_sq (by norm_num)).const_mul 3), integral_const_mul]
    linarith
  exact ⟨h0, h2, h4⟩

/-! ### Moments, Characteristic Function, and Quantitative `O(M₂⁻¹)` LCLT for Any `PlaquetteWeight` -/

/-- Normalization `Z₀(W) = modeCoeff W 0 = (1/(2π)) ∫_{-π}^{π} W.w(φ) dφ > 0`. -/
def Z0 (W : PlaquetteWeight) : ℝ := modeCoeff W 0

/-- Normalized characteristic function `φ_W(s) = modeCoeff W s / Z0 W`. -/
def phiW (W : PlaquetteWeight) (s : ℝ) : ℝ := modeCoeff W s / Z0 W

/-- Variance (second moment) `σ²(W) = ∫_{-π}^{π} φ² W.w(φ) dφ / ∫_{-π}^{π} W.w(φ) dφ > 0`. -/
def varW (W : PlaquetteWeight) : ℝ :=
  (1 / (2 * Real.pi * Z0 W)) * ∫ φ in (-Real.pi)..Real.pi, W.w φ * φ ^ 2

/-- Standard deviation `σ(W) = √(varW W) > 0`. -/
def sigmaW (W : PlaquetteWeight) : ℝ := Real.sqrt (varW W)

/-- Fourth moment `μ₄(W) = ∫_{-π}^{π} φ⁴ W.w(φ) dφ / ∫_{-π}^{π} W.w(φ) dφ > 0`. -/
def mu4W (W : PlaquetteWeight) : ℝ :=
  (1 / (2 * Real.pi * Z0 W)) * ∫ φ in (-Real.pi)..Real.pi, W.w φ * φ ^ 4

/-- Excess kurtosis `γ₄(W) = μ₄(W) / σ(W)⁴ - 3`. -/
def kurtosisW (W : PlaquetteWeight) : ℝ :=
  mu4W W / (varW W) ^ 2 - 3

/-- Normalized LCLT-rescaled density
`scaledRho W M y = (σ(W) √M / (√(2π) Z₀(W)^M)) * rho W M y`. -/
def scaledRho (W : PlaquetteWeight) (M : ℕ) (y : ℝ) : ℝ :=
  (sigmaW W * Real.sqrt (M : ℝ)) / (Real.sqrt (2 * Real.pi) * (Z0 W) ^ M) * rho W M y

lemma Z0_pos (W : PlaquetteWeight) : 0 < Z0 W := modeCoeff_zero_pos W

lemma varW_pos (W : PlaquetteWeight) : 0 < varW W := by
  unfold varW
  have hZ := Z0_pos W
  apply mul_pos (by positivity)
  refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    (W.cont.mul (continuous_id.pow 2)).continuousOn
    (fun φ _ => mul_nonneg (W.pos φ).le (sq_nonneg φ))
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      mul_pos (W.pos _) (sq_pos_of_pos (by linarith [Real.pi_pos]))⟩

lemma sigmaW_pos (W : PlaquetteWeight) : 0 < sigmaW W := Real.sqrt_pos.mpr (varW_pos W)

lemma sigmaW_sq (W : PlaquetteWeight) : (sigmaW W) ^ 2 = varW W :=
  Real.sq_sqrt (varW_pos W).le

lemma phiW_zero (W : PlaquetteWeight) : phiW W 0 = 1 :=
  div_self (Z0_pos W).ne'

lemma phiW_even (W : PlaquetteWeight) (s : ℝ) : phiW W (-s) = phiW W s := by
  unfold phiW; rw [modeCoeff_even]

lemma abs_phiW_le_one (W : PlaquetteWeight) (s : ℝ) : |phiW W s| ≤ 1 := by
  unfold phiW
  rw [abs_div, abs_of_pos (Z0_pos W), div_le_one (Z0_pos W)]
  exact abs_modeCoeff_le_zero W s

lemma abs_phiW_lt_one (W : PlaquetteWeight) {s : ℝ} (hs : s ≠ 0) : |phiW W s| < 1 := by
  unfold phiW
  rw [abs_div, abs_of_pos (Z0_pos W), div_lt_one (Z0_pos W)]
  exact abs_modeCoeff_lt_zero W hs

lemma phiW_continuous (W : PlaquetteWeight) : Continuous (phiW W) :=
  (modeCoeff_continuous W).div_const (Z0 W)

/-- Riemann–Lebesgue decay of `phiW W` at `±∞`. -/
lemma tendsto_phiW_cocompact (W : PlaquetteWeight) :
    Tendsto (phiW W) (cocompact ℝ) (𝓝 0) := by
  have hRL := Real.zero_at_infty_fourier (fun t : ℝ => (baseDensity W t : ℂ))
  have hEq : 𝓕 (fun t : ℝ => (baseDensity W t : ℂ)) = fun s : ℝ => (modeCoeff W s : ℂ) := by
    ext s; exact fourier_baseDensity W s
  rw [hEq] at hRL
  have hre : Tendsto (modeCoeff W) (cocompact ℝ) (𝓝 0) := by
    have := (Complex.continuous_re.tendsto 0).comp hRL
    simpa [Function.comp_def] using this
  have hdiv := hre.div_const (Z0 W)
  rw [zero_div] at hdiv
  exact hdiv

/-- Spectral gap outside `(-δ, δ)`: for EVERY `δ > 0`, there exists `η ∈ [0, 1)` such that
`|phiW W s| ≤ η` whenever `δ ≤ |s|`. -/
lemma exists_phiW_outer_bound (W : PlaquetteWeight) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ ∀ s : ℝ, δ ≤ |s| → |phiW W s| ≤ η := by
  have hRL := tendsto_phiW_cocompact W
  have hev : ∀ᶠ s : ℝ in cocompact ℝ, |phiW W s| < 1 / 2 := by
    have hmem : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hRL.eventually hmem] with s hs
    exact abs_lt.mpr hs
  obtain ⟨K₀, hK₀_comp, hK₀_sub⟩ := Filter.mem_cocompact.mp hev
  obtain ⟨R, hR⟩ := hK₀_comp.isBounded.subset_closedBall (0 : ℝ)
  let R' : ℝ := max (max R 0) (δ + 1)
  have hR'_gt : δ < R' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let K : Set ℝ := Set.Icc (-R') (-δ) ∪ Set.Icc δ R'
  have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hK_ne : K.Nonempty := ⟨δ, Or.inr ⟨le_rfl, hR'_gt.le⟩⟩
  have hcont_abs : Continuous (fun s => |phiW W s|) := (phiW_continuous W).abs
  obtain ⟨smax, hsmaxK, hsmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont_abs.continuousOn
  have hsmax_ne : smax ≠ 0 := by
    rcases hsmaxK with ⟨_, h1⟩ | ⟨h1, _⟩ <;> linarith
  have hlt1 : |phiW W smax| < 1 := abs_phiW_lt_one W hsmax_ne
  refine ⟨max (1 / 2) |phiW W smax|, le_trans (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) hlt1, fun s hs => ?_⟩
  by_cases hbig : |s| ≤ R'
  · have hsK : s ∈ K := by
      rcases le_or_gt 0 s with hpos | hneg
      · rw [abs_of_nonneg hpos] at hs hbig
        exact Or.inr ⟨hs, hbig⟩
      · rw [abs_of_neg hneg] at hs hbig
        exact Or.inl ⟨by linarith, by linarith⟩
    exact le_trans (hsmax hsK) (le_max_right _ _)
  · push Not at hbig
    have hgtR : R < |s| := lt_of_le_of_lt (le_trans (le_max_left R 0) (le_max_left _ _)) hbig
    have hs_not_K0 : s ∉ K₀ := fun hsK0 => by
      have hle : dist s 0 ≤ R := Metric.mem_closedBall.mp (hR hsK0)
      rw [Real.dist_eq, sub_zero] at hle
      linarith
    have hlt_half : |phiW W s| < 1 / 2 := hK₀_sub hs_not_K0
    exact le_trans hlt_half.le (le_max_left _ _)

/-- Exact Taylor approximation of `phiW W s` around `s = 0` with explicit sixth-order remainder:
`|phiW W s - (1 - σ² s² / 2 + μ₄ s⁴ / 24)| ≤ π⁶ / 720 * s⁶` for ALL `s : ℝ`! -/
lemma phiW_taylor_bound (W : PlaquetteWeight) (s : ℝ) :
    |phiW W s - (1 - varW W / 2 * s ^ 2 + mu4W W / 24 * s ^ 4)| ≤ Real.pi ^ 6 / 720 * s ^ 6 := by
  have hZ := Z0_pos W
  have h2piZ : 0 < 2 * Real.pi * Z0 W := by positivity
  have h1 : IntervalIntegrable W.w volume (-Real.pi) Real.pi := W.cont.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun φ => W.w φ * φ ^ 2) volume (-Real.pi) Real.pi :=
    (W.cont.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have h4 : IntervalIntegrable (fun φ => W.w φ * φ ^ 4) volume (-Real.pi) Real.pi :=
    (W.cont.mul (continuous_id.pow 4)).intervalIntegrable _ _
  have hcos : IntervalIntegrable (fun φ => W.w φ * Real.cos (s * φ)) volume (-Real.pi) Real.pi :=
    (W.cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hIntW : ∫ φ in (-Real.pi)..Real.pi, W.w φ = 2 * Real.pi * Z0 W := by
    unfold Z0 modeCoeff; simp only [zero_mul, Real.cos_zero, mul_one]; field_simp [Real.pi_ne_zero]
  have hdiff : phiW W s - (1 - varW W / 2 * s ^ 2 + mu4W W / 24 * s ^ 4) =
      (1 / (2 * Real.pi * Z0 W)) *
        ∫ φ in (-Real.pi)..Real.pi,
          W.w φ * (Real.cos (s * φ) - (1 - (s * φ) ^ 2 / 2 + (s * φ) ^ 4 / 24)) := by
    have hsplit : (∫ φ in (-Real.pi)..Real.pi,
        W.w φ * (Real.cos (s * φ) - (1 - (s * φ) ^ 2 / 2 + (s * φ) ^ 4 / 24))) =
        (∫ φ in (-Real.pi)..Real.pi, W.w φ * Real.cos (s * φ)) -
        (∫ φ in (-Real.pi)..Real.pi, W.w φ) +
        (s ^ 2 / 2) * (∫ φ in (-Real.pi)..Real.pi, W.w φ * φ ^ 2) -
        (s ^ 4 / 24) * (∫ φ in (-Real.pi)..Real.pi, W.w φ * φ ^ 4) := by
      have hrew : ∀ φ : ℝ,
          W.w φ * (Real.cos (s * φ) - (1 - (s * φ) ^ 2 / 2 + (s * φ) ^ 4 / 24)) =
            ((W.w φ * Real.cos (s * φ) - W.w φ) + (s ^ 2 / 2) * (W.w φ * φ ^ 2)) -
              (s ^ 4 / 24) * (W.w φ * φ ^ 4) := fun φ => by ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_sub ((hcos.sub h1).add (h2.const_mul _)) (h4.const_mul _),
        intervalIntegral.integral_add (hcos.sub h1) (h2.const_mul _),
        intervalIntegral.integral_sub hcos h1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit, hIntW]
    unfold phiW modeCoeff varW mu4W
    field_simp [Real.pi_ne_zero, hZ.ne']
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi * Z0 W))]
  have hle_int : |∫ φ in (-Real.pi)..Real.pi,
      W.w φ * (Real.cos (s * φ) - (1 - (s * φ) ^ 2 / 2 + (s * φ) ^ 4 / 24))| ≤
      ∫ φ in (-Real.pi)..Real.pi, W.w φ * (Real.pi ^ 6 / 720 * s ^ 6) := by
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])) ?_
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (((W.cont.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
        (by fun_prop))).abs).intervalIntegrable _ _)
      ((W.cont.mul continuous_const).intervalIntegrable _ _) fun φ hφ => ?_
    rw [abs_mul, abs_of_pos (W.pos φ)]
    refine mul_le_mul_of_nonneg_left ?_ (W.pos φ).le
    have ⟨_, hlow, hhi⟩ := cos_taylor_bounds (s * φ)
    rw [abs_sub_comm, abs_of_nonneg hlow]
    have hφabs : |φ| ≤ Real.pi := abs_le.mpr hφ
    have hφ6 : φ ^ 6 ≤ Real.pi ^ 6 := by
      have : φ ^ 6 = |φ| ^ 6 := by rw [show |φ| ^ 6 = (|φ| ^ 2) ^ 3 by ring, sq_abs]; ring
      rw [this]
      exact pow_le_pow_left₀ (abs_nonneg φ) hφabs 6
    have hs6 : (s * φ) ^ 6 = s ^ 6 * φ ^ 6 := by ring
    rw [hs6] at hhi
    have hnonneg : 0 ≤ s ^ 6 := by positivity
    nlinarith
  have heval : ∫ φ in (-Real.pi)..Real.pi, W.w φ * (Real.pi ^ 6 / 720 * s ^ 6) =
      (2 * Real.pi * Z0 W) * (Real.pi ^ 6 / 720 * s ^ 6) := by
    rw [intervalIntegral.integral_mul_const, hIntW]
  rw [heval] at hle_int
  calc (1 / (2 * Real.pi * Z0 W)) *
        |∫ φ in (-Real.pi)..Real.pi,
          W.w φ * (Real.cos (s * φ) - (1 - (s * φ) ^ 2 / 2 + (s * φ) ^ 4 / 24))|
      ≤ (1 / (2 * Real.pi * Z0 W)) * ((2 * Real.pi * Z0 W) * (Real.pi ^ 6 / 720 * s ^ 6)) :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = Real.pi ^ 6 / 720 * s ^ 6 := by field_simp [h2piZ.ne']

/-- Local cumulant expansion of `log (phiW W s)` on a neighborhood `|s| ≤ δ`:
`phiW W s ≥ 1/2`, `-(3/4) σ² s² ≤ log (phiW W s) ≤ -(1/4) σ² s²`,
`|log (phiW W s) + σ² s² / 2| ≤ K₀ s⁴`, and
`|log (phiW W s) - (-σ² s² / 2 + γ₄ σ⁴ s⁴ / 24)| ≤ K₁ s⁶`. -/
lemma exists_log_phiW_expansion (W : PlaquetteWeight) :
    ∃ δ K₀ K₁ : ℝ, 0 < δ ∧ 0 < K₀ ∧ 0 < K₁ ∧
      ∀ s : ℝ, |s| ≤ δ →
        1 / 2 ≤ phiW W s ∧
        |Real.log (phiW W s) + varW W / 2 * s ^ 2| ≤ varW W / 4 * s ^ 2 ∧
        |Real.log (phiW W s) + varW W / 2 * s ^ 2| ≤ K₀ * s ^ 4 ∧
        |Real.log (phiW W s) - (-(varW W / 2) * s ^ 2 + kurtosisW W * (varW W) ^ 2 / 24 * s ^ 4)| ≤
          K₁ * s ^ 6 := by
  have hσ2 : 0 < varW W := varW_pos W
  have hμ4_nn : 0 ≤ mu4W W := by
    unfold mu4W
    have hZ := Z0_pos W
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun φ _ =>
        mul_nonneg (W.pos φ).le (by positivity))
  -- Choose `A₁ = varW W / 2 + mu4W W / 24 + π⁶ / 720` so `|phiW W s - 1| ≤ A₁ * s²` on `|s| ≤ 1`
  let A₁ : ℝ := varW W / 2 + mu4W W / 24 + Real.pi ^ 6 / 720
  have hA₁_pos : 0 < A₁ := by positivity
  -- Choose `K₁` dominating the `s⁶` remainder of `log(1 + v) - (v - v²/2)` and `(v - v²/2) - (-σ² s²/2 + γ₄ σ⁴ s⁴/24)`
  let A₂ : ℝ := mu4W W / 24 + Real.pi ^ 6 / 720
  let K₁ : ℝ := A₁ ^ 3 + Real.pi ^ 6 / 720 + varW W * A₂ + A₂ ^ 2 / 2 + 1
  have hK₁_pos : 0 < K₁ := by positivity
  let K₀ : ℝ := |kurtosisW W| * (varW W) ^ 2 / 24 + K₁ + 1
  have hK₀_pos : 0 < K₀ := by positivity
  -- Pick `δ ∈ (0, 1]` small enough that `A₁ δ² ≤ 1/2` and `K₀ δ² ≤ σ² / 4`
  let δ : ℝ := min 1 (min (Real.sqrt (1 / (2 * A₁))) (Real.sqrt (varW W / (4 * K₀))))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (by positivity)))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_sq_A₁ : A₁ * δ ^ 2 ≤ 1 / 2 := by
    have hle : δ ≤ Real.sqrt (1 / (2 * A₁)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hsq : δ ^ 2 ≤ 1 / (2 * A₁) := by
      calc δ ^ 2 ≤ (Real.sqrt (1 / (2 * A₁))) ^ 2 := pow_le_pow_left₀ hδ_pos.le hle 2
        _ = 1 / (2 * A₁) := Real.sq_sqrt (by positivity)
    calc A₁ * δ ^ 2 ≤ A₁ * (1 / (2 * A₁)) := mul_le_mul_of_nonneg_left hsq hA₁_pos.le
      _ = 1 / 2 := by field_simp [hA₁_pos.ne']
  have hδ_sq_K₀ : K₀ * δ ^ 2 ≤ varW W / 4 := by
    have hle : δ ≤ Real.sqrt (varW W / (4 * K₀)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsq : δ ^ 2 ≤ varW W / (4 * K₀) := by
      calc δ ^ 2 ≤ (Real.sqrt (varW W / (4 * K₀))) ^ 2 := pow_le_pow_left₀ hδ_pos.le hle 2
        _ = varW W / (4 * K₀) := Real.sq_sqrt (by positivity)
    calc K₀ * δ ^ 2 ≤ K₀ * (varW W / (4 * K₀)) := mul_le_mul_of_nonneg_left hsq hK₀_pos.le
      _ = varW W / 4 := by field_simp [hK₀_pos.ne']
  refine ⟨δ, K₀, K₁, hδ_pos, hK₀_pos, hK₁_pos, fun s hs => ?_⟩
  have hs1 : |s| ≤ 1 := le_trans hs hδ_le1
  have hs2 : s ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg s) hs 2
  have hs2_le1 : s ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg s) hs1
  let v : ℝ := phiW W s - 1
  let r : ℝ := phiW W s - (1 - varW W / 2 * s ^ 2 + mu4W W / 24 * s ^ 4)
  have hr : |r| ≤ Real.pi ^ 6 / 720 * s ^ 6 := phiW_taylor_bound W s
  have hv_eq : v = -(varW W / 2) * s ^ 2 + (mu4W W / 24 * s ^ 4 + r) := by dsimp [v, r]; ring
  have hs42 : s ^ 4 ≤ s ^ 2 := by
    calc s ^ 4 = s ^ 2 * s ^ 2 := by ring
      _ ≤ s ^ 2 * 1 := mul_le_mul_of_nonneg_left hs2_le1 (sq_nonneg s)
      _ = s ^ 2 := mul_one _
  have hs64 : s ^ 6 ≤ s ^ 4 := by
    calc s ^ 6 = s ^ 4 * s ^ 2 := by ring
      _ ≤ s ^ 4 * 1 := mul_le_mul_of_nonneg_left hs2_le1 (by positivity)
      _ = s ^ 4 := mul_one _
  have hs86 : s ^ 8 ≤ s ^ 6 := by
    calc s ^ 8 = s ^ 6 * s ^ 2 := by ring
      _ ≤ s ^ 6 * 1 := mul_le_mul_of_nonneg_left hs2_le1 (by positivity)
      _ = s ^ 6 := mul_one _
  have htail_le : |mu4W W / 24 * s ^ 4 + r| ≤ A₂ * s ^ 4 := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ mu4W W / 24 * s ^ 4)]
    have hr4 : |r| ≤ Real.pi ^ 6 / 720 * s ^ 4 :=
      le_trans hr (mul_le_mul_of_nonneg_left hs64 (by positivity))
    dsimp only [A₂]; linarith
  have hv_le : |v| ≤ A₁ * s ^ 2 := by
    rw [hv_eq]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ varW W / 2), abs_of_nonneg (sq_nonneg s)]
    have hA₂_nn : 0 ≤ A₂ := by positivity
    have h1 : A₂ * s ^ 4 ≤ A₂ * s ^ 2 := mul_le_mul_of_nonneg_left hs42 hA₂_nn
    dsimp only [A₁, A₂] at h1 htail_le ⊢
    linarith
  have hv_half : |v| ≤ 1 / 2 := le_trans hv_le (le_trans (mul_le_mul_of_nonneg_left hs2 hA₁_pos.le) hδ_sq_A₁)
  have hphi_ge : 1 / 2 ≤ phiW W s := by
    have := (abs_le.mp hv_half).1
    dsimp only [v] at this; linarith
  have hlog_v : |Real.log (phiW W s) - (v - v ^ 2 / 2)| ≤ |v| ^ 3 := by
    have h1v : 1 + v = phiW W s := by dsimp [v]; ring
    rw [← h1v]
    exact abs_log_one_add_sub_quad_le hv_half
  have hquad_diff :
      |(v - v ^ 2 / 2) - (-(varW W / 2) * s ^ 2 + kurtosisW W * (varW W) ^ 2 / 24 * s ^ 4)| ≤
        (Real.pi ^ 6 / 720 + varW W * A₂ + A₂ ^ 2 / 2) * s ^ 6 := by
    have hkurt : kurtosisW W * (varW W) ^ 2 / 24 = mu4W W / 24 - (varW W) ^ 2 / 8 := by
      unfold kurtosisW; field_simp [hσ2.ne']; ring
    rw [hkurt]
    let u : ℝ := mu4W W / 24 * s ^ 4 + r
    have hu : |u| ≤ A₂ * s ^ 4 := htail_le
    have hexact : (v - v ^ 2 / 2) - (-(varW W / 2) * s ^ 2 + (mu4W W / 24 - (varW W) ^ 2 / 8) * s ^ 4) =
        r + (varW W / 2) * s ^ 2 * u - u ^ 2 / 2 := by
      rw [hv_eq]; dsimp only [u]; ring
    rw [hexact]
    have htri : |r + varW W / 2 * s ^ 2 * u - u ^ 2 / 2| ≤
        |r| + |varW W / 2 * s ^ 2 * u| + |u ^ 2 / 2| := by
      have h1 := abs_sub (r + varW W / 2 * s ^ 2 * u) (u ^ 2 / 2)
      have h2 := abs_add_le r (varW W / 2 * s ^ 2 * u)
      linarith
    have hb2 : |varW W / 2 * s ^ 2 * u| ≤ varW W * A₂ * s ^ 6 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ varW W / 2 * s ^ 2)]
      have hA₂_nn : 0 ≤ A₂ := by positivity
      calc varW W / 2 * s ^ 2 * |u|
          ≤ varW W / 2 * s ^ 2 * (A₂ * s ^ 4) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = (varW W * A₂ * s ^ 6) / 2 := by ring
        _ ≤ varW W * A₂ * s ^ 6 := half_le_self (by positivity)
    have hb3 : |u ^ 2 / 2| ≤ A₂ ^ 2 / 2 * s ^ 6 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2)]
      have hu2 : u ^ 2 ≤ (A₂ * s ^ 4) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
      have hA₂2 : 0 ≤ A₂ ^ 2 / 2 := by positivity
      calc u ^ 2 / 2 ≤ (A₂ * s ^ 4) ^ 2 / 2 := by linarith
        _ = A₂ ^ 2 / 2 * s ^ 8 := by ring
        _ ≤ A₂ ^ 2 / 2 * s ^ 6 := mul_le_mul_of_nonneg_left hs86 hA₂2
    linarith
  have hsixth : |Real.log (phiW W s) -
      (-(varW W / 2) * s ^ 2 + kurtosisW W * (varW W) ^ 2 / 24 * s ^ 4)| ≤ K₁ * s ^ 6 := by
    have htri : |Real.log (phiW W s) - (-(varW W / 2) * s ^ 2 + kurtosisW W * (varW W) ^ 2 / 24 * s ^ 4)| ≤
        |Real.log (phiW W s) - (v - v ^ 2 / 2)| +
        |(v - v ^ 2 / 2) - (-(varW W / 2) * s ^ 2 + kurtosisW W * (varW W) ^ 2 / 24 * s ^ 4)| := by
      have := abs_add_le (Real.log (phiW W s) - (v - v ^ 2 / 2))
        ((v - v ^ 2 / 2) - (-(varW W / 2) * s ^ 2 + kurtosisW W * (varW W) ^ 2 / 24 * s ^ 4))
      simpa [sub_add_sub_cancel] using this
    have hv3 : |v| ^ 3 ≤ A₁ ^ 3 * s ^ 6 := by
      calc |v| ^ 3 ≤ (A₁ * s ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg v) hv_le 3
        _ = A₁ ^ 3 * s ^ 6 := by ring
    dsimp only [K₁]
    have hs6_nn : 0 ≤ s ^ 6 := by positivity
    linarith
  have hfourth : |Real.log (phiW W s) + varW W / 2 * s ^ 2| ≤ K₀ * s ^ 4 := by
    have hrew : Real.log (phiW W s) + varW W / 2 * s ^ 2 =
        (Real.log (phiW W s) - (-(varW W / 2) * s ^ 2 + kurtosisW W * (varW W) ^ 2 / 24 * s ^ 4)) +
        kurtosisW W * (varW W) ^ 2 / 24 * s ^ 4 := by ring
    rw [hrew]
    refine le_trans (abs_add_le _ _) ?_
    have hterm2 : |kurtosisW W * (varW W) ^ 2 / 24 * s ^ 4| =
        |kurtosisW W| * (varW W) ^ 2 / 24 * s ^ 4 := by
      rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (varW W)),
        abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_nonneg (by positivity : 0 ≤ s ^ 4)]
    rw [hterm2]
    have hK1_le : K₁ * s ^ 6 ≤ K₁ * s ^ 4 := mul_le_mul_of_nonneg_left hs64 hK₁_pos.le
    have hs4_nn : 0 ≤ s ^ 4 := by positivity
    dsimp only [K₀]
    linarith
  have hquad_bd : |Real.log (phiW W s) + varW W / 2 * s ^ 2| ≤ varW W / 4 * s ^ 2 := by
    calc |Real.log (phiW W s) + varW W / 2 * s ^ 2| ≤ K₀ * s ^ 4 := hfourth
      _ = (K₀ * s ^ 2) * s ^ 2 := by ring
      _ ≤ (K₀ * δ ^ 2) * s ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hK₀_pos.le) (sq_nonneg s)
      _ ≤ varW W / 4 * s ^ 2 := mul_le_mul_of_nonneg_right hδ_sq_K₀ (sq_nonneg s)
  exact ⟨hphi_ge, hquad_bd, hfourth, hsixth⟩

/-- Exponential decay beats polynomial growth: for `0 ≤ η < 1`, there exists `C > 0` such that
`∀ M : ℕ, 2 ≤ M → √M * η ^ (M - 2) ≤ C / M²`. -/
lemma exists_sqrt_mul_pow_le_div_sq {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → Real.sqrt (M : ℝ) * η ^ (M - 2) ≤ C / (M : ℝ) ^ 2 := by
  have hlim : Tendsto (fun M : ℕ => (M : ℝ) ^ 3 * η ^ M) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (by rwa [abs_of_nonneg hη0])
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  -- Bound on finite prefix `M < max M₀ 3` plus tail `M ≥ max M₀ 3`
  let N₀ : ℕ := max M₀ 3
  let C_pre : ℝ := ∑ M ∈ Finset.range N₀, (M : ℝ) ^ 3 + 1
  let C : ℝ := max C_pre (if η = 0 then 1 else 1 / η ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < C_pre) (le_max_left _ _)
  refine ⟨C, hC_pos, fun M hM => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsqrt_le : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    calc Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (M : ℝ) := Real.sqrt_sq hMpos.le
  by_cases hbig : N₀ ≤ M
  · by_cases hηz : η = 0
    · subst hηz
      have hgt2 : 3 ≤ M := le_trans (le_max_right _ _) hbig
      rw [zero_pow (by omega : M - 2 ≠ 0), mul_zero]; positivity
    · have hηpos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hηz)
      have hM0_le : M₀ ≤ M := le_trans (le_max_left _ _) hbig
      have hbd := hM₀ M hM0_le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbd
      have hpow_eq : η ^ M = η ^ 2 * η ^ (M - 2) := by
        rw [← pow_add]; congr 1; omega
      have h1 : (M : ℝ) ^ 3 * η ^ (M - 2) ≤ 1 / η ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hηpos)]
        have : (M : ℝ) ^ 3 * η ^ (M - 2) * η ^ 2 = (M : ℝ) ^ 3 * η ^ M := by rw [hpow_eq]; ring
        linarith
      have hleC : 1 / η ^ 2 ≤ C := by
        dsimp only [C]; rw [ite_eq_right_iff.mpr (fun h => absurd h hηz)]; exact le_max_right _ _
      rw [le_div_iff₀ (sq_pos_of_pos hMpos)]
      calc Real.sqrt (M : ℝ) * η ^ (M - 2) * (M : ℝ) ^ 2
          ≤ (M : ℝ) * η ^ (M - 2) * (M : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le (pow_nonneg hη0 _)) (sq_nonneg _)
        _ = (M : ℝ) ^ 3 * η ^ (M - 2) := by ring
        _ ≤ C := le_trans h1 hleC
  · push Not at hbig
    have hη_le1 : η ^ (M - 2) ≤ 1 := pow_le_one₀ hη0 hη1.le
    have hmem : M ∈ Finset.range N₀ := Finset.mem_range.mpr hbig
    have hsum : (M : ℝ) ^ 3 ≤ C_pre := by
      dsimp only [C_pre]
      have := Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) ^ 3) (fun _ _ => by positivity) hmem
      linarith
    rw [le_div_iff₀ (sq_pos_of_pos hMpos)]
    calc Real.sqrt (M : ℝ) * η ^ (M - 2) * (M : ℝ) ^ 2
        ≤ (M : ℝ) * 1 * (M : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hsqrt_le hη_le1 (pow_nonneg hη0 _) hMpos.le) (sq_nonneg _)
      _ = (M : ℝ) ^ 3 := by ring
      _ ≤ C := le_trans hsum (le_max_left _ _)

/-- Pointwise inner bound on `t ∈ [-δ σ √M, δ σ √M]` (for `M ≥ 2`) used by
`scaledRho_first_order_bound`. -/
lemma scaledRho_inner_pointwise_bound (W : PlaquetteWeight)
    {δ K₀ K₁ : ℝ} (_hδ_pos : 0 < δ) (hK₀_pos : 0 < K₀) (hK₁_pos : 0 < K₁)
    (hexp : ∀ s : ℝ, |s| ≤ δ →
      (1 / 2 : ℝ) ≤ phiW W s ∧
      |Real.log (phiW W s) + varW W / 2 * s ^ 2| ≤ varW W / 4 * s ^ 2 ∧
      |Real.log (phiW W s) + varW W / 2 * s ^ 2| ≤ K₀ * s ^ 4 ∧
      |Real.log (phiW W s) - (-(varW W / 2) * s ^ 2 + kurtosisW W * (varW W) ^ 2 / 24 * s ^ 4)| ≤
        K₁ * s ^ 6)
    {M : ℕ} (hM : 2 ≤ M) (y t : ℝ)
    (ht : t ∈ Set.Icc (-(δ * (sigmaW W * Real.sqrt (M : ℝ)))) (δ * (sigmaW W * Real.sqrt (M : ℝ)))) :
    let a : ℝ := sigmaW W * Real.sqrt (M : ℝ)
    let mainIntegrand : ℝ → ℝ := fun u =>
      Real.exp (-(1 / 2) * u ^ 2) *
        (1 + kurtosisW W / (24 * (M : ℝ)) * u ^ 4 -
          2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * u ^ 2)
    |(phiW W (t / a)) ^ M * Real.cos (2 * Real.pi * y / a * t) - mainIntegrand t| ≤
      ((K₀ ^ 2 / (2 * (varW W) ^ 4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)) +
        (K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2)) * (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2))) +
      ((2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
          (|t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2)) +
        (2 * Real.pi ^ 4 * y ^ 4 * |kurtosisW W| / (72 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
          (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2))) +
      (|kurtosisW W| * Real.pi ^ 2 * y ^ 2 / (12 * varW W * (M : ℝ) ^ 2)) *
        (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2)) := by
  intro a mainIntegrand
  have hσ := sigmaW_pos W
  have hσ2 : (sigmaW W) ^ 2 = varW W := sigmaW_sq W
  have hσ2_pos : 0 < varW W := varW_pos W
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hsqrtM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hscale_pos : 0 < a := mul_pos hσ hsqrtM
  have hs_abs : |t / a| ≤ δ := by
    rw [abs_div, abs_of_pos hscale_pos, div_le_iff₀ hscale_pos]
    exact abs_le.mpr ht
  have ⟨hphi_ge, hquad_bd, hfourth, hsixth⟩ := hexp (t / a) hs_abs
  have hphi_pos : 0 < phiW W (t / a) := by linarith
  have ha_sq : a ^ 2 = varW W * (M : ℝ) := by
    dsimp only [a]; rw [mul_pow, hσ2, Real.sq_sqrt hMpos.le]
  have hs2_eq : (t / a) ^ 2 = t ^ 2 / (varW W * (M : ℝ)) := by rw [div_pow, ha_sq]
  have hs4_eq : (t / a) ^ 4 = t ^ 4 / ((varW W) ^ 2 * (M : ℝ) ^ 2) := by
    calc (t / a) ^ 4 = ((t / a) ^ 2) ^ 2 := by ring
      _ = (t ^ 2 / (varW W * (M : ℝ))) ^ 2 := by rw [hs2_eq]
      _ = t ^ 4 / ((varW W) ^ 2 * (M : ℝ) ^ 2) := by ring
  have hs6_eq : (t / a) ^ 6 = t ^ 6 / ((varW W) ^ 3 * (M : ℝ) ^ 3) := by
    calc (t / a) ^ 6 = ((t / a) ^ 2) ^ 3 := by ring
      _ = (t ^ 2 / (varW W * (M : ℝ))) ^ 3 := by rw [hs2_eq]
      _ = t ^ 6 / ((varW W) ^ 3 * (M : ℝ) ^ 3) := by ring
  let E : ℝ := (M : ℝ) * Real.log (phiW W (t / a)) + t ^ 2 / 2
  have hphiM : (phiW W (t / a)) ^ M = Real.exp (-(1 / 2) * t ^ 2) * Real.exp E := by
    rw [← Real.exp_add]
    have h1 : -(1 / 2) * t ^ 2 + E = Real.log (phiW W (t / a)) * (M : ℝ) := by dsimp [E]; ring
    rw [h1, Real.exp_mul, Real.exp_log hphi_pos, Real.rpow_natCast]
  have hE_eq : E = (M : ℝ) * (Real.log (phiW W (t / a)) + varW W / 2 * (t / a) ^ 2) := by
    dsimp only [E]; rw [hs2_eq]; field_simp [hσ2_pos.ne', hMpos.ne']
  have hE_abs_t2 : |E| ≤ t ^ 2 / 4 := by
    rw [hE_eq, abs_mul, abs_of_pos hMpos]
    calc (M : ℝ) * |Real.log (phiW W (t / a)) + varW W / 2 * (t / a) ^ 2|
        ≤ (M : ℝ) * (varW W / 4 * (t / a) ^ 2) := mul_le_mul_of_nonneg_left hquad_bd hMpos.le
      _ = t ^ 2 / 4 := by rw [hs2_eq]; field_simp [hσ2_pos.ne', hMpos.ne']
  have hE_abs_t4 : |E| ≤ K₀ / ((varW W) ^ 2 * (M : ℝ)) * t ^ 4 := by
    rw [hE_eq, abs_mul, abs_of_pos hMpos]
    calc (M : ℝ) * |Real.log (phiW W (t / a)) + varW W / 2 * (t / a) ^ 2|
        ≤ (M : ℝ) * (K₀ * (t / a) ^ 4) := mul_le_mul_of_nonneg_left hfourth hMpos.le
      _ = K₀ / ((varW W) ^ 2 * (M : ℝ)) * t ^ 4 := by
          rw [hs4_eq]; field_simp [hσ2_pos.ne', hMpos.ne']
  have hE_sub : |E - kurtosisW W / (24 * (M : ℝ)) * t ^ 4| ≤
      K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2) * t ^ 6 := by
    have hrew : E - kurtosisW W / (24 * (M : ℝ)) * t ^ 4 =
        (M : ℝ) * (Real.log (phiW W (t / a)) -
          (-(varW W / 2) * (t / a) ^ 2 + kurtosisW W * (varW W) ^ 2 / 24 * (t / a) ^ 4)) := by
      dsimp only [E]; rw [hs2_eq, hs4_eq]; field_simp [hσ2_pos.ne', hMpos.ne']; ring
    rw [hrew, abs_mul, abs_of_pos hMpos]
    calc (M : ℝ) * |Real.log (phiW W (t / a)) -
          (-(varW W / 2) * (t / a) ^ 2 + kurtosisW W * (varW W) ^ 2 / 24 * (t / a) ^ 4)|
        ≤ (M : ℝ) * (K₁ * (t / a) ^ 6) := mul_le_mul_of_nonneg_left hsixth hMpos.le
      _ = K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2) * t ^ 6 := by
          rw [hs6_eq]; field_simp [hσ2_pos.ne', hMpos.ne']
  have ht4 : t ^ 4 = |t| ^ 4 := by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
  have ht6 : t ^ 6 = |t| ^ 6 := by rw [show |t| ^ 6 = (|t| ^ 2) ^ 3 by ring, sq_abs]; ring
  have ht8 : t ^ 8 = |t| ^ 8 := by rw [show |t| ^ 8 = (|t| ^ 2) ^ 4 by ring, sq_abs]; ring
  have hexp_le : Real.exp (-(1 / 2) * t ^ 2) ≤ Real.exp (-(1 / 4) * t ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  -- Piece A
  have hA : |(phiW W (t / a)) ^ M -
      Real.exp (-(1 / 2) * t ^ 2) * (1 + kurtosisW W / (24 * (M : ℝ)) * t ^ 4)| ≤
      ((K₀ ^ 2 / (2 * (varW W) ^ 4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)) +
        (K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2)) * (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2))) := by
    rw [hphiM, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have htri : |Real.exp E - (1 + kurtosisW W / (24 * (M : ℝ)) * t ^ 4)| ≤
        |Real.exp E - (1 + E)| + |E - kurtosisW W / (24 * (M : ℝ)) * t ^ 4| := by
      rw [show Real.exp E - (1 + kurtosisW W / (24 * (M : ℝ)) * t ^ 4) =
          (Real.exp E - (1 + E)) + (E - kurtosisW W / (24 * (M : ℝ)) * t ^ 4) by ring]
      exact abs_add_le _ _
    have h1 : Real.exp (-(1 / 2) * t ^ 2) * |Real.exp E - (1 + E)| ≤
        (K₀ ^ 2 / (2 * (varW W) ^ 4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)) := by
      have hexpE := abs_exp_sub_one_sub_le E
      have hE2 : E ^ 2 ≤ (K₀ / ((varW W) ^ 2 * (M : ℝ)) * t ^ 4) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg E) hE_abs_t4 2
      have hexp_comb : Real.exp (-(1 / 2) * t ^ 2) * Real.exp |E| ≤ Real.exp (-(1 / 4) * t ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (-(1 / 2) * t ^ 2) * |Real.exp E - (1 + E)|
          ≤ Real.exp (-(1 / 2) * t ^ 2) * (E ^ 2 / 2 * Real.exp |E|) :=
            mul_le_mul_of_nonneg_left hexpE (Real.exp_pos _).le
        _ = (E ^ 2 / 2) * (Real.exp (-(1 / 2) * t ^ 2) * Real.exp |E|) := by ring
        _ ≤ ((K₀ / ((varW W) ^ 2 * (M : ℝ)) * t ^ 4) ^ 2 / 2) * Real.exp (-(1 / 4) * t ^ 2) :=
            mul_le_mul (by linarith) hexp_comb (by positivity) (by positivity)
        _ = (K₀ ^ 2 / (2 * (varW W) ^ 4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)) := by
            rw [← ht8]; ring
    have h2 : Real.exp (-(1 / 2) * t ^ 2) * |E - kurtosisW W / (24 * (M : ℝ)) * t ^ 4| ≤
        (K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2)) * (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2)) := by
      calc Real.exp (-(1 / 2) * t ^ 2) * |E - kurtosisW W / (24 * (M : ℝ)) * t ^ 4|
          ≤ Real.exp (-(1 / 4) * t ^ 2) * (K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2) * t ^ 6) :=
            mul_le_mul hexp_le hE_sub (abs_nonneg _) (Real.exp_pos _).le
        _ = (K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2)) * (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2)) := by
            rw [← ht6]; ring
    calc Real.exp (-(1 / 2) * t ^ 2) * |Real.exp E - (1 + kurtosisW W / (24 * (M : ℝ)) * t ^ 4)|
        ≤ Real.exp (-(1 / 2) * t ^ 2) * (|Real.exp E - (1 + E)| +
            |E - kurtosisW W / (24 * (M : ℝ)) * t ^ 4|) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2) * t ^ 2) * |Real.exp E - (1 + E)| +
          Real.exp (-(1 / 2) * t ^ 2) * |E - kurtosisW W / (24 * (M : ℝ)) * t ^ 4| := by ring
      _ ≤ _ := add_le_add h1 h2
  -- Piece B
  let P1 : ℝ := 1 + kurtosisW W / (24 * (M : ℝ)) * t ^ 4
  let c_arg : ℝ := 2 * Real.pi * y / a * t
  have hcos_bd : |Real.cos c_arg - (1 - 2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2)| ≤
      2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2) * t ^ 4 := by
    have ⟨⟨hlo, hhi⟩, _⟩ := cos_taylor_bounds c_arg
    have hsq_c : c_arg ^ 2 / 2 = 2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2 := by
      dsimp only [c_arg]; rw [mul_pow, div_pow, ha_sq]; ring
    have h4_c : c_arg ^ 4 / 24 = 2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2) * t ^ 4 := by
      have : c_arg ^ 4 = (c_arg ^ 2) ^ 2 := by ring
      rw [this]
      have hsq2 : c_arg ^ 2 = 4 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2 := by
        linear_combination 2 * hsq_c
      rw [hsq2]; ring
    rw [hsq_c] at hlo hhi
    rw [h4_c] at hhi
    rw [abs_of_nonneg hlo]; exact hhi
  have hsplit_pt :
      (phiW W (t / a)) ^ M * Real.cos c_arg - mainIntegrand t =
        ((phiW W (t / a)) ^ M - Real.exp (-(1 / 2) * t ^ 2) * P1) * Real.cos c_arg +
        Real.exp (-(1 / 2) * t ^ 2) * P1 *
          (Real.cos c_arg - (1 - 2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2)) -
        Real.exp (-(1 / 2) * t ^ 2) * (kurtosisW W / (24 * (M : ℝ)) * t ^ 4) *
          (2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2) := by
    dsimp only [mainIntegrand, P1]; ring
  rw [show 2 * Real.pi * y / a * t = c_arg from rfl, hsplit_pt]
  have htri3 : ∀ x1 x2 x3 : ℝ, |x1 + x2 - x3| ≤ |x1| + |x2| + |x3| := fun x1 x2 x3 => by
    have := abs_sub (x1 + x2) x3
    have := abs_add_le x1 x2
    linarith
  refine le_trans (htri3 _ _ _) ?_
  have hb1 : |((phiW W (t / a)) ^ M - Real.exp (-(1 / 2) * t ^ 2) * P1) * Real.cos c_arg| ≤
      ((K₀ ^ 2 / (2 * (varW W) ^ 4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)) +
        (K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2)) * (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2))) := by
    rw [abs_mul]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hA
  have hb2 : |Real.exp (-(1 / 2) * t ^ 2) * P1 *
      (Real.cos c_arg - (1 - 2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2))| ≤
      (2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
        (|t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2)) +
      (2 * Real.pi ^ 4 * y ^ 4 * |kurtosisW W| / (72 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
        (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hP1 : |P1| ≤ 1 + |kurtosisW W| / 24 * |t| ^ 4 := by
      dsimp only [P1]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_one, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 24 * (M : ℝ)), ht4,
        abs_of_nonneg (pow_nonneg (abs_nonneg t) 4)]
      have hleM : |kurtosisW W| / (24 * (M : ℝ)) ≤ |kurtosisW W| / 24 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
      linarith [mul_le_mul_of_nonneg_right hleM (pow_nonneg (abs_nonneg t) 4)]
    have hcos_bd' : |Real.cos c_arg - (1 - 2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2)| ≤
        2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2) * |t| ^ 4 := by
      rwa [ht4] at hcos_bd
    calc Real.exp (-(1 / 2) * t ^ 2) * |P1| *
          |Real.cos c_arg - (1 - 2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2)|
        ≤ Real.exp (-(1 / 4) * t ^ 2) * (1 + |kurtosisW W| / 24 * |t| ^ 4) *
          (2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2) * |t| ^ 4) :=
          mul_le_mul (mul_le_mul hexp_le hP1 (abs_nonneg _) (Real.exp_pos _).le)
            hcos_bd' (abs_nonneg _) (by positivity)
      _ = (2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
            (|t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2)) +
          (2 * Real.pi ^ 4 * y ^ 4 * |kurtosisW W| / (72 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
            (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)) := by ring
  have hb3 : |Real.exp (-(1 / 2) * t ^ 2) * (kurtosisW W / (24 * (M : ℝ)) * t ^ 4) *
      (2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2)| ≤
      (|kurtosisW W| * Real.pi ^ 2 * y ^ 2 / (12 * varW W * (M : ℝ) ^ 2)) *
        (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2)) := by
    have h1 : |kurtosisW W / (24 * (M : ℝ)) * t ^ 4| = |kurtosisW W| / (24 * (M : ℝ)) * t ^ 4 := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 24 * (M : ℝ)),
        abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
    have h2 : |2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2| =
        2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2 :=
      abs_of_nonneg (by positivity)
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), h1, h2]
    calc Real.exp (-(1 / 2) * t ^ 2) * (|kurtosisW W| / (24 * (M : ℝ)) * t ^ 4) *
          (2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2)
        ≤ Real.exp (-(1 / 4) * t ^ 2) * (|kurtosisW W| / (24 * (M : ℝ)) * t ^ 4) *
          (2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le (by positivity)) (by positivity)
      _ = (|kurtosisW W| * Real.pi ^ 2 * y ^ 2 / (12 * varW W * (M : ℝ) ^ 2)) *
          (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2)) := by rw [← ht6]; ring
  linarith

lemma sq_le_one_add_pow_four (y : ℝ) : y ^ 2 ≤ 1 + y ^ 4 := by
  nlinarith [sq_nonneg (y ^ 2 - 1)]

/-- **Master Quantitative Local Central Limit Theorem (`O(M₂⁻¹)` expansion with global `O((1 + y⁴)/M₂²)`
remainder)** for EVERY `PlaquetteWeight W`:
there exists `C > 0` such that for ALL `M ≥ 2` and ALL `y : ℝ`,
`|scaledRho W M y - (1 + (kurtosisW W / 8 - 2 π² / varW W * y²) / M)| ≤ C * (1 + y⁴) / M²`. -/
theorem scaledRho_first_order_bound (W : PlaquetteWeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ y : ℝ,
      |scaledRho W M y - (1 + (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * y ^ 2) / (M : ℝ))| ≤
        C * (1 + y ^ 4) / (M : ℝ) ^ 2 := by
  obtain ⟨δ, K₀, K₁, hδ_pos, hK₀_pos, hK₁_pos, hexp⟩ := exists_log_phiW_expansion W
  obtain ⟨η, hη0, hη1, houter⟩ := exists_phiW_outer_bound W hδ_pos
  obtain ⟨C_out_raw, hCout_pos, hCout⟩ := exists_sqrt_mul_pow_le_div_sq hη0 hη1
  have hZ := Z0_pos W
  have hσ := sigmaW_pos W
  have hσ2 : (sigmaW W) ^ 2 = varW W := sigmaW_sq W
  have hσ2_pos : 0 < varW W := varW_pos W
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hL2 : Integrable (fun s : ℝ => (phiW W s) ^ 2) volume := by
    have hrew : (fun s : ℝ => (phiW W s) ^ 2) = fun s => (1 / (Z0 W) ^ 2) * (modeCoeff W s) ^ 2 := by
      ext s; unfold phiW; ring
    rw [hrew]; exact (integrable_modeCoeff_sq W).const_mul _
  -- Precompute Gaussian moment integrals for dominating terms on `ℝ`
  let I4 : ℝ := ∫ t : ℝ, |t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2)
  let I6 : ℝ := ∫ t : ℝ, |t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2)
  let I8 : ℝ := ∫ t : ℝ, |t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)
  let I2 : ℝ := ∫ t : ℝ, |t| ^ 2 * Real.exp (-(1 / 4) * t ^ 2)
  let I10 : ℝ := ∫ t : ℝ, |t| ^ 10 * Real.exp (-(1 / 4) * t ^ 2)
  have hI_int : ∀ n : ℕ, Integrable (fun t : ℝ => |t| ^ n * Real.exp (-(1 / 4) * t ^ 2)) volume :=
    fun n => integrable_abs_pow_mul_exp_neg_mul_sq (by norm_num) n
  have hI_nn : ∀ n : ℕ, 0 ≤ ∫ t : ℝ, |t| ^ n * Real.exp (-(1 / 4) * t ^ 2) := fun n =>
    integral_nonneg fun t => mul_nonneg (pow_nonneg (abs_nonneg t) n) (Real.exp_pos _).le
  -- Also `L²` norm of `phiW W`
  let L2norm : ℝ := ∫ s : ℝ, (phiW W s) ^ 2
  have hL2_nn : 0 ≤ L2norm := integral_nonneg fun s => sq_nonneg _
  -- Constants for each of the 4 error pieces:
  -- Piece 1 (outer `|s| ≥ δ`): `≤ (σ / √(2π)) * L2norm * C_out_raw / M²`
  let C1 : ℝ := sigmaW W / Real.sqrt (2 * Real.pi) * L2norm * C_out_raw
  -- Piece 2 (inner `|t| ≤ δ σ √M`, replacing `phiW^M` by `e^{-t²/2}(1 + γ₄ t⁴ / (24 M))`):
  -- `|e^{E} - (1 + γ₄ t⁴/(24M))| e^{-t²/2} ≤ (K₀²/(2 σ⁸) t⁸ + K₁/σ⁶ t⁶) e^{-t²/4} / M²`
  let C2 : ℝ := (1 / Real.sqrt (2 * Real.pi)) *
    ((K₀ ^ 2 / (2 * (varW W) ^ 4)) * I8 + (K₁ / (varW W) ^ 3) * I6)
  -- Piece 3 (inner `|t| ≤ δ σ √M`, replacing `cos(2π y t / (σ√M))` by `1 - 2π² y² t² / (σ² M)`):
  -- Remainder `≤ (2π⁴ / (3 σ⁴)) * y⁴ * t⁴ / M² * (1 + |γ₄| t⁴ / 24) * e^{-t²/2}` plus cross term
  -- `(γ₄ t⁴/(24M)) * (2π² y² t²/(σ² M)) * e^{-t²/2}`
  let C3a : ℝ := (1 / Real.sqrt (2 * Real.pi)) *
    ((2 * Real.pi ^ 4 / (3 * (varW W) ^ 2)) * (I4 + (|kurtosisW W| / 24) * I8))
  let C3b : ℝ := (1 / Real.sqrt (2 * Real.pi)) *
    ((|kurtosisW W| * Real.pi ^ 2 / (12 * varW W)) * I6)
  -- Piece 4 (Gaussian tail `|t| > δ σ √M` of `e^{-t²/2}(1 + γ₄ t⁴/(24M) - 2π² y² t²/(σ² M))`):
  -- On `|t| > δ σ √M`, `1 ≤ t⁴ / ((δ σ)⁴ M²)`, so integral `≤ C4a / M² + C4b * y² / M²`
  let D4 : ℝ := (δ * sigmaW W) ^ 4
  have hD4_pos : 0 < D4 := by positivity
  let C4a : ℝ := (1 / Real.sqrt (2 * Real.pi)) * ((I4 + (|kurtosisW W| / 24) * I8) / D4)
  let C4b : ℝ := (1 / Real.sqrt (2 * Real.pi)) * ((2 * Real.pi ^ 2 / varW W) * I6 / D4)
  -- Combine `y² ≤ 1 + y⁴` into total constant `C = C1 + C2 + C3a + C3b + C4a + C4b + 1`
  let C : ℝ := C1 + C2 + C3a + C3b + C4a + C4b + 1
  have hC_pos : 0 < C := by
    have hC1 : 0 ≤ C1 := by positivity
    have hC2 : 0 ≤ C2 := mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (by positivity) (hI_nn 8)) (mul_nonneg (by positivity) (hI_nn 6)))
    have hC3a : 0 ≤ C3a := mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (add_nonneg (hI_nn 4) (mul_nonneg (by positivity) (hI_nn 8))))
    have hC3b : 0 ≤ C3b := mul_nonneg (by positivity) (mul_nonneg (by positivity) (hI_nn 6))
    have hC4a : 0 ≤ C4a := mul_nonneg (by positivity)
      (div_nonneg (add_nonneg (hI_nn 4) (mul_nonneg (by positivity) (hI_nn 8))) hD4_pos.le)
    have hC4b : 0 ≤ C4b := mul_nonneg (by positivity)
      (div_nonneg (mul_nonneg (by positivity) (hI_nn 6)) hD4_pos.le)
    linarith
  refine ⟨C, hC_pos, fun M hM y => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hsqrtM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hscale_pos : 0 < sigmaW W * Real.sqrt (M : ℝ) := mul_pos hσ hsqrtM
  -- Step 1: Write `scaledRho W M y` as `(σ√M / √(2π)) ∫ phiW(s)^M cos(2π s y) ds`
  have hscaled_eq : scaledRho W M y =
      (sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi)) *
        ∫ s : ℝ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y) := by
    unfold scaledRho
    rw [rho_eq_fourier_integral W hM y]
    have hrew : ∀ s : ℝ, (modeCoeff W s) ^ M * Real.cos (2 * Real.pi * s * y) =
        (Z0 W) ^ M * ((phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)) := by
      intro s; unfold phiW; rw [div_pow]; field_simp [(pow_pos hZ M).ne']
    simp_rw [hrew, integral_const_mul]
    rw [← mul_assoc]; congr 1
    field_simp [h2pi_pos.ne', (pow_pos hZ M).ne']
  -- Integrability of `s ↦ phiW(s)^M * cos(2π s y)`
  have hPhi_int : Integrable (fun s : ℝ => (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)) volume := by
    refine hL2.mono' (((phiW_continuous W).pow M).mul
      (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hle1 : |phiW W s| ^ M ≤ |phiW W s| ^ 2 := by
      have : |phiW W s| ^ M = |phiW W s| ^ (M - 2) * |phiW W s| ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_phiW_le_one W s))
    rw [sq_abs] at hle1
    calc |phiW W s| ^ M * |Real.cos (2 * Real.pi * s * y)|
        ≤ |phiW W s| ^ M * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg (abs_nonneg _) _)
      _ = |phiW W s| ^ M := mul_one _
      _ ≤ (phiW W s) ^ 2 := hle1
  -- Step 2: Split the `s`-integral into `S_in = Icc (-δ) δ` and `S_out = S_inᶜ`
  let S_in : Set ℝ := Set.Icc (-δ) δ
  have hSin_m : MeasurableSet S_in := measurableSet_Icc
  have hsplit : (∫ s : ℝ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)) =
      (∫ s in S_in, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)) +
      (∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)) :=
    (MeasureTheory.integral_add_compl hSin_m hPhi_int).symm
  -- Step 3: Bound the outer piece `|s| > δ`
  have h_out_bd : |(sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi)) *
      ∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)| ≤ C1 / (M : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hint_le : |∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)| ≤
        η ^ (M - 2) * L2norm := by
      refine le_trans (MeasureTheory.abs_integral_le_integral_abs) ?_
      have hdom : IntegrableOn (fun s : ℝ => η ^ (M - 2) * (phiW W s) ^ 2) S_inᶜ volume :=
        (hL2.const_mul _).integrableOn
      have hle_compl : ∫ s in S_inᶜ, |(phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)| ≤
          ∫ s in S_inᶜ, η ^ (M - 2) * (phiW W s) ^ 2 := by
        refine setIntegral_mono_on hPhi_int.abs.integrableOn hdom hSin_m.compl fun s hs => ?_
        have hδ_le : δ ≤ |s| := by
          simp only [S_in, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hs
          rcases hs with h1 | h2
          · exact le_trans (by linarith) (neg_le_abs s)
          · exact le_trans h2.le (le_abs_self s)
        have hηs : |phiW W s| ≤ η := houter s hδ_le
        rw [abs_mul, abs_pow]
        have hpow : |phiW W s| ^ M = |phiW W s| ^ (M - 2) * (phiW W s) ^ 2 := by
          rw [← sq_abs, ← pow_add]; congr 1; omega
        rw [hpow]
        calc |phiW W s| ^ (M - 2) * (phiW W s) ^ 2 * |Real.cos (2 * Real.pi * s * y)|
            ≤ |phiW W s| ^ (M - 2) * (phiW W s) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
          _ = |phiW W s| ^ (M - 2) * (phiW W s) ^ 2 := mul_one _
          _ ≤ η ^ (M - 2) * (phiW W s) ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hηs _) (sq_nonneg _)
      have hle_univ : ∫ s in S_inᶜ, η ^ (M - 2) * (phiW W s) ^ 2 ≤
          ∫ s : ℝ, η ^ (M - 2) * (phiW W s) ^ 2 :=
        setIntegral_le_integral (hL2.const_mul _)
          (Filter.Eventually.of_forall fun s => mul_nonneg (pow_nonneg hη0 _) (sq_nonneg _))
      have hRHS : (∫ s : ℝ, η ^ (M - 2) * (phiW W s) ^ 2) = η ^ (M - 2) * L2norm :=
        integral_const_mul _ _
      exact le_trans hle_compl (hle_univ.trans_eq hRHS)
    have hCoutM := hCout M hM
    dsimp only [C1]
    calc sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) *
          |∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)|
        ≤ sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) * (η ^ (M - 2) * L2norm) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = sigmaW W / Real.sqrt (2 * Real.pi) * L2norm * (Real.sqrt (M : ℝ) * η ^ (M - 2)) := by ring
      _ ≤ sigmaW W / Real.sqrt (2 * Real.pi) * L2norm * (C_out_raw / (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hCoutM (by positivity)
      _ = sigmaW W / Real.sqrt (2 * Real.pi) * L2norm * C_out_raw / (M : ℝ) ^ 2 := by ring
  -- Step 4: Change variables `t = σ √M s` on `S_in = [-δ, δ]`, i.e., `T_in = [-δ σ √M, δ σ √M]`
  let a : ℝ := sigmaW W * Real.sqrt (M : ℝ)
  let R : ℝ := δ * a
  let T_in : Set ℝ := Set.Icc (-R) R
  have hTin_m : MeasurableSet T_in := measurableSet_Icc
  have hchange : a * (∫ s in S_in, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)) =
      ∫ t in T_in, (phiW W (t / a)) ^ M * Real.cos (2 * Real.pi * y / a * t) := by
    have ha_ne : a ≠ 0 := hscale_pos.ne'
    dsimp only [S_in, T_in]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hδ_pos] : -δ ≤ δ),
      ← intervalIntegral.integral_of_le (by linarith [mul_pos hδ_pos hscale_pos] : -R ≤ R)]
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun s : ℝ => (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y))
      (a := -R) (b := R) (c := a) ha_ne
    have hlo : -R / a = -δ := by dsimp only [R]; field_simp [ha_ne]
    have hhi : R / a = δ := by dsimp only [R]; field_simp [ha_ne]
    rw [hlo, hhi, smul_eq_mul] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 2; ring
  -- Step 5: Exact evaluation of the Gaussian main term on all of `ℝ`
  let mainIntegrand : ℝ → ℝ := fun t =>
    Real.exp (-(1 / 2) * t ^ 2) *
      (1 + kurtosisW W / (24 * (M : ℝ)) * t ^ 4 - 2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2)
  have hmain_int : Integrable mainIntegrand volume := by
    have hrew : mainIntegrand = fun t =>
        Real.exp (-(1 / 2) * t ^ 2) +
        (kurtosisW W / (24 * (M : ℝ))) * (t ^ 4 * Real.exp (-(1 / 2) * t ^ 2)) -
        (2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ))) * (t ^ 2 * Real.exp (-(1 / 2) * t ^ 2)) := by
      ext t; dsimp only [mainIntegrand]; ring
    rw [hrew]
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).add
      ((integrable_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) 4).const_mul _)).sub
      ((integrable_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) 2).const_mul _)
  have hmain_eval : (1 / Real.sqrt (2 * Real.pi)) * (∫ t : ℝ, mainIntegrand t) =
      1 + (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * y ^ 2) / (M : ℝ) := by
    have hf0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have hf4 : Integrable (fun t : ℝ =>
        (kurtosisW W / (24 * (M : ℝ))) * (t ^ 4 * Real.exp (-(1 / 2) * t ^ 2))) volume :=
      (integrable_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) 4).const_mul _
    have hf2 : Integrable (fun t : ℝ =>
        (2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ))) * (t ^ 2 * Real.exp (-(1 / 2) * t ^ 2))) volume :=
      (integrable_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) 2).const_mul _
    have hf04 : Integrable (fun t : ℝ =>
        Real.exp (-(1 / 2) * t ^ 2) +
          (kurtosisW W / (24 * (M : ℝ))) * (t ^ 4 * Real.exp (-(1 / 2) * t ^ 2))) volume := hf0.add hf4
    have hrew : ∀ t : ℝ, mainIntegrand t =
        (Real.exp (-(1 / 2) * t ^ 2) +
          (kurtosisW W / (24 * (M : ℝ))) * (t ^ 4 * Real.exp (-(1 / 2) * t ^ 2))) -
        (2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ))) * (t ^ 2 * Real.exp (-(1 / 2) * t ^ 2)) := by
      intro t; dsimp only [mainIntegrand]; ring
    simp_rw [hrew]
    rw [integral_sub hf04 hf2, integral_add hf0 hf4, integral_const_mul, integral_const_mul]
    have ⟨hm0, hm2, hm4⟩ := gaussian_moments_std
    rw [hm0, hm2, hm4]
    field_simp [h2pi_pos.ne', hσ2_pos.ne', hMpos.ne']; ring
  -- Step 6: Bound the Gaussian tail on `T_inᶜ` (`|t| > δ σ √M`)
  have h_tail_bd : |(1 / Real.sqrt (2 * Real.pi)) * ∫ t in T_inᶜ, mainIntegrand t| ≤
      (C4a + C4b * y ^ 2) / (M : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hle_int : |∫ t in T_inᶜ, mainIntegrand t| ≤
        ((I4 + |kurtosisW W| / 24 * I8) / D4 + (2 * Real.pi ^ 2 / varW W * I6 / D4) * y ^ 2) /
          (M : ℝ) ^ 2 := by
      refine le_trans MeasureTheory.abs_integral_le_integral_abs ?_
      let dom : ℝ → ℝ := fun t =>
        ((1 / (D4 * (M : ℝ) ^ 2)) * (|t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2)) +
          (|kurtosisW W| / (24 * D4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2))) +
        (2 * Real.pi ^ 2 * y ^ 2 / (varW W * D4 * (M : ℝ) ^ 2)) *
          (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2))
      have hdom_int : Integrable dom volume :=
        (((hI_int 4).const_mul _).add ((hI_int 8).const_mul _)).add ((hI_int 6).const_mul _)
      have h1 : ∫ t in T_inᶜ, |mainIntegrand t| ≤ ∫ t in T_inᶜ, dom t := by
        refine setIntegral_mono_on hmain_int.abs.integrableOn hdom_int.integrableOn hTin_m.compl
          fun t ht => ?_
        have ht_gt : R ≤ |t| := by
          simp only [T_in, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
          rcases ht with h1 | h2
          · exact le_trans (by linarith) (neg_le_abs t)
          · exact le_trans h2.le (le_abs_self t)
        have hR4 : D4 * (M : ℝ) ^ 2 ≤ |t| ^ 4 := by
          have hR4_eq : R ^ 4 = D4 * (M : ℝ) ^ 2 := by
            dsimp only [R, a, D4]
            have hsqM : (Real.sqrt (M : ℝ)) ^ 4 = (M : ℝ) ^ 2 := by
              rw [show (Real.sqrt (M : ℝ)) ^ 4 = ((Real.sqrt (M : ℝ)) ^ 2) ^ 2 by ring,
                Real.sq_sqrt hMpos.le]
            calc (δ * (sigmaW W * Real.sqrt (M : ℝ))) ^ 4
                = (δ * sigmaW W) ^ 4 * (Real.sqrt (M : ℝ)) ^ 4 := by ring
              _ = (δ * sigmaW W) ^ 4 * (M : ℝ) ^ 2 := by rw [hsqM]
          rw [← hR4_eq]
          exact pow_le_pow_left₀ (by positivity) ht_gt 4
        have hone_le : 1 ≤ |t| ^ 4 / (D4 * (M : ℝ) ^ 2) :=
          (one_le_div (by positivity)).mpr hR4
        have hexp_le : Real.exp (-(1 / 2) * t ^ 2) ≤ Real.exp (-(1 / 4) * t ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
        dsimp only [mainIntegrand, dom]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have htri : |1 + kurtosisW W / (24 * (M : ℝ)) * t ^ 4 -
            2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2| ≤
            1 + |kurtosisW W| / 24 * |t| ^ 4 + 2 * Real.pi ^ 2 * y ^ 2 / varW W * |t| ^ 2 := by
          have h1' := abs_sub (1 + kurtosisW W / (24 * (M : ℝ)) * t ^ 4)
            (2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2)
          have h2' := abs_add_le (1 : ℝ) (kurtosisW W / (24 * (M : ℝ)) * t ^ 4)
          have habs1 : |(1 : ℝ)| = 1 := abs_one
          have ht4 : t ^ 4 = |t| ^ 4 := by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
          have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          have habs2 : |kurtosisW W / (24 * (M : ℝ)) * t ^ 4| ≤ |kurtosisW W| / 24 * |t| ^ 4 := by
            rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 24 * (M : ℝ)), ht4,
              abs_of_nonneg (pow_nonneg (abs_nonneg t) 4)]
            have hleM : |kurtosisW W| / (24 * (M : ℝ)) ≤ |kurtosisW W| / 24 :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
            exact mul_le_mul_of_nonneg_right hleM (pow_nonneg (abs_nonneg t) 4)
          have habs3 : |2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2| ≤
              2 * Real.pi ^ 2 * y ^ 2 / varW W * |t| ^ 2 := by
            rw [abs_of_nonneg (by positivity), ht2]
            have hleM : 2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) ≤
                2 * Real.pi ^ 2 * y ^ 2 / varW W :=
              div_le_div_of_nonneg_left (by positivity) hσ2_pos (by nlinarith)
            exact mul_le_mul_of_nonneg_right hleM (pow_nonneg (abs_nonneg t) 2)
          linarith
        have hstep : Real.exp (-(1 / 2) * t ^ 2) *
            |1 + kurtosisW W / (24 * (M : ℝ)) * t ^ 4 -
              2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2| ≤
            Real.exp (-(1 / 4) * t ^ 2) *
              ((1 + |kurtosisW W| / 24 * |t| ^ 4 + 2 * Real.pi ^ 2 * y ^ 2 / varW W * |t| ^ 2) *
                (|t| ^ 4 / (D4 * (M : ℝ) ^ 2))) := by
          calc Real.exp (-(1 / 2) * t ^ 2) *
                |1 + kurtosisW W / (24 * (M : ℝ)) * t ^ 4 -
                  2 * Real.pi ^ 2 * y ^ 2 / (varW W * (M : ℝ)) * t ^ 2|
              ≤ Real.exp (-(1 / 4) * t ^ 2) *
                (1 + |kurtosisW W| / 24 * |t| ^ 4 + 2 * Real.pi ^ 2 * y ^ 2 / varW W * |t| ^ 2) :=
                mul_le_mul hexp_le htri (abs_nonneg _) (Real.exp_pos _).le
            _ ≤ Real.exp (-(1 / 4) * t ^ 2) *
                ((1 + |kurtosisW W| / 24 * |t| ^ 4 + 2 * Real.pi ^ 2 * y ^ 2 / varW W * |t| ^ 2) *
                  (|t| ^ 4 / (D4 * (M : ℝ) ^ 2))) := by
                apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                exact le_mul_of_one_le_right (by positivity) hone_le
        refine le_trans hstep (le_of_eq ?_)
        ring
      have h2 : ∫ t in T_inᶜ, dom t ≤ ∫ t : ℝ, dom t :=
        setIntegral_le_integral hdom_int (Filter.Eventually.of_forall fun t => by dsimp [dom]; positivity)
      have h3 : ∫ t : ℝ, dom t =
          ((I4 + |kurtosisW W| / 24 * I8) / D4 + (2 * Real.pi ^ 2 / varW W * I6 / D4) * y ^ 2) /
            (M : ℝ) ^ 2 := by
        have hd4 : Integrable (fun t : ℝ =>
            (1 / (D4 * (M : ℝ) ^ 2)) * (|t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2))) volume :=
          (hI_int 4).const_mul _
        have hd8 : Integrable (fun t : ℝ =>
            (|kurtosisW W| / (24 * D4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2))) volume :=
          (hI_int 8).const_mul _
        have hd6 : Integrable (fun t : ℝ =>
            (2 * Real.pi ^ 2 * y ^ 2 / (varW W * D4 * (M : ℝ) ^ 2)) *
              (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2))) volume :=
          (hI_int 6).const_mul _
        have hd48 : Integrable (fun t : ℝ =>
            (1 / (D4 * (M : ℝ) ^ 2)) * (|t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2)) +
              (|kurtosisW W| / (24 * D4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2))) volume :=
          hd4.add hd8
        change ∫ t : ℝ,
          ((1 / (D4 * (M : ℝ) ^ 2)) * (|t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2)) +
            (|kurtosisW W| / (24 * D4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2))) +
          (2 * Real.pi ^ 2 * y ^ 2 / (varW W * D4 * (M : ℝ) ^ 2)) *
            (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2)) = _
        rw [integral_add hd48 hd6, integral_add hd4 hd8,
          integral_const_mul, integral_const_mul, integral_const_mul]
        dsimp only [I4, I6, I8]
        field_simp [hD4_pos.ne', hMpos.ne', hσ2_pos.ne']
      linarith
    dsimp only [C4a, C4b]
    calc (1 / Real.sqrt (2 * Real.pi)) * |∫ t in T_inᶜ, mainIntegrand t|
        ≤ (1 / Real.sqrt (2 * Real.pi)) *
          (((I4 + |kurtosisW W| / 24 * I8) / D4 + (2 * Real.pi ^ 2 / varW W * I6 / D4) * y ^ 2) /
            (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hle_int (by positivity)
      _ = ((1 / Real.sqrt (2 * Real.pi)) * ((I4 + |kurtosisW W| / 24 * I8) / D4) +
          (1 / Real.sqrt (2 * Real.pi)) * (2 * Real.pi ^ 2 / varW W * I6 / D4) * y ^ 2) /
            (M : ℝ) ^ 2 := by ring
  -- Step 7: Bound the inner difference on `T_in = [-R, R]`
  have h_in_bd : |(1 / Real.sqrt (2 * Real.pi)) *
      ((∫ t in T_in, (phiW W (t / a)) ^ M * Real.cos (2 * Real.pi * y / a * t)) -
        (∫ t in T_in, mainIntegrand t))| ≤
      (C2 + C3a * y ^ 4 + C3b * y ^ 2) / (M : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hPhi_Tin : IntegrableOn (fun t : ℝ => (phiW W (t / a)) ^ M * Real.cos (2 * Real.pi * y / a * t))
        T_in volume := by
      refine Continuous.integrableOn_Icc ?_
      exact (((phiW_continuous W).comp (continuous_id.div_const a)).pow M).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [← MeasureTheory.integral_sub hPhi_Tin hmain_int.integrableOn]
    let domIn : ℝ → ℝ := fun t =>
      ((K₀ ^ 2 / (2 * (varW W) ^ 4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)) +
        (K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2)) * (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2))) +
      ((2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
          (|t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2)) +
        (2 * Real.pi ^ 4 * y ^ 4 * |kurtosisW W| / (72 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
          (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2))) +
      (|kurtosisW W| * Real.pi ^ 2 * y ^ 2 / (12 * varW W * (M : ℝ) ^ 2)) *
        (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2))
    have hdomIn_int : Integrable domIn volume :=
      ((((hI_int 8).const_mul _).add ((hI_int 6).const_mul _)).add
        (((hI_int 4).const_mul _).add ((hI_int 8).const_mul _))).add ((hI_int 6).const_mul _)
    have hle_pt : ∀ t ∈ T_in,
        |(phiW W (t / a)) ^ M * Real.cos (2 * Real.pi * y / a * t) - mainIntegrand t| ≤ domIn t :=
      fun t ht => scaledRho_inner_pointwise_bound W hδ_pos hK₀_pos hK₁_pos hexp hM y t ht
    have h_int_bd : |∫ t in T_in,
        ((phiW W (t / a)) ^ M * Real.cos (2 * Real.pi * y / a * t) - mainIntegrand t)| ≤
        ∫ t : ℝ, domIn t :=
      le_trans MeasureTheory.abs_integral_le_integral_abs
        (le_trans (setIntegral_mono_on (hPhi_Tin.sub hmain_int.integrableOn).abs
          hdomIn_int.integrableOn hTin_m hle_pt)
          (setIntegral_le_integral hdomIn_int (Filter.Eventually.of_forall fun t => by dsimp [domIn]; positivity)))
    have hdomIn_eval : (1 / Real.sqrt (2 * Real.pi)) * (∫ t : ℝ, domIn t) =
        (C2 + C3a * y ^ 4 + C3b * y ^ 2) / (M : ℝ) ^ 2 := by
      have hIntEq : ∫ t : ℝ, domIn t =
          ((K₀ ^ 2 / (2 * (varW W) ^ 4 * (M : ℝ) ^ 2)) * I8 +
            (K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2)) * I6) +
          ((2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2)) * I4 +
            (2 * Real.pi ^ 4 * y ^ 4 * |kurtosisW W| / (72 * (varW W) ^ 2 * (M : ℝ) ^ 2)) * I8) +
          (|kurtosisW W| * Real.pi ^ 2 * y ^ 2 / (12 * varW W * (M : ℝ) ^ 2)) * I6 := by
        have hi1 : Integrable (fun t : ℝ =>
            (K₀ ^ 2 / (2 * (varW W) ^ 4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2))) volume :=
          (hI_int 8).const_mul _
        have hi2 : Integrable (fun t : ℝ =>
            (K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2)) * (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2))) volume :=
          (hI_int 6).const_mul _
        have hi3 : Integrable (fun t : ℝ =>
            (2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
              (|t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2))) volume :=
          (hI_int 4).const_mul _
        have hi4 : Integrable (fun t : ℝ =>
            (2 * Real.pi ^ 4 * y ^ 4 * |kurtosisW W| / (72 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
              (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2))) volume :=
          (hI_int 8).const_mul _
        have hi5 : Integrable (fun t : ℝ =>
            (|kurtosisW W| * Real.pi ^ 2 * y ^ 2 / (12 * varW W * (M : ℝ) ^ 2)) *
              (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2))) volume :=
          (hI_int 6).const_mul _
        have hi12 : Integrable (fun t : ℝ =>
            (K₀ ^ 2 / (2 * (varW W) ^ 4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)) +
              (K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2)) * (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2))) volume :=
          hi1.add hi2
        have hi34 : Integrable (fun t : ℝ =>
            (2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
                (|t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2)) +
              (2 * Real.pi ^ 4 * y ^ 4 * |kurtosisW W| / (72 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
                (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2))) volume :=
          hi3.add hi4
        have hi1234 : Integrable (fun t : ℝ =>
            ((K₀ ^ 2 / (2 * (varW W) ^ 4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)) +
              (K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2)) * (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2))) +
            ((2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
                (|t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2)) +
              (2 * Real.pi ^ 4 * y ^ 4 * |kurtosisW W| / (72 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
                (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)))) volume :=
          hi12.add hi34
        change ∫ t : ℝ,
          (((K₀ ^ 2 / (2 * (varW W) ^ 4 * (M : ℝ) ^ 2)) * (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)) +
            (K₁ / ((varW W) ^ 3 * (M : ℝ) ^ 2)) * (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2))) +
          ((2 * Real.pi ^ 4 * y ^ 4 / (3 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
              (|t| ^ 4 * Real.exp (-(1 / 4) * t ^ 2)) +
            (2 * Real.pi ^ 4 * y ^ 4 * |kurtosisW W| / (72 * (varW W) ^ 2 * (M : ℝ) ^ 2)) *
              (|t| ^ 8 * Real.exp (-(1 / 4) * t ^ 2)))) +
          (|kurtosisW W| * Real.pi ^ 2 * y ^ 2 / (12 * varW W * (M : ℝ) ^ 2)) *
            (|t| ^ 6 * Real.exp (-(1 / 4) * t ^ 2)) = _
        rw [integral_add hi1234 hi5, integral_add hi12 hi34, integral_add hi1 hi2, integral_add hi3 hi4,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hIntEq]
      dsimp only [C2, C3a, C3b]
      field_simp [h2pi_pos.ne', hσ2_pos.ne', hMpos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left h_int_bd (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi))]
  -- Step 8: Assemble all pieces via triangle inequality and `y² ≤ 1 + y⁴`
  have hmain_split : ∫ t : ℝ, mainIntegrand t =
      (∫ t in T_in, mainIntegrand t) + (∫ t in T_inᶜ, mainIntegrand t) :=
    (MeasureTheory.integral_add_compl hTin_m hmain_int).symm
  have htotal : scaledRho W M y - (1 + (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * y ^ 2) / (M : ℝ)) =
      (1 / Real.sqrt (2 * Real.pi)) *
        ((∫ t in T_in, (phiW W (t / a)) ^ M * Real.cos (2 * Real.pi * y / a * t)) -
          (∫ t in T_in, mainIntegrand t)) -
      (1 / Real.sqrt (2 * Real.pi)) * (∫ t in T_inᶜ, mainIntegrand t) +
      (sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi)) *
        (∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)) := by
    rw [hscaled_eq, hsplit, mul_add, ← hmain_eval, hmain_split]
    have ha_div : sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) *
        ∫ s in S_in, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y) =
        (1 / Real.sqrt (2 * Real.pi)) *
          ∫ t in T_in, (phiW W (t / a)) ^ M * Real.cos (2 * Real.pi * y / a * t) := by
      rw [← hchange]; dsimp only [a]; ring
    rw [ha_div]; ring
  rw [htotal]
  have htri : ∀ u1 u2 u3 : ℝ, |u1 - u2 + u3| ≤ |u1| + |u2| + |u3| := fun u1 u2 u3 => by
    have := abs_add_le (u1 - u2) u3
    have := abs_sub u1 u2
    linarith
  have hy2_le : y ^ 2 ≤ 1 + y ^ 4 := sq_le_one_add_pow_four y
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2_nn : 0 ≤ C2 := mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by positivity) (hI_nn 8)) (mul_nonneg (by positivity) (hI_nn 6)))
  have hC3a_nn : 0 ≤ C3a := mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (add_nonneg (hI_nn 4) (mul_nonneg (by positivity) (hI_nn 8))))
  have hC3b_nn : 0 ≤ C3b := mul_nonneg (by positivity) (mul_nonneg (by positivity) (hI_nn 6))
  have hC4a_nn : 0 ≤ C4a := mul_nonneg (by positivity)
    (div_nonneg (add_nonneg (hI_nn 4) (mul_nonneg (by positivity) (hI_nn 8))) hD4_pos.le)
  have hC4b_nn : 0 ≤ C4b := mul_nonneg (by positivity)
    (div_nonneg (mul_nonneg (by positivity) (hI_nn 6)) hD4_pos.le)
  have hsum_le : (C2 + C3a * y ^ 4 + C3b * y ^ 2) + (C4a + C4b * y ^ 2) + C1 ≤ C * (1 + y ^ 4) := by
    have h1 : C3b * y ^ 2 ≤ C3b * (1 + y ^ 4) := mul_le_mul_of_nonneg_left hy2_le hC3b_nn
    have h2 : C4b * y ^ 2 ≤ C4b * (1 + y ^ 4) := mul_le_mul_of_nonneg_left hy2_le hC4b_nn
    have hy4_nn : 0 ≤ y ^ 4 := by positivity
    have h3 : 0 ≤ (C1 + C2 + C4a + 1) * y ^ 4 := by positivity
    dsimp only [C]
    linarith
  calc |(1 / Real.sqrt (2 * Real.pi)) *
          ((∫ t in T_in, (phiW W (t / a)) ^ M * Real.cos (2 * Real.pi * y / a * t)) -
            (∫ t in T_in, mainIntegrand t)) -
        (1 / Real.sqrt (2 * Real.pi)) * (∫ t in T_inᶜ, mainIntegrand t) +
        (sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi)) *
          (∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y))|
      ≤ |(1 / Real.sqrt (2 * Real.pi)) *
          ((∫ t in T_in, (phiW W (t / a)) ^ M * Real.cos (2 * Real.pi * y / a * t)) -
            (∫ t in T_in, mainIntegrand t))| +
        |(1 / Real.sqrt (2 * Real.pi)) * (∫ t in T_inᶜ, mainIntegrand t)| +
        |(sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi)) *
          (∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y))| := htri _ _ _
    _ ≤ (C2 + C3a * y ^ 4 + C3b * y ^ 2) / (M : ℝ) ^ 2 + (C4a + C4b * y ^ 2) / (M : ℝ) ^ 2 +
          C1 / (M : ℝ) ^ 2 := add_le_add (add_le_add h_in_bd h_tail_bd) h_out_bd
    _ = ((C2 + C3a * y ^ 4 + C3b * y ^ 2) + (C4a + C4b * y ^ 2) + C1) / (M : ℝ) ^ 2 := by ring
    _ ≤ C * (1 + y ^ 4) / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right hsum_le (sq_nonneg _)

/-- Uniform global upper bound `|scaledRho W M y| ≤ C` across ALL `M ≥ 2` and ALL `y : ℝ`
(immediate from the `L²` bound on `phiW`, requiring NO moments of `y`!). -/
theorem scaledRho_uniform_bound (W : PlaquetteWeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ y : ℝ, |scaledRho W M y| ≤ C := by
  obtain ⟨δ, _, _, hδ_pos, _, _, hexp⟩ := exists_log_phiW_expansion W
  obtain ⟨η, hη0, hη1, houter⟩ := exists_phiW_outer_bound W hδ_pos
  obtain ⟨C_out, hCout_pos, hCout⟩ := exists_sqrt_mul_pow_le_div_sq hη0 hη1
  have hZ := Z0_pos W
  have hσ := sigmaW_pos W
  have hσ2 : (sigmaW W) ^ 2 = varW W := sigmaW_sq W
  have hσ2_pos : 0 < varW W := varW_pos W
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hL2 : Integrable (fun s : ℝ => (phiW W s) ^ 2) volume := by
    have hrew : (fun s : ℝ => (phiW W s) ^ 2) = fun s => (1 / (Z0 W) ^ 2) * (modeCoeff W s) ^ 2 := by
      ext s; unfold phiW; ring
    rw [hrew]; exact (integrable_modeCoeff_sq W).const_mul _
  let L2norm : ℝ := ∫ s : ℝ, (phiW W s) ^ 2
  have hL2_nn : 0 ≤ L2norm := integral_nonneg fun s => sq_nonneg _
  let C : ℝ := Real.sqrt 2 + sigmaW W / Real.sqrt (2 * Real.pi) * L2norm * C_out + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun M hM y => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hscaled_eq : scaledRho W M y =
      (sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi)) *
        ∫ s : ℝ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y) := by
    unfold scaledRho
    rw [rho_eq_fourier_integral W hM y]
    have hrew : ∀ s : ℝ, (modeCoeff W s) ^ M * Real.cos (2 * Real.pi * s * y) =
        (Z0 W) ^ M * ((phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)) := by
      intro s; unfold phiW; rw [div_pow]; field_simp [(pow_pos hZ M).ne']
    simp_rw [hrew, integral_const_mul]
    rw [← mul_assoc]; congr 1
    field_simp [h2pi_pos.ne', (pow_pos hZ M).ne']
  rw [hscaled_eq, abs_mul, abs_of_pos (by positivity)]
  have hPhi_int : Integrable (fun s : ℝ => (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)) volume := by
    refine hL2.mono' (((phiW_continuous W).pow M).mul
      (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hle1 : |phiW W s| ^ M ≤ (phiW W s) ^ 2 := by
      have : |phiW W s| ^ M = |phiW W s| ^ (M - 2) * |phiW W s| ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [this, sq_abs]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_phiW_le_one W s))
    calc |phiW W s| ^ M * |Real.cos (2 * Real.pi * s * y)|
        ≤ |phiW W s| ^ M * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg (abs_nonneg _) _)
      _ = |phiW W s| ^ M := mul_one _
      _ ≤ (phiW W s) ^ 2 := hle1
  let S_in : Set ℝ := Set.Icc (-δ) δ
  have hSin_m : MeasurableSet S_in := measurableSet_Icc
  have hsplit : ∫ s : ℝ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y) =
      (∫ s in S_in, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)) +
      (∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)) :=
    (MeasureTheory.integral_add_compl hSin_m hPhi_int).symm
  rw [hsplit]
  have hin : |∫ s in S_in, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)| ≤
      ∫ s : ℝ, Real.exp (-(varW W * (M : ℝ) / 4) * s ^ 2) := by
    refine le_trans MeasureTheory.abs_integral_le_integral_abs ?_
    have hdom : Integrable (fun s : ℝ => Real.exp (-(varW W * (M : ℝ) / 4) * s ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    refine le_trans (setIntegral_mono_on hPhi_int.abs.integrableOn hdom.integrableOn hSin_m
      fun s hs => ?_) (setIntegral_le_integral hdom (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le))
    have ⟨hphi_ge, hquad, _, _⟩ := hexp s (abs_le.mpr hs)
    have hphi_pos : 0 < phiW W s := by linarith
    have hlog_le : Real.log (phiW W s) ≤ -(varW W / 4) * s ^ 2 := by
      have := (abs_le.mp hquad).2; linarith
    rw [abs_mul, abs_pow, abs_of_pos hphi_pos]
    have hpow_le : (phiW W s) ^ M ≤ Real.exp (-(varW W * (M : ℝ) / 4) * s ^ 2) := by
      rw [← Real.rpow_natCast, ← Real.exp_log hphi_pos, ← Real.exp_mul]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc (phiW W s) ^ M * |Real.cos (2 * Real.pi * s * y)|
        ≤ (phiW W s) ^ M * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg hphi_pos.le _)
      _ = (phiW W s) ^ M := mul_one _
      _ ≤ Real.exp (-(varW W * (M : ℝ) / 4) * s ^ 2) := hpow_le
  have hgauss : (sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi)) *
      (∫ s : ℝ, Real.exp (-(varW W * (M : ℝ) / 4) * s ^ 2)) = Real.sqrt 2 := by
    rw [integral_gaussian]
    have h1 : Real.pi / (varW W * (M : ℝ) / 4) =
        2 * (2 * Real.pi / (sigmaW W * Real.sqrt (M : ℝ)) ^ 2) := by
      rw [mul_pow, hσ2, Real.sq_sqrt hMpos.le]; field_simp [hσ2_pos.ne', hMpos.ne']; norm_num
    have hsq : Real.sqrt (2 * (2 * Real.pi / (sigmaW W * Real.sqrt (M : ℝ)) ^ 2)) =
        Real.sqrt 2 * (Real.sqrt (2 * Real.pi) / (sigmaW W * Real.sqrt (M : ℝ))) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [h1, hsq]
    field_simp [h2pi_pos.ne', hσ.ne', (Real.sqrt_pos.mpr hMpos).ne']
  have hout : |∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)| ≤
      η ^ (M - 2) * L2norm := by
    refine le_trans MeasureTheory.abs_integral_le_integral_abs ?_
    have hle_c : ∫ s in S_inᶜ, |(phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)| ≤
        ∫ s in S_inᶜ, η ^ (M - 2) * (phiW W s) ^ 2 := by
      refine setIntegral_mono_on hPhi_int.abs.integrableOn (hL2.const_mul _).integrableOn
        hSin_m.compl fun s hs => ?_
      have hδ_le : δ ≤ |s| := by
        simp only [S_in, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hs
        rcases hs with h1 | h2
        · exact le_trans (by linarith) (neg_le_abs s)
        · exact le_trans h2.le (le_abs_self s)
      rw [abs_mul, abs_pow]
      have hpow : |phiW W s| ^ M = |phiW W s| ^ (M - 2) * (phiW W s) ^ 2 := by
        rw [← sq_abs, ← pow_add]; congr 1; omega
      rw [hpow]
      calc |phiW W s| ^ (M - 2) * (phiW W s) ^ 2 * |Real.cos (2 * Real.pi * s * y)|
          ≤ |phiW W s| ^ (M - 2) * (phiW W s) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = |phiW W s| ^ (M - 2) * (phiW W s) ^ 2 := mul_one _
        _ ≤ η ^ (M - 2) * (phiW W s) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (houter s hδ_le) _) (sq_nonneg _)
    have hle_u := setIntegral_le_integral (s := S_inᶜ) (hL2.const_mul (η ^ (M - 2)))
      (Filter.Eventually.of_forall fun s => mul_nonneg (pow_nonneg hη0 _) (sq_nonneg _))
    have hRHS : (∫ s : ℝ, η ^ (M - 2) * (phiW W s) ^ 2) = η ^ (M - 2) * L2norm :=
      integral_const_mul _ _
    exact le_trans hle_c (hle_u.trans_eq hRHS)
  have hCoutM : Real.sqrt (M : ℝ) * η ^ (M - 2) ≤ C_out := by
    have := hCout M hM
    have hM2ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    exact le_trans this (div_le_self hCout_pos.le hM2ge1)
  have htri := abs_add_le
    (∫ s in S_in, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y))
    (∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y))
  dsimp only [C]
  have h1 : sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) *
      |∫ s in S_in, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)| ≤ Real.sqrt 2 := by
    rw [← hgauss]
    exact mul_le_mul_of_nonneg_left hin (by positivity)
  have h2 : sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) *
      |∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)| ≤
      sigmaW W / Real.sqrt (2 * Real.pi) * L2norm * C_out := by
    calc sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) *
          |∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)|
        ≤ sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) * (η ^ (M - 2) * L2norm) :=
          mul_le_mul_of_nonneg_left hout (by positivity)
      _ = sigmaW W / Real.sqrt (2 * Real.pi) * L2norm * (Real.sqrt (M : ℝ) * η ^ (M - 2)) := by ring
      _ ≤ sigmaW W / Real.sqrt (2 * Real.pi) * L2norm * C_out :=
          mul_le_mul_of_nonneg_left hCoutM (by positivity)
  calc sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) *
        |(∫ s in S_in, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)) +
          ∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)|
      ≤ sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) *
        (|∫ s in S_in, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)| +
          |∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)|) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) *
          |∫ s in S_in, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)| +
        sigmaW W * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) *
          |∫ s in S_inᶜ, (phiW W s) ^ M * Real.cos (2 * Real.pi * s * y)| := by ring
    _ ≤ Real.sqrt 2 + sigmaW W / Real.sqrt (2 * Real.pi) * L2norm * C_out + 1 := by linarith

/-- Pointwise convergence `scaledRho W M y → 1` as `M → ∞` for every `y : ℝ`. -/
theorem tendsto_scaledRho (W : PlaquetteWeight) (y : ℝ) :
    Tendsto (fun M : ℕ => scaledRho W M y) atTop (𝓝 1) := by
  obtain ⟨C, hC, hbd⟩ := scaledRho_first_order_bound W
  let c1 : ℝ := kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * y ^ 2
  have hlim1 : Tendsto (fun M : ℕ => |c1| / (M : ℝ) + C * (1 + y ^ 4) / (M : ℝ) ^ 2) atTop (𝓝 0) := by
    have ha : Tendsto (fun M : ℕ => |c1| / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hb : Tendsto (fun M : ℕ => C * (1 + y ^ 4) / (M : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa using ha.add hb
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hlim1)
  filter_upwards [eventually_ge_atTop 2] with M hM
  rw [norm_norm, Real.norm_eq_abs]
  have h1 := hbd M hM y
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have htri : |scaledRho W M y - 1| ≤
      |scaledRho W M y - (1 + c1 / (M : ℝ))| + |c1 / (M : ℝ)| := by
    rw [show scaledRho W M y - 1 = (scaledRho W M y - (1 + c1 / (M : ℝ))) + c1 / (M : ℝ) by ring]
    exact abs_add_le _ _
  rw [abs_div, abs_of_pos hMpos] at htri
  linarith

/-- First-order scaled derivative limit: `M * (scaledRho W M y - 1) → γ₄/8 - 2 π² y² / σ²`. -/
theorem tendsto_mul_scaledRho_sub_one (W : PlaquetteWeight) (y : ℝ) :
    Tendsto (fun M : ℕ => (M : ℝ) * (scaledRho W M y - 1)) atTop
      (𝓝 (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * y ^ 2)) := by
  obtain ⟨C, hC, hbd⟩ := scaledRho_first_order_bound W
  let c1 : ℝ := kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * y ^ 2
  have hlim : Tendsto (fun M : ℕ => C * (1 + y ^ 4) / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hlim)
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  rw [norm_norm, Real.norm_eq_abs]
  have hrew : (M : ℝ) * (scaledRho W M y - 1) - c1 =
      (M : ℝ) * (scaledRho W M y - (1 + c1 / (M : ℝ))) := by field_simp [hMpos.ne']; ring
  rw [hrew, abs_mul, abs_of_pos hMpos]
  calc (M : ℝ) * |scaledRho W M y - (1 + c1 / (M : ℝ))|
      ≤ (M : ℝ) * (C * (1 + y ^ 4) / (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hbd M hM y) hMpos.le
    _ = C * (1 + y ^ 4) / (M : ℝ) := by field_simp [hMpos.ne']

/-! ### Part (2): Fixed Total Charge `Q ∈ ℤ` as `M2 → ∞` -/

/-- Zero-angle (unweighted) constrained window normalization `Z_W(M1, φ) = ∑'_{n : ℤ} ρ_{M1}(k_n)`. -/
def windowNormZero (W : PlaquetteWeight) (M1 : ℕ) (φ : ℝ) : ℝ :=
  ∑' n : ℤ, rho W M1 (cosetCharge φ n)

/-- Zero-angle normalized conditional probability `p_0(n) = ρ_{M1}(k_n) / Z_W(M1, φ)` (`g' = 0`). -/
def p0Cond (W : PlaquetteWeight) (M1 : ℕ) (φ : ℝ) (n : ℤ) : ℝ :=
  rho W M1 (cosetCharge φ n) / windowNormZero W M1 φ

/-- Zero-angle conditional mean window charge `⟨k⟩_0 = ∑'_{n : ℤ} p_0(n) * k_n`. -/
def meanChargeZero (W : PlaquetteWeight) (M1 : ℕ) (φ : ℝ) : ℝ :=
  ∑' n : ℤ, p0Cond W M1 φ n * cosetCharge φ n

/-- Zero-angle conditional second moment `⟨k²⟩_0 = ∑'_{n : ℤ} p_0(n) * k_n²`. -/
def meanChargeSqZero (W : PlaquetteWeight) (M1 : ℕ) (φ : ℝ) : ℝ :=
  ∑' n : ℤ, p0Cond W M1 φ n * (cosetCharge φ n) ^ 2

/-- Fixed-`Q` conditional weight of window charge `k_n ∈ C_φ` (with optional `exp(i g Q)`). -/
def condWeightFixedQ (W : PlaquetteWeight) (M1 M2 : ℕ) (g φ : ℝ) (Q n : ℤ) : ℂ :=
  Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (jointWeight W M1 M2 φ n Q : ℂ)

/-- Normalized fixed-`Q` conditional weight of `k_n ∈ C_φ`. -/
def normCondFixedQ (W : PlaquetteWeight) (M1 M2 : ℕ) (g φ : ℝ) (Q n : ℤ) : ℂ :=
  condWeightFixedQ W M1 M2 g φ Q n / ∑' n' : ℤ, condWeightFixedQ W M1 M2 g φ Q n'

lemma windowNormZero_pos (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 1 ≤ M1) {φ : ℝ}
    (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) :
    0 < windowNormZero W M1 φ := by
  have hsum : Summable (fun n : ℤ => rho W M1 (cosetCharge φ n)) := by
    refine summable_of_ne_finset_zero
      (s := (finite_support_rho_shift W hM1 (φ / (2 * Real.pi))).toFinset) fun n hn => ?_
    simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hn
    exact hn
  have hα_lo : -1 / 2 < φ / (2 * Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hα_hi : φ / (2 * Real.pi) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h0 : 0 < rho W M1 (cosetCharge φ 0) := by
    cases M1 with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        simp only [rho, baseDensity, cosetCharge, Int.cast_zero, zero_add]
        rw [ite_eq_left_iff.mpr (by intro h; exact absurd ⟨hα_lo, hα_hi⟩ h)]
        exact W.pos _
      | succ m =>
        apply rho_pos_of_abs_lt W (by omega)
        unfold cosetCharge; simp only [Int.cast_zero, zero_add]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        rw [abs_lt]; constructor <;> push_cast <;> linarith
  exact lt_of_lt_of_le h0 (hsum.le_tsum 0 fun n _ => rho_nonneg W M1 _)

/-- **Part (2) ratio limit:** for fixed `Q, n, n₀ : ℤ` and any `PlaquetteWeight W`,
`rho W M2 (Q - k_n) / rho W M2 (Q - k_{n₀}) → 1` as `M2 → ∞`. -/
theorem part2_ratio_tendsto_one (W : PlaquetteWeight) (φ : ℝ) (Q n n₀ : ℤ) :
    Tendsto (fun M2 : ℕ => rho W M2 (extCosetCharge φ Q n) / rho W M2 (extCosetCharge φ Q n₀))
      atTop (𝓝 1) := by
  have heq : (fun M2 : ℕ => rho W M2 (extCosetCharge φ Q n) / rho W M2 (extCosetCharge φ Q n₀)) =ᶠ[atTop]
      (fun M2 : ℕ => scaledRho W M2 (extCosetCharge φ Q n) / scaledRho W M2 (extCosetCharge φ Q n₀)) := by
    filter_upwards [eventually_ge_atTop 2] with M2 hM2
    unfold scaledRho
    have hZ := Z0_pos W
    have hσ := sigmaW_pos W
    have hMpos : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast (by omega : 0 < M2)
    have hpre : sigmaW W * Real.sqrt (M2 : ℝ) / (Real.sqrt (2 * Real.pi) * (Z0 W) ^ M2) ≠ 0 := by
      positivity
    rw [mul_div_mul_left _ _ hpre]
  refine Tendsto.congr' heq.symm ?_
  have hdiv := (tendsto_scaledRho W (extCosetCharge φ Q n)).div
    (tendsto_scaledRho W (extCosetCharge φ Q n₀)) one_ne_zero
  rw [div_one] at hdiv
  exact hdiv

/-- **Part (2) main theorem (fixed total charge `Q`, `M2 → ∞`):**
for `M1 ≥ 1` and `φ ∈ (-π, π]`, the normalized fixed-`Q` conditional weight converges to
`p0Cond W M1 φ n` (independent of `g` and `Q`, with effective angle `g' = 0` independent of
`g, Q, φ, W`, and strictly positive limiting denominator `windowNormZero W M1 φ > 0`). -/
theorem part2_normCondFixedQ_tendsto (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 1 ≤ M1)
    {φ : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) (g : ℝ) (Q n : ℤ) :
    Tendsto (fun M2 : ℕ => normCondFixedQ W M1 M2 g φ Q n) atTop
      (𝓝 ((p0Cond W M1 φ n : ℝ) : ℂ)) := by
  let S : Finset ℤ := (finite_support_rho_shift W hM1 (φ / (2 * Real.pi))).toFinset
  have hS_zero : ∀ m : ℤ, m ∉ S → rho W M1 (cosetCharge φ m) = 0 := by
    intro m hm
    simp only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm
    exact hm
  have hZpos : 0 < windowNormZero W M1 φ := windowNormZero_pos W hM1 hφ_lo hφ_hi
  have hZeq : windowNormZero W M1 φ = ∑ m ∈ S, rho W M1 (cosetCharge φ m) := by
    unfold windowNormZero
    exact tsum_eq_sum fun m hm => hS_zero m hm
  have hrew : (fun M2 : ℕ => normCondFixedQ W M1 M2 g φ Q n) =ᶠ[atTop]
      fun M2 : ℕ =>
        (((rho W M1 (cosetCharge φ n) * scaledRho W M2 (extCosetCharge φ Q n)) /
          (∑ m ∈ S, rho W M1 (cosetCharge φ m) * scaledRho W M2 (extCosetCharge φ Q m)) : ℝ) : ℂ) := by
    filter_upwards [eventually_ge_atTop 2] with M2 hM2
    unfold normCondFixedQ condWeightFixedQ jointWeight
    have htsum : (∑' m : ℤ, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
        ((rho W M1 (cosetCharge φ m) * rho W M2 (extCosetCharge φ Q m) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
          ((∑ m ∈ S, rho W M1 (cosetCharge φ m) * rho W M2 (extCosetCharge φ Q m) : ℝ) : ℂ) := by
      rw [tsum_mul_left, tsum_eq_sum (s := S)]
      · simp [Complex.ofReal_sum]
      · intro m hm; rw [hS_zero m hm, zero_mul, Complex.ofReal_zero]
    rw [htsum, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
    have hZ := Z0_pos W
    have hσ := sigmaW_pos W
    have hMpos : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast (by omega : 0 < M2)
    let c : ℝ := sigmaW W * Real.sqrt (M2 : ℝ) / (Real.sqrt (2 * Real.pi) * (Z0 W) ^ M2)
    have hc_ne : c ≠ 0 := by dsimp [c]; positivity
    have hscaled : ∀ m : ℤ, rho W M1 (cosetCharge φ m) * scaledRho W M2 (extCosetCharge φ Q m) =
        c * (rho W M1 (cosetCharge φ m) * rho W M2 (extCosetCharge φ Q m)) := fun m => by
      unfold scaledRho; dsimp only [c]; ring
    simp_rw [hscaled, ← Finset.mul_sum]
    rw [mul_div_mul_left _ _ hc_ne]
    push_cast; rfl
  refine Tendsto.congr' hrew.symm ?_
  have hnum : Tendsto (fun M2 : ℕ => rho W M1 (cosetCharge φ n) * scaledRho W M2 (extCosetCharge φ Q n))
      atTop (𝓝 (rho W M1 (cosetCharge φ n))) := by
    simpa using (tendsto_scaledRho W (extCosetCharge φ Q n)).const_mul (rho W M1 (cosetCharge φ n))
  have hden : Tendsto (fun M2 : ℕ => ∑ m ∈ S, rho W M1 (cosetCharge φ m) * scaledRho W M2 (extCosetCharge φ Q m))
      atTop (𝓝 (windowNormZero W M1 φ)) := by
    rw [hZeq]
    refine tendsto_finset_sum_gen S fun m _ => ?_
    simpa using (tendsto_scaledRho W (extCosetCharge φ Q m)).const_mul (rho W M1 (cosetCharge φ m))
  have hreal : Tendsto (fun M2 : ℕ =>
      (rho W M1 (cosetCharge φ n) * scaledRho W M2 (extCosetCharge φ Q n)) /
        (∑ m ∈ S, rho W M1 (cosetCharge φ m) * scaledRho W M2 (extCosetCharge φ Q m)))
      atTop (𝓝 (p0Cond W M1 φ n)) :=
    hnum.div hden hZpos.ne'
  exact (Complex.continuous_ofReal.tendsto _).comp hreal

/-- For `M1 ≥ 1` and `φ ∈ (-π, π]`, the Part (2) limit `p0Cond` has exact
`HasRealExpConditionalForm` with `g' = 0`. -/
theorem part2_limit_hasRealExpConditionalForm_zero (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 1 ≤ M1)
    {φ : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) :
    HasRealExpConditionalForm W M1 φ (fun n => (p0Cond W M1 φ n : ℂ)) 0 := by
  have hZpos : 0 < windowNormZero W M1 φ := windowNormZero_pos W hM1 hφ_lo hφ_hi
  refine ⟨((windowNormZero W M1 φ)⁻¹ : ℂ), by exact_mod_cast (inv_ne_zero hZpos.ne'), fun n => ?_⟩
  unfold p0Cond
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.ofReal_div]
  ring

/-- **Part (2) exact leading `O(M2⁻¹)` finite-volume correction (for `M1 ≥ 1, φ ∈ (-π, π]`):**
`M2 * (normCondFixedQ W M1 M2 g φ Q n - p_0(n)) → p_0(n) * (4 π² Q / σ² * (k_n - ⟨k⟩_0) - 2 π² / σ² * (k_n² - ⟨k²⟩_0))`. -/
theorem part2_leading_correction (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 1 ≤ M1)
    {φ : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) (g : ℝ) (Q n : ℤ) :
    Tendsto (fun M2 : ℕ => (M2 : ℂ) * (normCondFixedQ W M1 M2 g φ Q n - (p0Cond W M1 φ n : ℂ)))
      atTop
      (𝓝 (((p0Cond W M1 φ n *
        (4 * Real.pi ^ 2 * (Q : ℝ) / varW W * (cosetCharge φ n - meanChargeZero W M1 φ) -
          2 * Real.pi ^ 2 / varW W * ((cosetCharge φ n) ^ 2 - meanChargeSqZero W M1 φ)) : ℝ) : ℂ))) := by
  let S : Finset ℤ := (finite_support_rho_shift W hM1 (φ / (2 * Real.pi))).toFinset
  have hS_zero : ∀ m : ℤ, m ∉ S → rho W M1 (cosetCharge φ m) = 0 := by
    intro m hm; simp only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm; exact hm
  have hZpos : 0 < windowNormZero W M1 φ := windowNormZero_pos W hM1 hφ_lo hφ_hi
  have hZeq : windowNormZero W M1 φ = ∑ m ∈ S, rho W M1 (cosetCharge φ m) := by
    unfold windowNormZero; exact tsum_eq_sum fun m hm => hS_zero m hm
  have hmean_eq : meanChargeZero W M1 φ = ∑ m ∈ S, p0Cond W M1 φ m * cosetCharge φ m := by
    unfold meanChargeZero p0Cond
    exact tsum_eq_sum fun m hm => by rw [hS_zero m hm, zero_div, zero_mul]
  have hmeanSq_eq : meanChargeSqZero W M1 φ = ∑ m ∈ S, p0Cond W M1 φ m * (cosetCharge φ m) ^ 2 := by
    unfold meanChargeSqZero p0Cond
    exact tsum_eq_sum fun m hm => by rw [hS_zero m hm, zero_div, zero_mul]
  -- Define `f M2 m := scaledRho W M2 (extCosetCharge φ Q m)`
  let f : ℕ → ℤ → ℝ := fun M2 m => scaledRho W M2 (extCosetCharge φ Q m)
  let D : ℕ → ℝ := fun M2 => ∑ m ∈ S, rho W M1 (cosetCharge φ m) * f M2 m
  have hD_lim : Tendsto D atTop (𝓝 (windowNormZero W M1 φ)) := by
    rw [hZeq]; refine tendsto_finset_sum_gen S fun m _ => ?_
    simpa [f] using (tendsto_scaledRho W (extCosetCharge φ Q m)).const_mul (rho W M1 (cosetCharge φ m))
  have hrew : (fun M2 : ℕ => (M2 : ℂ) * (normCondFixedQ W M1 M2 g φ Q n - (p0Cond W M1 φ n : ℂ))) =ᶠ[atTop]
      fun M2 : ℕ =>
        ((((p0Cond W M1 φ n * ((M2 : ℝ) * (f M2 n - 1)) * windowNormZero W M1 φ -
            p0Cond W M1 φ n * ∑ m ∈ S, rho W M1 (cosetCharge φ m) * ((M2 : ℝ) * (f M2 m - 1))) /
          D M2) : ℝ) : ℂ) := by
    filter_upwards [eventually_ge_atTop 2, hD_lim.eventually (lt_mem_nhds hZpos)] with M2 hM2 hDpos
    unfold normCondFixedQ condWeightFixedQ jointWeight
    have htsum : (∑' m : ℤ, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
        ((rho W M1 (cosetCharge φ m) * rho W M2 (extCosetCharge φ Q m) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
          ((∑ m ∈ S, rho W M1 (cosetCharge φ m) * rho W M2 (extCosetCharge φ Q m) : ℝ) : ℂ) := by
      rw [tsum_mul_left, tsum_eq_sum (s := S)]
      · simp [Complex.ofReal_sum]
      · intro m hm; rw [hS_zero m hm, zero_mul, Complex.ofReal_zero]
    rw [htsum, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
    have hZ := Z0_pos W
    have hσ := sigmaW_pos W
    have hMpos : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast (by omega : 0 < M2)
    let c : ℝ := sigmaW W * Real.sqrt (M2 : ℝ) / (Real.sqrt (2 * Real.pi) * (Z0 W) ^ M2)
    have hc_ne : c ≠ 0 := by dsimp [c]; positivity
    have hscaled : ∀ m : ℤ, rho W M1 (cosetCharge φ m) * f M2 m =
        c * (rho W M1 (cosetCharge φ m) * rho W M2 (extCosetCharge φ Q m)) := fun m => by
      dsimp only [f, c]; unfold scaledRho; ring
    have hratio : ((rho W M1 (cosetCharge φ n) * rho W M2 (extCosetCharge φ Q n) : ℝ) : ℂ) /
        ((∑ m ∈ S, rho W M1 (cosetCharge φ m) * rho W M2 (extCosetCharge φ Q m) : ℝ) : ℂ) =
        (((rho W M1 (cosetCharge φ n) * f M2 n) / D M2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div]; congr 1
      dsimp only [D]
      simp_rw [hscaled, ← Finset.mul_sum]
      rw [mul_div_mul_left _ _ hc_ne]
    rw [hratio, ← Complex.ofReal_sub, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    have hD_diff : (M2 : ℝ) * (D M2 - windowNormZero W M1 φ) =
        ∑ m ∈ S, rho W M1 (cosetCharge φ m) * ((M2 : ℝ) * (f M2 m - 1)) := by
      dsimp only [D]; rw [hZeq, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hrho_eq : rho W M1 (cosetCharge φ n) = p0Cond W M1 φ n * windowNormZero W M1 φ := by
      unfold p0Cond; field_simp [hZpos.ne']
    rw [← hD_diff]
    field_simp [hDpos.ne']
    rw [hrho_eq]; ring
  refine Tendsto.congr' hrew.symm ?_
  let c1 : ℤ → ℝ := fun m => kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * (extCosetCharge φ Q m) ^ 2
  have hlim_f : ∀ m : ℤ, Tendsto (fun M2 : ℕ => (M2 : ℝ) * (f M2 m - 1)) atTop (𝓝 (c1 m)) :=
    fun m => tendsto_mul_scaledRho_sub_one W (extCosetCharge φ Q m)
  have hnum_lim : Tendsto (fun M2 : ℕ =>
      p0Cond W M1 φ n * ((M2 : ℝ) * (f M2 n - 1)) * windowNormZero W M1 φ -
        p0Cond W M1 φ n * ∑ m ∈ S, rho W M1 (cosetCharge φ m) * ((M2 : ℝ) * (f M2 m - 1)))
      atTop (𝓝 (p0Cond W M1 φ n * c1 n * windowNormZero W M1 φ -
        p0Cond W M1 φ n * ∑ m ∈ S, rho W M1 (cosetCharge φ m) * c1 m)) := by
    refine (((hlim_f n).const_mul (p0Cond W M1 φ n)).mul_const (windowNormZero W M1 φ)).sub ?_
    exact (tendsto_finset_sum_gen S fun m _ => (hlim_f m).const_mul (rho W M1 (cosetCharge φ m))).const_mul _
  have hreal_lim := hnum_lim.div hD_lim hZpos.ne'
  have htarget : (p0Cond W M1 φ n * c1 n * windowNormZero W M1 φ -
      p0Cond W M1 φ n * ∑ m ∈ S, rho W M1 (cosetCharge φ m) * c1 m) / windowNormZero W M1 φ =
      p0Cond W M1 φ n *
        (4 * Real.pi ^ 2 * (Q : ℝ) / varW W * (cosetCharge φ n - meanChargeZero W M1 φ) -
          2 * Real.pi ^ 2 / varW W * ((cosetCharge φ n) ^ 2 - meanChargeSqZero W M1 φ)) := by
    have hsum_p0 : (∑ m ∈ S, rho W M1 (cosetCharge φ m) * c1 m) / windowNormZero W M1 φ =
        kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W *
          ((Q : ℝ) ^ 2 - 2 * (Q : ℝ) * meanChargeZero W M1 φ + meanChargeSqZero W M1 φ) := by
      have hrew_m : ∀ m ∈ S, rho W M1 (cosetCharge φ m) * c1 m / windowNormZero W M1 φ =
          p0Cond W M1 φ m * (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * (Q : ℝ) ^ 2) +
          (4 * Real.pi ^ 2 * (Q : ℝ) / varW W) * (p0Cond W M1 φ m * cosetCharge φ m) -
          (2 * Real.pi ^ 2 / varW W) * (p0Cond W M1 φ m * (cosetCharge φ m) ^ 2) := by
        intro m _
        dsimp only [c1]; unfold p0Cond extCosetCharge; ring
      rw [Finset.sum_div, Finset.sum_congr rfl hrew_m, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← hmean_eq, ← hmeanSq_eq]
      have h1 : ∑ m ∈ S, p0Cond W M1 φ m = 1 := by
        unfold p0Cond; rw [← Finset.sum_div, ← hZeq, div_self hZpos.ne']
      rw [h1]; ring
    have hsimp : (p0Cond W M1 φ n * c1 n * windowNormZero W M1 φ -
        p0Cond W M1 φ n * ∑ m ∈ S, rho W M1 (cosetCharge φ m) * c1 m) / windowNormZero W M1 φ =
        p0Cond W M1 φ n * (c1 n - (∑ m ∈ S, rho W M1 (cosetCharge φ m) * c1 m) / windowNormZero W M1 φ) := by
      field_simp [hZpos.ne']
    rw [hsimp, hsum_p0]
    dsimp only [c1]; unfold extCosetCharge; ring
  rw [htarget] at hreal_lim
  exact (Complex.continuous_ofReal.tendsto _).comp hreal_lim

/-! ## Section 4: Part (3) — Cut or Regulated Sums Over Total Charge with `M2 → ∞` First -/

/-- Tilted `j`-th moment of a charge regulator `r : ℤ → ℝ` at angle `g`:
`regMom r g j = ∑'_{Q : ℤ} r Q * Q^j * exp(i g Q)`. -/
def regMom (r : ℤ → ℝ) (g : ℝ) (j : ℕ) : ℂ :=
  ∑' Q : ℤ, (r Q : ℂ) * (Q : ℂ) ^ j * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))

/-- Regulated conditional weight of window charge `k_n ∈ C_φ`:
`condWeightReg W M1 M2 g r φ n = ∑'_{Q : ℤ} r Q * exp(i g Q) * jointWeight W M1 M2 φ n Q`. -/
def condWeightReg (W : PlaquetteWeight) (M1 M2 : ℕ) (g : ℝ) (r : ℤ → ℝ) (φ : ℝ) (n : ℤ) : ℂ :=
  ∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
    (jointWeight W M1 M2 φ n Q : ℂ)

/-- Normalized regulated conditional weight of `k_n ∈ C_φ`. -/
def normCondReg (W : PlaquetteWeight) (M1 M2 : ℕ) (g : ℝ) (r : ℤ → ℝ) (φ : ℝ) (n : ℤ) : ℂ :=
  condWeightReg W M1 M2 g r φ n / ∑' n' : ℤ, condWeightReg W M1 M2 g r φ n'

/-- Sharp symmetric cutoff regulator `r_N(Q) = 1_{|Q| ≤ N}`. -/
def sharpReg (N : ℕ) (Q : ℤ) : ℝ :=
  if |Q| ≤ (N : ℤ) then 1 else 0

lemma regMom_sharpReg_zero (N : ℕ) (g : ℝ) :
    regMom (sharpReg N) g 0 = dirichletKernel N g := by
  unfold regMom sharpReg dirichletKernel
  rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
  · refine Finset.sum_congr rfl fun Q hQ => ?_
    simp only [Finset.mem_Icc] at hQ
    have habs : |Q| ≤ (N : ℤ) := abs_le.mpr hQ
    rw [ite_eq_left_iff.mpr (fun h => absurd habs h), Complex.ofReal_one, pow_zero, mul_one, one_mul]
  · intro Q hQ
    have hnot : ¬ |Q| ≤ (N : ℤ) := fun h => hQ (Finset.mem_Icc.mpr (abs_le.mp h))
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), Complex.ofReal_zero, zero_mul, zero_mul]

lemma regMom_sharpReg_one (N : ℕ) (g : ℝ) :
    regMom (sharpReg N) g 1 = dirichletMom1 N g := by
  unfold regMom sharpReg dirichletMom1
  rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
  · refine Finset.sum_congr rfl fun Q hQ => ?_
    simp only [Finset.mem_Icc] at hQ
    have habs : |Q| ≤ (N : ℤ) := abs_le.mpr hQ
    rw [ite_eq_left_iff.mpr (fun h => absurd habs h), Complex.ofReal_one, pow_one, one_mul]
  · intro Q hQ
    have hnot : ¬ |Q| ≤ (N : ℤ) := fun h => hQ (Finset.mem_Icc.mpr (abs_le.mp h))
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), Complex.ofReal_zero, zero_mul, zero_mul]

lemma regMom_sharpReg_two (N : ℕ) (g : ℝ) :
    regMom (sharpReg N) g 2 = dirichletMom2 N g := by
  unfold regMom sharpReg dirichletMom2
  rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
  · refine Finset.sum_congr rfl fun Q hQ => ?_
    simp only [Finset.mem_Icc] at hQ
    have habs : |Q| ≤ (N : ℤ) := abs_le.mpr hQ
    rw [ite_eq_left_iff.mpr (fun h => absurd habs h), Complex.ofReal_one, one_mul]
  · intro Q hQ
    have hnot : ¬ |Q| ≤ (N : ℤ) := fun h => hQ (Finset.mem_Icc.mpr (abs_le.mp h))
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), Complex.ofReal_zero, zero_mul, zero_mul]

lemma sharpReg_nonneg (N : ℕ) (Q : ℤ) : 0 ≤ sharpReg N Q := by
  unfold sharpReg; split_ifs <;> norm_num

lemma sharpReg_summable_pow (N : ℕ) (j : ℕ) :
    Summable (fun Q : ℤ => sharpReg N Q * |(Q : ℝ)| ^ j) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun Q hQ => ?_
  unfold sharpReg
  have hnot : ¬ |Q| ≤ (N : ℤ) := fun h => hQ (Finset.mem_Icc.mpr (abs_le.mp h))
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]

/-- Scaled exterior regulated sum `Φ_{M2}(k; g, r) = ∑'_{Q : ℤ} r Q * exp(i g Q) * scaledRho W M2 (Q - k)`. -/
def scaledRegSum (W : PlaquetteWeight) (M2 : ℕ) (g : ℝ) (r : ℤ → ℝ) (k : ℝ) : ℂ :=
  ∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
    (scaledRho W M2 ((Q : ℝ) - k) : ℂ)

/-- **Case 3a core lemma (nonnegative summable `r`, i.e. `∀ Q, 0 ≤ r Q` and `Summable r`; no higher
moments needed):** `scaledRegSum W M2 g r k → regMom r g 0` as `M2 → ∞` (by Dominated Convergence). -/
theorem tendsto_scaledRegSum_zero (W : PlaquetteWeight) {r : ℤ → ℝ}
    (hr_nn : ∀ Q, 0 ≤ r Q) (hr_sum : Summable r) (g k : ℝ) :
    Tendsto (fun M2 : ℕ => scaledRegSum W M2 g r k) atTop (𝓝 (regMom r g 0)) := by
  obtain ⟨C, _, hbd⟩ := scaledRho_uniform_bound W
  let C' : ℝ := max C 1
  let bound : ℤ → ℝ := fun Q => C' * r Q
  have hbound_sum : Summable bound := hr_sum.mul_left C'
  have hlim : Tendsto (fun M2 : ℕ =>
      ∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
        (if 2 ≤ M2 then (scaledRho W M2 ((Q : ℝ) - k) : ℂ) else 1))
      atTop (𝓝 (∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * 1)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun Q => ?_)
      (Filter.Eventually.of_forall fun M2 Q => ?_)
    · have hev : (fun M2 : ℕ => (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
          (if 2 ≤ M2 then (scaledRho W M2 ((Q : ℝ) - k) : ℂ) else 1)) =ᶠ[atTop]
          fun M2 : ℕ => (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
            (scaledRho W M2 ((Q : ℝ) - k) : ℂ) := by
        filter_upwards [eventually_ge_atTop 2] with M2 hM2
        rw [ite_eq_left_iff.mpr (fun h => absurd hM2 h)]
      refine Tendsto.congr' hev.symm ?_
      exact ((Complex.continuous_ofReal.tendsto 1).comp (tendsto_scaledRho W ((Q : ℝ) - k))).const_mul _
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn Q)]
      have hunit : ‖Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [hunit, mul_one]
      split_ifs with hM2
      · rw [Complex.norm_real, Real.norm_eq_abs]
        calc r Q * |scaledRho W M2 ((Q : ℝ) - k)| ≤ r Q * C' :=
              mul_le_mul_of_nonneg_left (le_trans (hbd M2 hM2 _) (le_max_left _ _)) (hr_nn Q)
          _ = bound Q := by dsimp [bound]; ring
      · rw [norm_one, mul_one]
        calc r Q = r Q * 1 := (mul_one _).symm
          _ ≤ r Q * C' := mul_le_mul_of_nonneg_left (le_max_right C 1) (hr_nn Q)
          _ = bound Q := by dsimp [bound]; ring
  have hev : (fun M2 : ℕ =>
      ∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
        (if 2 ≤ M2 then (scaledRho W M2 ((Q : ℝ) - k) : ℂ) else 1)) =ᶠ[atTop]
      fun M2 : ℕ => scaledRegSum W M2 g r k := by
    filter_upwards [eventually_ge_atTop 2] with M2 hM2
    unfold scaledRegSum
    refine tsum_congr fun Q => ?_
    rw [ite_eq_left_iff.mpr (fun h => absurd hM2 h)]
  have hlim_eq : (∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * 1) =
      regMom r g 0 := by
    unfold regMom; refine tsum_congr fun Q => by simp
  rw [hlim_eq] at hlim
  exact hlim.congr' hev

/-- Helper expressing `normCondReg` via `scaledRegSum` eventually as `M2 → ∞` (for `M1 ≥ 1`;
holds for all `M2 ≥ 2` in the proof). -/
lemma normCondReg_eventually_eq_scaled (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 1 ≤ M1)
    (g : ℝ) (r : ℤ → ℝ) (φ : ℝ) (n : ℤ) :
    let S : Finset ℤ := (finite_support_rho_shift W hM1 (φ / (2 * Real.pi))).toFinset
    (fun M2 : ℕ => normCondReg W M1 M2 g r φ n) =ᶠ[atTop]
      fun M2 : ℕ =>
        ((rho W M1 (cosetCharge φ n) : ℂ) * scaledRegSum W M2 g r (cosetCharge φ n)) /
          (∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * scaledRegSum W M2 g r (cosetCharge φ m)) := by
  intro S
  have hS_zero : ∀ m : ℤ, m ∉ S → rho W M1 (cosetCharge φ m) = 0 := by
    intro m hm; simp only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm; exact hm
  filter_upwards [eventually_ge_atTop 2] with M2 hM2
  have hZ := Z0_pos W
  have hσ := sigmaW_pos W
  have hMpos : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast (by omega : 0 < M2)
  let c : ℝ := sigmaW W * Real.sqrt (M2 : ℝ) / (Real.sqrt (2 * Real.pi) * (Z0 W) ^ M2)
  have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast (by dsimp [c]; positivity : c ≠ 0)
  have hterm : ∀ m : ℤ,
      (rho W M1 (cosetCharge φ m) : ℂ) * scaledRegSum W M2 g r (cosetCharge φ m) =
        (c : ℂ) * condWeightReg W M1 M2 g r φ m := by
    intro m
    unfold scaledRegSum condWeightReg jointWeight extCosetCharge
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun Q => ?_
    unfold scaledRho; dsimp only [c]; push_cast; ring
  unfold normCondReg
  have hden : (∑' m : ℤ, condWeightReg W M1 M2 g r φ m) =
      ∑ m ∈ S, condWeightReg W M1 M2 g r φ m := by
    refine tsum_eq_sum fun m hm => ?_
    unfold condWeightReg jointWeight
    simp [hS_zero m hm]
  rw [hden, hterm n]
  have hsum_eq : (∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * scaledRegSum W M2 g r (cosetCharge φ m)) =
      (c : ℂ) * ∑ m ∈ S, condWeightReg W M1 M2 g r φ m := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hterm m
  rw [hsum_eq, mul_div_mul_left _ _ hc_ne]

/-- **Part (3a) main theorem (non-vanishing leading sum `S_0(r, g) ≠ 0`, `M2 → ∞` first):**
for `M1 ≥ 1`, `φ ∈ (-π, π]`, ANY `PlaquetteWeight W`, ANY nonnegative summable regulator
`r : ℤ → [0, ∞)` (no higher moments needed!), and ANY angle `g` with `regMom r g 0 ≠ 0`, the
normalized conditional weight converges to `p0Cond W M1 φ n` (independent of `g` and `r`, with
effective angle `g' = 0` independent of `g, r, φ, W`). -/
theorem part3a_normCondReg_tendsto (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 1 ≤ M1)
    {φ : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi)
    {r : ℤ → ℝ} (hr_nn : ∀ Q, 0 ≤ r Q) (hr_sum : Summable r)
    {g : ℝ} (hS0 : regMom r g 0 ≠ 0) (n : ℤ) :
    Tendsto (fun M2 : ℕ => normCondReg W M1 M2 g r φ n) atTop
      (𝓝 ((p0Cond W M1 φ n : ℝ) : ℂ)) := by
  let S : Finset ℤ := (finite_support_rho_shift W hM1 (φ / (2 * Real.pi))).toFinset
  have hS_zero : ∀ m : ℤ, m ∉ S → rho W M1 (cosetCharge φ m) = 0 := by
    intro m hm; simp only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm; exact hm
  have hZpos : 0 < windowNormZero W M1 φ := windowNormZero_pos W hM1 hφ_lo hφ_hi
  have hZeq : windowNormZero W M1 φ = ∑ m ∈ S, rho W M1 (cosetCharge φ m) := by
    unfold windowNormZero; exact tsum_eq_sum fun m hm => hS_zero m hm
  refine Tendsto.congr' (normCondReg_eventually_eq_scaled W hM1 g r φ n).symm ?_
  have hnum : Tendsto (fun M2 : ℕ =>
      (rho W M1 (cosetCharge φ n) : ℂ) * scaledRegSum W M2 g r (cosetCharge φ n))
      atTop (𝓝 ((rho W M1 (cosetCharge φ n) : ℂ) * regMom r g 0)) :=
    (tendsto_scaledRegSum_zero W hr_nn hr_sum g (cosetCharge φ n)).const_mul _
  have hden : Tendsto (fun M2 : ℕ =>
      ∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * scaledRegSum W M2 g r (cosetCharge φ m))
      atTop (𝓝 ((windowNormZero W M1 φ : ℂ) * regMom r g 0)) := by
    have hsum_eq : (windowNormZero W M1 φ : ℂ) * regMom r g 0 =
        ∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * regMom r g 0 := by
      rw [hZeq, Complex.ofReal_sum, Finset.sum_mul]
    rw [hsum_eq]
    exact tendsto_finset_sum_gen S fun m _ =>
      (tendsto_scaledRegSum_zero W hr_nn hr_sum g (cosetCharge φ m)).const_mul _
  have hden_ne : (windowNormZero W M1 φ : ℂ) * regMom r g 0 ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hZpos.ne') hS0
  have hlim := hnum.div hden hden_ne
  rw [mul_div_mul_right _ _ hS0, ← Complex.ofReal_div] at hlim
  exact hlim

/-- **Case 3b core lemma (vanishing leading sum `S_0(r, g) = 0`, nonnegative summable `r` with
`Summable (fun Q => r Q * Q ^ 4)`):**
`M2 * scaledRegSum W M2 g r k → -(2 π² / varW W) * (regMom r g 2 - 2 * regMom r g 1 * k)` as `M2 → ∞`.
Notice all higher cumulants (`kurtosisW W`) drop out completely when `S_0(r, g) = 0`. -/
theorem tendsto_mul_scaledRegSum_of_S0_eq_zero (W : PlaquetteWeight) {r : ℤ → ℝ}
    (hr_nn : ∀ Q, 0 ≤ r Q) (hr_sum : Summable r)
    (hr_m4 : Summable (fun Q : ℤ => r Q * (Q : ℝ) ^ 4))
    {g : ℝ} (hS0 : regMom r g 0 = 0) (k : ℝ) :
    Tendsto (fun M2 : ℕ => (M2 : ℂ) * scaledRegSum W M2 g r k) atTop
      (𝓝 (((-(2 * Real.pi ^ 2 / varW W) : ℝ) : ℂ) *
        (regMom r g 2 - 2 * regMom r g 1 * (k : ℂ)))) := by
  obtain ⟨C, hC, hbd⟩ := scaledRho_first_order_bound W
  -- Auxiliary summability of `r Q * |Q|^j` for `j = 1, 2`
  have hr_m2 : Summable (fun Q : ℤ => r Q * (Q : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun Q => mul_nonneg (hr_nn Q) (sq_nonneg _)) (fun Q => ?_)
      (hr_sum.add hr_m4)
    have hq : (Q : ℝ) ^ 2 ≤ 1 + (Q : ℝ) ^ 4 := by nlinarith [sq_nonneg ((Q : ℝ) ^ 2 - 1)]
    have := mul_le_mul_of_nonneg_left hq (hr_nn Q)
    linarith
  have hr_m1 : Summable (fun Q : ℤ => r Q * |(Q : ℝ)|) := by
    refine Summable.of_nonneg_of_le (fun Q => mul_nonneg (hr_nn Q) (abs_nonneg _)) (fun Q => ?_)
      (hr_sum.add hr_m2)
    have hq : |(Q : ℝ)| ≤ 1 + (Q : ℝ) ^ 2 := by
      have : |(Q : ℝ)| ^ 2 = (Q : ℝ) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|(Q : ℝ)| - 1)]
    have := mul_le_mul_of_nonneg_left hq (hr_nn Q)
    linarith
  have hsum_Q4 : Summable (fun Q : ℤ => r Q * (1 + ((Q : ℝ) - k) ^ 4)) := by
    -- `(Q - k)^4 ≤ 8 (Q^4 + k^4)` since `(a + b)^4 ≤ 8 (a^4 + b^4)`
    have hpow4 : ∀ a b : ℝ, (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b => by
      have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
      have h2 : (a - b) ^ 4 ≤ 4 * (a ^ 2 + b ^ 2) ^ 2 := by
        have := mul_le_mul h1 h1 (sq_nonneg _) (by positivity)
        linarith
      have h3 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
      linarith
    refine Summable.of_nonneg_of_le (fun Q => mul_nonneg (hr_nn Q) (by positivity)) (fun Q => ?_)
      ((hr_sum.mul_left (1 + 8 * k ^ 4)).add (hr_m4.mul_left 8))
    have hle := hpow4 (Q : ℝ) k
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + ((Q : ℝ) - k) ^ 4 ≤ (1 + 8 * k ^ 4) + 8 * (Q : ℝ) ^ 4)
      (hr_nn Q)
    linarith
  -- Complex summability of the three tilted moments `j = 0, 1, 2`
  have hsum_m0C : Summable (fun Q : ℤ => (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))) := by
    refine Summable.of_norm_bounded (g := r) hr_sum fun Q => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn Q)]
    have hunit : ‖Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hunit, mul_one]
  have hsum_m1C : Summable (fun Q : ℤ => (r Q : ℂ) * (Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))) := by
    refine Summable.of_norm_bounded (g := fun Q => r Q * |(Q : ℝ)|) hr_m1 fun Q => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn Q), Complex.norm_intCast]
    have hunit : ‖Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hunit, mul_one]
  have hsum_m2C : Summable (fun Q : ℤ => (r Q : ℂ) * (Q : ℂ) ^ 2 * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))) := by
    refine Summable.of_norm_bounded (g := fun Q => r Q * (Q : ℝ) ^ 2) hr_m2 fun Q => ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hr_nn Q), Complex.norm_intCast, sq_abs]
    have hunit : ‖Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hunit, mul_one]
  -- Exact identity for the `O(1/M2)` leading term summed over `Q : ℤ`
  let L : ℂ := (((-(2 * Real.pi ^ 2 / varW W) : ℝ) : ℂ) *
    (regMom r g 2 - 2 * regMom r g 1 * (k : ℂ)))
  have hmain_sum : ∀ M2 : ℕ, 2 ≤ M2 →
      (∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
        (((1 + (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * ((Q : ℝ) - k) ^ 2) / (M2 : ℝ) : ℝ) : ℂ))) =
        L / (M2 : ℂ) := by
    intro M2 hM2
    have hMpos : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast (by omega : 0 < M2)
    have hMC : (M2 : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
    let a0 : ℂ := 1 + ((kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * k ^ 2 : ℝ) : ℂ) / (M2 : ℂ)
    let a1 : ℂ := ((4 * Real.pi ^ 2 / varW W * k : ℝ) : ℂ) / (M2 : ℂ)
    let a2 : ℂ := ((-(2 * Real.pi ^ 2 / varW W) : ℝ) : ℂ) / (M2 : ℂ)
    have hterm : ∀ Q : ℤ,
        (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
          (((1 + (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * ((Q : ℝ) - k) ^ 2) / (M2 : ℝ) : ℝ) : ℂ)) =
        (a0 * ((r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))) +
          a1 * ((r Q : ℂ) * (Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)))) +
          a2 * ((r Q : ℂ) * (Q : ℂ) ^ 2 * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))) := by
      intro Q; dsimp only [a0, a1, a2]; push_cast; ring
    rw [tsum_congr hterm,
      (hsum_m0C.mul_left a0 |>.add (hsum_m1C.mul_left a1)).tsum_add (hsum_m2C.mul_left a2),
      (hsum_m0C.mul_left a0).tsum_add (hsum_m1C.mul_left a1),
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
    have h0eq : (∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))) = regMom r g 0 := by
      unfold regMom; refine tsum_congr fun Q => by simp
    have h1eq : (∑' Q : ℤ, (r Q : ℂ) * (Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))) = regMom r g 1 := by
      unfold regMom; refine tsum_congr fun Q => by simp
    have h2eq : (∑' Q : ℤ, (r Q : ℂ) * (Q : ℂ) ^ 2 * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))) = regMom r g 2 := rfl
    rw [h0eq, h1eq, h2eq, hS0, mul_zero, zero_add]
    dsimp only [L, a1, a2]; push_cast; field_simp [hMC]; ring
  -- Bound `‖M2 * scaledRegSum W M2 g r k - L‖ ≤ (C * ∑ r(Q) (1 + (Q - k)^4)) / M2 → 0`
  let B : ℝ := C * ∑' Q : ℤ, r Q * (1 + ((Q : ℝ) - k) ^ 4)
  have hlim0 : Tendsto (fun M2 : ℕ => B / (M2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hlim0)
  filter_upwards [eventually_ge_atTop 2] with M2 hM2
  have hMpos : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast (by omega : 0 < M2)
  have hMC : (M2 : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  -- Express difference as `M2 * ∑' Q, r Q * exp(i g Q) * (scaledRho - main)`
  have hsum_scaled : Summable (fun Q : ℤ =>
      (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (scaledRho W M2 ((Q : ℝ) - k) : ℂ)) := by
    obtain ⟨Cu, _, hbu⟩ := scaledRho_uniform_bound W
    refine Summable.of_norm_bounded (g := fun Q => Cu * r Q) (hr_sum.mul_left Cu) fun Q => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn Q),
      Complex.norm_real, Real.norm_eq_abs]
    have hunit : ‖Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hunit, mul_one]
    calc r Q * |scaledRho W M2 ((Q : ℝ) - k)| ≤ r Q * Cu :=
          mul_le_mul_of_nonneg_left (hbu M2 hM2 _) (hr_nn Q)
      _ = Cu * r Q := mul_comm _ _
  have hsum_main : Summable (fun Q : ℤ =>
      (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
        (((1 + (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * ((Q : ℝ) - k) ^ 2) / (M2 : ℝ) : ℝ) : ℂ))) := by
    let a0 : ℂ := 1 + ((kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * k ^ 2 : ℝ) : ℂ) / (M2 : ℂ)
    let a1 : ℂ := ((4 * Real.pi ^ 2 / varW W * k : ℝ) : ℂ) / (M2 : ℂ)
    let a2 : ℂ := ((-(2 * Real.pi ^ 2 / varW W) : ℝ) : ℂ) / (M2 : ℂ)
    refine ((hsum_m0C.mul_left a0 |>.add (hsum_m1C.mul_left a1)).add (hsum_m2C.mul_left a2)).congr fun Q => ?_
    dsimp only [a0, a1, a2]; push_cast; ring
  have hdiff_eq : (M2 : ℂ) * scaledRegSum W M2 g r k - L =
      (M2 : ℂ) * ∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
        (((scaledRho W M2 ((Q : ℝ) - k) -
          (1 + (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * ((Q : ℝ) - k) ^ 2) / (M2 : ℝ)) : ℝ) : ℂ)) := by
    have hL : L = (M2 : ℂ) * (L / (M2 : ℂ)) := by field_simp [hMC]
    rw [hL, ← hmain_sum M2 hM2, ← mul_sub]
    congr 1
    unfold scaledRegSum
    rw [← hsum_scaled.tsum_sub hsum_main]
    refine tsum_congr fun Q => by push_cast; ring
  rw [Real.norm_eq_abs, abs_norm, hdiff_eq, norm_mul, Complex.norm_natCast]
  have hsum_norm : Summable (fun Q : ℤ =>
      ‖(r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
        (((scaledRho W M2 ((Q : ℝ) - k) -
          (1 + (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * ((Q : ℝ) - k) ^ 2) / (M2 : ℝ)) : ℝ) : ℂ))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun Q => ?_)
      (hsum_Q4.mul_left (C / (M2 : ℝ) ^ 2))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn Q), Complex.norm_real, Real.norm_eq_abs]
    have hunit : ‖Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hunit, mul_one]
    calc r Q * |scaledRho W M2 ((Q : ℝ) - k) -
          (1 + (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * ((Q : ℝ) - k) ^ 2) / (M2 : ℝ))|
        ≤ r Q * (C * (1 + ((Q : ℝ) - k) ^ 4) / (M2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hbd M2 hM2 ((Q : ℝ) - k)) (hr_nn Q)
      _ = C / (M2 : ℝ) ^ 2 * (r Q * (1 + ((Q : ℝ) - k) ^ 4)) := by ring
  have htsum_le : ‖∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
        (((scaledRho W M2 ((Q : ℝ) - k) -
          (1 + (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * ((Q : ℝ) - k) ^ 2) / (M2 : ℝ)) : ℝ) : ℂ))‖ ≤
      C / (M2 : ℝ) ^ 2 * ∑' Q : ℤ, r Q * (1 + ((Q : ℝ) - k) ^ 4) := by
    refine le_trans (norm_tsum_le_tsum_norm hsum_norm) ?_
    rw [← tsum_mul_left]
    refine hsum_norm.tsum_le_tsum (fun Q => ?_) (hsum_Q4.mul_left _)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn Q), Complex.norm_real, Real.norm_eq_abs]
    have hunit : ‖Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hunit, mul_one]
    calc r Q * |scaledRho W M2 ((Q : ℝ) - k) -
          (1 + (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * ((Q : ℝ) - k) ^ 2) / (M2 : ℝ))|
        ≤ r Q * (C * (1 + ((Q : ℝ) - k) ^ 4) / (M2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hbd M2 hM2 ((Q : ℝ) - k)) (hr_nn Q)
      _ = C / (M2 : ℝ) ^ 2 * (r Q * (1 + ((Q : ℝ) - k) ^ 4)) := by ring
  dsimp only [B]
  calc (M2 : ℝ) * ‖∑' Q : ℤ, _‖
      ≤ (M2 : ℝ) * (C / (M2 : ℝ) ^ 2 * ∑' Q : ℤ, r Q * (1 + ((Q : ℝ) - k) ^ 4)) :=
        mul_le_mul_of_nonneg_left htsum_le hMpos.le
    _ = C * (∑' Q : ℤ, r Q * (1 + ((Q : ℝ) - k) ^ 4)) / (M2 : ℝ) := by
        field_simp [hMpos.ne']

/-- **Part (3b) general theorem (vanishing leading sum `S_0(r, g) = 0`, finite 4th moment):**
for `M1 ≥ 1`, `φ ∈ (-π, π]`, and any nonnegative summable regulator `r` with
`Summable (fun Q => r Q * Q ^ 4)` and `regMom r g 0 = 0`, whenever
`regMom r g 2 - 2 * regMom r g 1 * meanChargeZero W M1 φ ≠ 0`, the normalized conditional weight
converges to the affine-weighted limit `p_0(n) * (S_2 - 2 S_1 k_n) / (S_2 - 2 S_1 ⟨k⟩_0)`.
- **Even vanishing order (`S_0 = S_1 = 0, S_2 ≠ 0`):** the affine factor is constant in `k_n` and
  cancels, recovering `p_0(n)` (`g' = 0`)!
- **Odd vanishing order (`S_0 = 0, S_1 ≠ 0`):** the limit is a non-constant affine multiple of `p_0(n)`. -/
theorem part3b_normCondReg_tendsto (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 1 ≤ M1)
    {φ : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi)
    {r : ℤ → ℝ} (hr_nn : ∀ Q, 0 ≤ r Q) (hr_sum : Summable r)
    (hr_m4 : Summable (fun Q : ℤ => r Q * (Q : ℝ) ^ 4))
    {g : ℝ} (hS0 : regMom r g 0 = 0)
    (hden_ne : regMom r g 2 - 2 * regMom r g 1 * (meanChargeZero W M1 φ : ℂ) ≠ 0) (n : ℤ) :
    Tendsto (fun M2 : ℕ => normCondReg W M1 M2 g r φ n) atTop
      (𝓝 ((p0Cond W M1 φ n : ℂ) *
        (regMom r g 2 - 2 * regMom r g 1 * (cosetCharge φ n : ℂ)) /
        (regMom r g 2 - 2 * regMom r g 1 * (meanChargeZero W M1 φ : ℂ)))) := by
  let S : Finset ℤ := (finite_support_rho_shift W hM1 (φ / (2 * Real.pi))).toFinset
  have hS_zero : ∀ m : ℤ, m ∉ S → rho W M1 (cosetCharge φ m) = 0 := by
    intro m hm; simp only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm; exact hm
  have hZpos : 0 < windowNormZero W M1 φ := windowNormZero_pos W hM1 hφ_lo hφ_hi
  have hZeq : windowNormZero W M1 φ = ∑ m ∈ S, rho W M1 (cosetCharge φ m) := by
    unfold windowNormZero; exact tsum_eq_sum fun m hm => hS_zero m hm
  have hmean_eq : meanChargeZero W M1 φ = ∑ m ∈ S, p0Cond W M1 φ m * cosetCharge φ m := by
    unfold meanChargeZero p0Cond
    exact tsum_eq_sum fun m hm => by rw [hS_zero m hm, zero_div, zero_mul]
  let c0 : ℂ := ((-(2 * Real.pi ^ 2 / varW W) : ℝ) : ℂ)
  have hc0_ne : c0 ≠ 0 := by
    dsimp only [c0]; exact_mod_cast (neg_ne_zero.mpr (div_ne_zero (by positivity) (varW_pos W).ne'))
  have hrew : (fun M2 : ℕ => normCondReg W M1 M2 g r φ n) =ᶠ[atTop]
      fun M2 : ℕ =>
        ((rho W M1 (cosetCharge φ n) : ℂ) * ((M2 : ℂ) * scaledRegSum W M2 g r (cosetCharge φ n))) /
          (∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * ((M2 : ℂ) * scaledRegSum W M2 g r (cosetCharge φ m))) := by
    filter_upwards [normCondReg_eventually_eq_scaled W hM1 g r φ n, eventually_ge_atTop 2] with M2 hEq hM2
    have hMC : (M2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < M2).ne'
    rw [hEq]
    have hnum_eq : (rho W M1 (cosetCharge φ n) : ℂ) * ((M2 : ℂ) * scaledRegSum W M2 g r (cosetCharge φ n)) =
        (M2 : ℂ) * ((rho W M1 (cosetCharge φ n) : ℂ) * scaledRegSum W M2 g r (cosetCharge φ n)) := by ring
    have hden_eq : (∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) *
        ((M2 : ℂ) * scaledRegSum W M2 g r (cosetCharge φ m))) =
        (M2 : ℂ) * ∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * scaledRegSum W M2 g r (cosetCharge φ m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hMC]
  refine Tendsto.congr' hrew.symm ?_
  have hnum : Tendsto (fun M2 : ℕ =>
      (rho W M1 (cosetCharge φ n) : ℂ) * ((M2 : ℂ) * scaledRegSum W M2 g r (cosetCharge φ n)))
      atTop (𝓝 ((rho W M1 (cosetCharge φ n) : ℂ) * (c0 * (regMom r g 2 - 2 * regMom r g 1 * (cosetCharge φ n : ℂ))))) :=
    (tendsto_mul_scaledRegSum_of_S0_eq_zero W hr_nn hr_sum hr_m4 hS0 (cosetCharge φ n)).const_mul _
  have hden : Tendsto (fun M2 : ℕ =>
      ∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * ((M2 : ℂ) * scaledRegSum W M2 g r (cosetCharge φ m)))
      atTop (𝓝 ((windowNormZero W M1 φ : ℂ) * (c0 * (regMom r g 2 - 2 * regMom r g 1 * (meanChargeZero W M1 φ : ℂ))))) := by
    have hsum_target : (windowNormZero W M1 φ : ℂ) *
        (c0 * (regMom r g 2 - 2 * regMom r g 1 * (meanChargeZero W M1 φ : ℂ))) =
        ∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) *
          (c0 * (regMom r g 2 - 2 * regMom r g 1 * (cosetCharge φ m : ℂ))) := by
      have h1 : (∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * (cosetCharge φ m : ℂ)) =
          (windowNormZero W M1 φ : ℂ) * (meanChargeZero W M1 φ : ℂ) := by
        rw [hmean_eq, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold p0Cond; push_cast
        have hZC : (windowNormZero W M1 φ : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
        field_simp [hZC]
      have h2 : ∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) *
          (c0 * (regMom r g 2 - 2 * regMom r g 1 * (cosetCharge φ m : ℂ))) =
          c0 * regMom r g 2 * (∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ)) -
          2 * c0 * regMom r g 1 * (∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * (cosetCharge φ m : ℂ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [h2, ← Complex.ofReal_sum, ← hZeq, h1]; ring
    rw [hsum_target]
    exact tendsto_finset_sum_gen S fun m _ =>
      (tendsto_mul_scaledRegSum_of_S0_eq_zero W hr_nn hr_sum hr_m4 hS0 (cosetCharge φ m)).const_mul _
  have hden_tot_ne : (windowNormZero W M1 φ : ℂ) *
      (c0 * (regMom r g 2 - 2 * regMom r g 1 * (meanChargeZero W M1 φ : ℂ))) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hZpos.ne') (mul_ne_zero hc0_ne hden_ne)
  have hlim := hnum.div hden hden_tot_ne
  have hsimp : (rho W M1 (cosetCharge φ n) : ℂ) *
      (c0 * (regMom r g 2 - 2 * regMom r g 1 * (cosetCharge φ n : ℂ))) /
      ((windowNormZero W M1 φ : ℂ) * (c0 * (regMom r g 2 - 2 * regMom r g 1 * (meanChargeZero W M1 φ : ℂ)))) =
      (p0Cond W M1 φ n : ℂ) * (regMom r g 2 - 2 * regMom r g 1 * (cosetCharge φ n : ℂ)) /
        (regMom r g 2 - 2 * regMom r g 1 * (meanChargeZero W M1 φ : ℂ)) := by
    unfold p0Cond; push_cast
    have hZC : (windowNormZero W M1 φ : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
    field_simp [hZC, hc0_ne, hden_ne]
  rwa [hsimp] at hlim

/-- **Part (3b-even) corollary (`S_0 = S_1 = 0, S_2 ≠ 0`):**
for `M1 ≥ 1`, `φ ∈ (-π, π]`, and any nonnegative summable regulator `r` with
`Summable (fun Q => r Q * Q ^ 4)`, even though the leading `O(1)` sum vanishes, the first
non-vanishing `O(1/M2)` term is constant in `k`, so it cancels in normalization and **still
recovers `p_0(n)` (`g' = 0`)**! -/
theorem part3b_even_order_recovers_zero_angle (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 1 ≤ M1)
    {φ : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi)
    {r : ℤ → ℝ} (hr_nn : ∀ Q, 0 ≤ r Q) (hr_sum : Summable r)
    (hr_m4 : Summable (fun Q : ℤ => r Q * (Q : ℝ) ^ 4))
    {g : ℝ} (hS0 : regMom r g 0 = 0) (hS1 : regMom r g 1 = 0) (hS2 : regMom r g 2 ≠ 0) (n : ℤ) :
    Tendsto (fun M2 : ℕ => normCondReg W M1 M2 g r φ n) atTop
      (𝓝 ((p0Cond W M1 φ n : ℝ) : ℂ)) := by
  have hden : regMom r g 2 - 2 * regMom r g 1 * (meanChargeZero W M1 φ : ℂ) ≠ 0 := by
    rw [hS1]; simpa using hS2
  have h := part3b_normCondReg_tendsto W hM1 hφ_lo hφ_hi hr_nn hr_sum hr_m4 hS0 hden n
  rw [hS1] at h
  simpa [mul_div_cancel_right₀ _ hS2] using h

/-- Concrete even-vanishing-order witness (`d = 2`): binomial regulator `r(0) = 2, r(±1) = 1` at `g = π`
has `S_0 = 0, S_1 = 0, S_2 = -2 ≠ 0`, so `normCondReg → p_0` (`g' = 0`) for every `M1 ≥ 1` and
`φ ∈ (-π, π]` (`part3b_binomialReg_at_pi`). -/
def binomialReg (Q : ℤ) : ℝ :=
  if Q = 0 then 2 else if |Q| = 1 then 1 else 0

theorem binomialReg_at_pi_moments :
    regMom binomialReg Real.pi 0 = 0 ∧
    regMom binomialReg Real.pi 1 = 0 ∧
    regMom binomialReg Real.pi 2 = -2 := by
  have hsum : ∀ j : ℕ, regMom binomialReg Real.pi j =
      ∑ Q ∈ ({-1, 0, 1} : Finset ℤ),
        (binomialReg Q : ℂ) * (Q : ℂ) ^ j * Complex.exp (Complex.I * (Real.pi : ℂ) * (Q : ℂ)) := by
    intro j
    unfold regMom
    refine tsum_eq_sum fun Q hQ => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hQ
    have h0 : binomialReg Q = 0 := by
      unfold binomialReg
      rw [ite_eq_right_iff.mpr (fun h => absurd h hQ.2.1)]
      refine ite_eq_right_iff.mpr fun habs => ?_
      exfalso
      rcases abs_cases Q with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hQ.2.2 (by omega)
      · exact hQ.1 (by omega)
    rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hnegpi : Complex.exp (Complex.I * (Real.pi : ℂ) * (-1 : ℂ)) = -1 := by
    have : Complex.I * (Real.pi : ℂ) * (-1 : ℂ) = -((Real.pi : ℂ) * Complex.I) := by ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hval : binomialReg (-1) = 1 ∧ binomialReg 0 = 2 ∧ binomialReg 1 = 1 := by
    unfold binomialReg; norm_num
  rcases hval with ⟨hvm1, hv0, hv1⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum 0, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, hvm1, hv0, hv1, pow_zero, mul_one,
      mul_zero, Complex.exp_zero, hpi, hnegpi]
    norm_num
  · rw [hsum 1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, hvm1, hv0, hv1, pow_one, mul_one,
      mul_zero, Complex.exp_zero, hpi, hnegpi]
    norm_num
  · rw [hsum 2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, hvm1, hv0, hv1, mul_one, mul_zero,
      Complex.exp_zero, hpi, hnegpi]
    norm_num

theorem part3b_binomialReg_at_pi (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 1 ≤ M1)
    {φ : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) (n : ℤ) :
    Tendsto (fun M2 : ℕ => normCondReg W M1 M2 Real.pi binomialReg φ n) atTop
      (𝓝 ((p0Cond W M1 φ n : ℝ) : ℂ)) := by
  have ⟨h0, h1, h2⟩ := binomialReg_at_pi_moments
  have hnn : ∀ Q, 0 ≤ binomialReg Q := fun Q => by unfold binomialReg; split_ifs <;> norm_num
  have hfin : ∀ j : ℕ, Summable (fun Q : ℤ => binomialReg Q * (Q : ℝ) ^ j) := fun j => by
    refine summable_of_ne_finset_zero (s := ({-1, 0, 1} : Finset ℤ)) fun Q hQ => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hQ
    have h0' : binomialReg Q = 0 := by
      unfold binomialReg
      rw [ite_eq_right_iff.mpr (fun h => absurd h hQ.2.1)]
      refine ite_eq_right_iff.mpr fun habs => ?_
      exfalso
      rcases abs_cases Q with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hQ.2.2 (by omega)
      · exact hQ.1 (by omega)
    rw [h0', zero_mul]
  exact part3b_even_order_recovers_zero_angle W hM1 hφ_lo hφ_hi hnn
    (by simpa using hfin 0) (hfin 4) h0 h1 (by rw [h2]; norm_num) n

/-- **Part (3b-odd) NON-EXPONENTIALITY OBSTRUCTION:**
whenever `|S_{M1}(φ)| ≥ 3` (three consecutive support points `n, n+1, n+2`, which holds for ALL
`M1 ≥ 4` any `φ`, and `M1 = 3, φ ∈ (-π, π)`), a non-constant affine factor `a + b k` (`b ≠ 0`)
multiplying `ρ_{M1}(k)` CANNOT be written as `C * ρ_{M1}(k) * exp(i g' k)` for ANY `C ≠ 0` and
ANY `g' : ℂ` (neither real nor complex)! -/
theorem not_expConditionalForm_of_affine_three_support {W : PlaquetteWeight} {M1 : ℕ} {φ : ℝ}
    {a b : ℂ} (hb : b ≠ 0) (n : ℤ)
    (hn0 : 0 < rho W M1 (cosetCharge φ n))
    (hn1 : 0 < rho W M1 (cosetCharge φ (n + 1)))
    (hn2 : 0 < rho W M1 (cosetCharge φ (n + 2))) :
    ¬ ∃ g' : ℂ, HasExpConditionalForm W M1 φ
        (fun m => (rho W M1 (cosetCharge φ m) : ℂ) * (a + b * (cosetCharge φ m : ℂ))) g' := by
  rintro ⟨g', C, hC, hw⟩
  have hpt : ∀ m : ℤ, 0 < rho W M1 (cosetCharge φ m) →
      a + b * (cosetCharge φ m : ℂ) = C * Complex.exp (Complex.I * g' * (cosetCharge φ m : ℂ)) := by
    intro m hm
    have h := hw m
    have hr : (rho W M1 (cosetCharge φ m) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have h' : (rho W M1 (cosetCharge φ m) : ℂ) * (a + b * (cosetCharge φ m : ℂ)) =
        (rho W M1 (cosetCharge φ m) : ℂ) * (C * Complex.exp (Complex.I * g' * (cosetCharge φ m : ℂ))) := by
      linear_combination h
    exact mul_left_cancel₀ hr h'
  have e0 := hpt n hn0
  have e1 := hpt (n + 1) hn1
  have e2 := hpt (n + 2) hn2
  -- For any geometric progression `u_j = C * r^j`, `u₁² = u₀ * u₂`.
  -- For an affine progression `u_j = u₀ + j * b`, `u₁² - u₀ * u₂ = b² ≠ 0`!
  have hgeom : (a + b * (cosetCharge φ (n + 1) : ℂ)) ^ 2 =
      (a + b * (cosetCharge φ n : ℂ)) * (a + b * (cosetCharge φ (n + 2) : ℂ)) := by
    rw [e0, e1, e2]
    have hadd : Complex.I * g' * (cosetCharge φ n : ℂ) + Complex.I * g' * (cosetCharge φ (n + 2) : ℂ) =
        2 * (Complex.I * g' * (cosetCharge φ (n + 1) : ℂ)) := by
      unfold cosetCharge; push_cast; ring
    calc (C * Complex.exp (Complex.I * g' * (cosetCharge φ (n + 1) : ℂ))) ^ 2
        = C ^ 2 * Complex.exp (2 * (Complex.I * g' * (cosetCharge φ (n + 1) : ℂ))) := by
          rw [mul_pow, ← Complex.exp_natCast_mul]; push_cast; ring
      _ = C ^ 2 * Complex.exp (Complex.I * g' * (cosetCharge φ n : ℂ) +
            Complex.I * g' * (cosetCharge φ (n + 2) : ℂ)) := by rw [← hadd]
      _ = C * Complex.exp (Complex.I * g' * (cosetCharge φ n : ℂ)) *
            (C * Complex.exp (Complex.I * g' * (cosetCharge φ (n + 2) : ℂ))) := by
          rw [Complex.exp_add]; ring
  have hlin : (a + b * (cosetCharge φ (n + 1) : ℂ)) ^ 2 -
      (a + b * (cosetCharge φ n : ℂ)) * (a + b * (cosetCharge φ (n + 2) : ℂ)) = b ^ 2 := by
    unfold cosetCharge; push_cast; ring
  have hb2 : b ^ 2 = 0 := by linear_combination hgeom - hlin
  exact hb (sq_eq_zero_iff.mp hb2)

/-- **Part (3) sharp cutoff `r_N` at every Dirichlet root `g_{N, p} = 2 π p / (2 N + 1)`
(`M1 ≥ 1, φ ∈ (-π, π], N ≥ 1, 1 ≤ p ≤ 2 N`):**
- Denominator `1 + 2 i tan(g_{N, p} / 2) * ⟨k⟩_0` NEVER vanishes (real part is `1 ≠ 0`),
- Limiting conditional weight is `p_0(n) * (1 + 2 i tan(g_{N, p} / 2) * k_n) / (1 + 2 i tan(g_{N, p} / 2) * ⟨k⟩_0)`! -/
theorem part3_sharpReg_at_root (W : PlaquetteWeight) {M1 N p : ℕ}
    (hM1 : 1 ≤ M1) (hN : 1 ≤ N) (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * N)
    {φ : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) (n : ℤ) :
    let g_p : ℝ := 2 * Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1)
    let denom : ℂ := 1 + 2 * Complex.I * (Real.tan (g_p / 2) : ℂ) * (meanChargeZero W M1 φ : ℂ)
    denom ≠ 0 ∧
    Tendsto (fun M2 : ℕ => normCondReg W M1 M2 g_p (sharpReg N) φ n) atTop
      (𝓝 ((p0Cond W M1 φ n : ℂ) *
        (1 + 2 * Complex.I * (Real.tan (g_p / 2) : ℂ) * (cosetCharge φ n : ℂ)) / denom)) := by
  intro g_p denom
  have hdir : dirichletKernel N g_p = 0 ∧ dirichletMom2 N g_p ≠ 0 ∧
      dirichletMom1 N g_p / (-dirichletMom2 N g_p) = Complex.I * (Real.tan (g_p / 2) : ℂ) :=
    dirichlet_at_root hN hp1 hp2
  rcases hdir with ⟨hD0, hM2_ne, hratio⟩
  have hS0 : regMom (sharpReg N) g_p 0 = 0 := by rw [regMom_sharpReg_zero]; exact hD0
  have hS1_eq : regMom (sharpReg N) g_p 1 = -(Complex.I * (Real.tan (g_p / 2) : ℂ)) * regMom (sharpReg N) g_p 2 := by
    rw [regMom_sharpReg_one, regMom_sharpReg_two]
    have hneg : -dirichletMom2 N g_p ≠ 0 := neg_ne_zero.mpr hM2_ne
    have h := (div_eq_iff hneg).mp hratio
    linear_combination h
  have hS2_ne : regMom (sharpReg N) g_p 2 ≠ 0 := by rw [regMom_sharpReg_two]; exact hM2_ne
  have hdenom_re : denom.re = 1 := by
    dsimp only [denom]
    set t : ℝ := Real.tan (g_p / 2)
    simp [Complex.mul_re]
  have hdenom_ne : denom ≠ 0 := fun h => by rw [h, Complex.zero_re] at hdenom_re; norm_num at hdenom_re
  have hden_aff : regMom (sharpReg N) g_p 2 - 2 * regMom (sharpReg N) g_p 1 * (meanChargeZero W M1 φ : ℂ) =
      regMom (sharpReg N) g_p 2 * denom := by
    rw [hS1_eq]; dsimp only [denom]; ring
  have hnum_aff : regMom (sharpReg N) g_p 2 - 2 * regMom (sharpReg N) g_p 1 * (cosetCharge φ n : ℂ) =
      regMom (sharpReg N) g_p 2 * (1 + 2 * Complex.I * (Real.tan (g_p / 2) : ℂ) * (cosetCharge φ n : ℂ)) := by
    rw [hS1_eq]; ring
  have hr_sum : Summable (sharpReg N) := by
    simpa using sharpReg_summable_pow N 0
  have hr_m4 : Summable (fun Q : ℤ => sharpReg N Q * (Q : ℝ) ^ 4) := by
    refine (sharpReg_summable_pow N 4).congr fun Q => ?_
    congr 1; rw [show |(Q : ℝ)| ^ 4 = (|(Q : ℝ)| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hlim := part3b_normCondReg_tendsto W hM1 hφ_lo hφ_hi (sharpReg_nonneg N) hr_sum hr_m4 hS0
    (by rw [hden_aff]; exact mul_ne_zero hS2_ne hdenom_ne) n
  rw [hnum_aff, hden_aff] at hlim
  have hsimp : (p0Cond W M1 φ n : ℂ) *
      (regMom (sharpReg N) g_p 2 * (1 + 2 * Complex.I * (Real.tan (g_p / 2) : ℂ) * (cosetCharge φ n : ℂ))) /
      (regMom (sharpReg N) g_p 2 * denom) =
      (p0Cond W M1 φ n : ℂ) *
        (1 + 2 * Complex.I * (Real.tan (g_p / 2) : ℂ) * (cosetCharge φ n : ℂ)) / denom := by
    field_simp [hS2_ne, hdenom_ne]
  rw [hsimp] at hlim
  exact ⟨hdenom_ne, hlim⟩

/-- Helper: `tan(g_p / 2) ≠ 0` at every Dirichlet root `g_p = 2 π p / (2 N + 1)` (`1 ≤ N, 1 ≤ p ≤ 2 N`). -/
lemma tan_half_dirichlet_root_ne_zero {N p : ℕ} (hN : 1 ≤ N) (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * N) :
    Real.tan ((2 * Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1)) / 2) ≠ 0 := by
  have hden_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have harg : (2 * Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1)) / 2 =
      Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1) := by ring
  rw [harg, Real.tan_eq_sin_div_cos]
  have hlo : 0 < Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1) := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    positivity
  have hhi : Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1) < Real.pi := by
    rw [div_lt_iff₀ hden_pos]
    have : (p : ℝ) < 2 * (N : ℝ) + 1 := by exact_mod_cast (by omega : p < 2 * N + 1)
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hlo hhi).ne'
  have hcos_ne : Real.cos (Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1)) ≠ 0 := by
    intro hcos0
    rw [Real.cos_eq_zero_iff] at hcos0
    obtain ⟨m, hm⟩ := hcos0
    have hmul : (p : ℝ) = ((2 * m + 1 : ℤ) : ℝ) * (2 * (N : ℝ) + 1) / 2 := by
      have h1 : Real.pi * (p : ℝ) = ((2 * m + 1 : ℤ) : ℝ) * Real.pi / 2 * (2 * (N : ℝ) + 1) := by
        have h2 : Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1) = ((2 * m + 1 : ℤ) : ℝ) * Real.pi / 2 := by
          push_cast; linarith
        exact (div_eq_iff hden_pos.ne').mp h2
      have : Real.pi * (p : ℝ) = Real.pi * (((2 * m + 1 : ℤ) : ℝ) * (2 * (N : ℝ) + 1) / 2) := by
        linarith
      exact mul_left_cancel₀ Real.pi_ne_zero this
    have hint : ((2 * (p : ℤ) : ℤ) : ℝ) = (((2 * m + 1) * (2 * (N : ℤ) + 1) : ℤ) : ℝ) := by
      push_cast at hmul ⊢; linarith
    have hintZ : (2 * (p : ℤ)) = (2 * m + 1) * (2 * (N : ℤ) + 1) := by exact_mod_cast hint
    have hmod := congr_arg (· % 2) hintZ
    simp [Int.mul_emod, Int.add_emod] at hmod
  exact div_ne_zero hsin_ne hcos_ne

/-- **Exponential-form classification across all `|S_{M1}(φ)| ≥ 2` cases for sharp cutoff `r_N` at
a Dirichlet root `g_p = 2 π p / (2 N + 1)` (`1 ≤ N, 1 ≤ p ≤ 2 N`)** (excluding all `g' : ℂ` when
`|S_{M1}(φ)| ≥ 3` and classifying real `g' : ℝ` when `|S_{M1}(φ)| = 2`; 1-point supports `M1 = 1`
and `(M1 = 2, φ = 0)` are outside these three cases):
1. If `M1 ≥ 4` (any `φ ∈ (-π, π]`) or `M1 = 3, φ ∈ (-π, π)`: NO `g' : ℂ` (real or complex) fits!
2. If `M1 ∈ {2, 3}` and `φ = π` (2-point support `{-1/2, +1/2}`): **exceptionally** fits
   `HasRealExpConditionalForm` with real **`g' = g_p`**!
3. If `M1 = 2` and `φ ∈ (-π, π) \ {0}`: NO real `g' : ℝ` fits `HasRealExpConditionalForm`. -/
theorem part3_sharpReg_at_root_exp_classification (W : PlaquetteWeight) {N p : ℕ}
    (hN : 1 ≤ N) (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * N) :
    let g_p : ℝ := 2 * Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1)
    let limWt (M1 : ℕ) (φ : ℝ) (n : ℤ) : ℂ :=
      (p0Cond W M1 φ n : ℂ) *
        (1 + 2 * Complex.I * (Real.tan (g_p / 2) : ℂ) * (cosetCharge φ n : ℂ)) /
        (1 + 2 * Complex.I * (Real.tan (g_p / 2) : ℂ) * (meanChargeZero W M1 φ : ℂ))
    -- (a) `|S_{M1}(φ)| ≥ 3`: NO complex or real `g'` exists
    (∀ M1 : ℕ, ∀ φ : ℝ, -Real.pi < φ → φ ≤ Real.pi →
      (4 ≤ M1 ∨ (M1 = 3 ∧ φ < Real.pi)) →
      ¬ ∃ g' : ℂ, HasExpConditionalForm W M1 φ (limWt M1 φ) g') ∧
    -- (b) `|S_{M1}(π)| = 2` (`M1 = 2` or `M1 = 3`): matches REAL `g' = g_p`!
    (∀ M1 : ℕ, (M1 = 2 ∨ M1 = 3) →
      HasRealExpConditionalForm W M1 Real.pi (limWt M1 Real.pi) g_p) ∧
    -- (c) `M1 = 2` with `φ ∈ (-π, π) \ {0}`: NO real `g' : ℝ` fits!
    (∀ φ : ℝ, -Real.pi < φ → φ < Real.pi → φ ≠ 0 →
      ¬ ∃ g' : ℝ, HasRealExpConditionalForm W 2 φ (limWt 2 φ) g') := by
  intro g_p limWt
  have htan_ne : Real.tan (g_p / 2) ≠ 0 := tan_half_dirichlet_root_ne_zero hN hp1 hp2
  have hden_pos_ne : ∀ M1 : ℕ, ∀ φ : ℝ,
      (1 + 2 * Complex.I * (Real.tan (g_p / 2) : ℂ) * (meanChargeZero W M1 φ : ℂ)) ≠ 0 := by
    intro M1 φ h
    set t : ℝ := Real.tan (g_p / 2)
    have hre := congr_arg Complex.re h
    simp [Complex.mul_re] at hre
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Three consecutive support points obstruct ANY `g' : ℂ`
    intro M1 φ hφ_lo hφ_hi hcase
    obtain ⟨n, hn0, hn1, hn2⟩ := exists_three_consecutive_support W hφ_lo hφ_hi hcase
    have hZpos : 0 < windowNormZero W M1 φ := windowNormZero_pos W (by omega) hφ_lo hφ_hi
    let denom : ℂ := 1 + 2 * Complex.I * (Real.tan (g_p / 2) : ℂ) * (meanChargeZero W M1 φ : ℂ)
    have hden_ne : denom ≠ 0 := hden_pos_ne M1 φ
    have hscale_ne : ((windowNormZero W M1 φ : ℂ) * denom) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hZpos.ne') hden_ne
    have hlim_eq : limWt M1 φ = fun m =>
        (rho W M1 (cosetCharge φ m) : ℂ) *
          (((windowNormZero W M1 φ : ℂ) * denom)⁻¹ +
            (2 * Complex.I * (Real.tan (g_p / 2) : ℂ) / ((windowNormZero W M1 φ : ℂ) * denom)) *
              (cosetCharge φ m : ℂ)) := by
      ext m; dsimp only [limWt, denom]; unfold p0Cond
      rw [Complex.ofReal_div]
      have hZC : (windowNormZero W M1 φ : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
      set tC : ℂ := (Real.tan (g_p / 2) : ℂ)
      field_simp [hZC, hden_ne]
    rw [hlim_eq]
    have hb_ne : 2 * Complex.I * (Real.tan (g_p / 2) : ℂ) / ((windowNormZero W M1 φ : ℂ) * denom) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by exact_mod_cast htan_ne)) hscale_ne
    exact not_expConditionalForm_of_affine_three_support hb_ne n hn0 hn1 hn2
  · -- (b) `φ = π`, `M1 ∈ {2, 3}`: support is `{-1, 0}` corresponding to `k = -1/2, +1/2`!
    intro M1 hM1
    have hZpos : 0 < windowNormZero W M1 Real.pi :=
      windowNormZero_pos W (by omega) (by linarith [Real.pi_pos]) le_rfl
    let denom : ℂ := 1 + 2 * Complex.I * (Real.tan (g_p / 2) : ℂ) * (meanChargeZero W M1 Real.pi : ℂ)
    have hden_ne : denom ≠ 0 := hden_pos_ne M1 Real.pi
    have hcos_ne : Real.cos (g_p / 2) ≠ 0 := by
      intro hc; rw [Real.tan_eq_sin_div_cos, hc, div_zero] at htan_ne; exact htan_ne rfl
    have hcos_neC : (Real.cos (g_p / 2) : ℂ) ≠ 0 := by exact_mod_cast hcos_ne
    -- Key identity at `k = ±1/2`: `1 + 2 i tan(g/2) k = (cos(g/2))⁻¹ * exp(i g k)`!
    have hkey : ∀ s : ℝ, (s = -1 / 2 ∨ s = 1 / 2) →
        1 + 2 * Complex.I * (Real.tan (g_p / 2) : ℂ) * (s : ℂ) =
          (Real.cos (g_p / 2) : ℂ)⁻¹ * Complex.exp (Complex.I * (g_p : ℂ) * (s : ℂ)) := by
      intro s hs
      rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
      rcases hs with rfl | rfl
      · have hexp : Complex.exp (Complex.I * (g_p : ℂ) * ((-1 / 2 : ℝ) : ℂ)) =
            (Real.cos (g_p / 2) : ℂ) - Complex.I * (Real.sin (g_p / 2) : ℂ) := by
          have h1 : Complex.I * (g_p : ℂ) * ((-1 / 2 : ℝ) : ℂ) = ((-(g_p / 2) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg]
          rw [Complex.ofReal_neg]; ring
        rw [hexp]
        have hs1 : ((-1 / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) := by push_cast; ring
        rw [hs1]
        set cC : ℂ := (Real.cos (g_p / 2) : ℂ)
        set sC : ℂ := (Real.sin (g_p / 2) : ℂ)
        field_simp [hcos_neC]; ring
      · have hexp : Complex.exp (Complex.I * (g_p : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
            (Real.cos (g_p / 2) : ℂ) + Complex.I * (Real.sin (g_p / 2) : ℂ) := by
          have h1 : Complex.I * (g_p : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((g_p / 2 : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          ring
        rw [hexp]
        have hs1 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
        rw [hs1]
        set cC : ℂ := (Real.cos (g_p / 2) : ℂ)
        set sC : ℂ := (Real.sin (g_p / 2) : ℂ)
        field_simp [hcos_neC]
    refine ⟨((windowNormZero W M1 Real.pi : ℂ) * denom * (Real.cos (g_p / 2) : ℂ))⁻¹,
      inv_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast hZpos.ne') hden_ne) hcos_neC),
      fun n => ?_⟩
    have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    by_cases hn : n = -1 ∨ n = 0
    · have hk : cosetCharge Real.pi n = -1 / 2 ∨ cosetCharge Real.pi n = 1 / 2 := by
        unfold cosetCharge; rw [hhalf]
        rcases hn with rfl | rfl
        · left; norm_num
        · right; norm_num
      dsimp only [limWt, denom]; unfold p0Cond
      rw [Complex.ofReal_div, hkey (cosetCharge Real.pi n) hk]
      have hZC : (windowNormZero W M1 Real.pi : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
      set cC : ℂ := (Real.cos (g_p / 2) : ℂ)
      field_simp [hZC, hden_ne, hcos_neC]
    · -- Outside `n ∈ {-1, 0}`, `|n + 1/2| ≥ 3/2 ≥ M1 / 2` so `rho W M1 = 0`!
      push Not at hn
      have hge : (M1 : ℝ) / 2 ≤ |cosetCharge Real.pi n| := by
        unfold cosetCharge; rw [hhalf]
        have hM1_le3 : (M1 : ℝ) / 2 ≤ 3 / 2 := by rcases hM1 with rfl | rfl <;> norm_num
        have h32 : (3 / 2 : ℝ) ≤ |(n : ℝ) + 1 / 2| := by
          rcases lt_or_gt_of_ne hn.2 with hlt | hgt
          · have hle2 : n ≤ -2 := by omega
            have : (n : ℝ) ≤ -2 := by exact_mod_cast hle2
            exact le_trans (by linarith) (neg_le_abs _)
          · have hge1 : 1 ≤ n := by omega
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge1
            exact le_trans (by linarith) (le_abs_self _)
        linarith
      have hzero : rho W M1 (cosetCharge Real.pi n) = 0 := rho_eq_zero_of_abs_ge W (by omega) hge
      dsimp only [limWt]; unfold p0Cond
      rw [hzero]; simp
  · -- (c) `M1 = 2, φ ∈ (-π, π) \ {0}`: two adjacent support points `k₀, k₀ + 1` with `k₀ ≠ -1/2`,
    -- so `|1 + 2 i tan(g/2) k₀| ≠ |1 + 2 i tan(g/2) (k₀ + 1)|`, ruling out any REAL `g'`!
    intro φ hφ_lo hφ_lt hφ0
    rintro ⟨g', C, hC, hw⟩
    obtain ⟨n, hn0, hn1⟩ := exists_adjacent_support W hφ_lo hφ_lt.le (Or.inr ⟨rfl, hφ0⟩)
    have hZpos : 0 < windowNormZero W 2 φ := windowNormZero_pos W (by omega) hφ_lo hφ_lt.le
    set t : ℝ := Real.tan (g_p / 2)
    let denom : ℂ := 1 + 2 * Complex.I * (t : ℂ) * (meanChargeZero W 2 φ : ℂ)
    have hden_ne : denom ≠ 0 := hden_pos_ne 2 φ
    have hnorm_eq : ∀ m : ℤ, 0 < rho W 2 (cosetCharge φ m) →
        ‖1 + 2 * Complex.I * (t : ℂ) * (cosetCharge φ m : ℂ)‖ =
          ‖C‖ * windowNormZero W 2 φ * ‖denom‖ := by
      intro m hm
      have h' := hw m
      dsimp only [limWt] at h'
      unfold p0Cond at h'
      rw [Complex.ofReal_div] at h'
      have hZC : (windowNormZero W 2 φ : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
      have hrC : (rho W 2 (cosetCharge φ m) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have h1 : 1 + 2 * Complex.I * (t : ℂ) * (cosetCharge φ m : ℂ) =
          C * (windowNormZero W 2 φ : ℂ) * denom *
            Complex.exp (Complex.I * (g' : ℂ) * (cosetCharge φ m : ℂ)) := by
        have hmul1 : (rho W 2 (cosetCharge φ m) : ℂ) / (windowNormZero W 2 φ : ℂ) *
            (1 + 2 * Complex.I * (t : ℂ) * (cosetCharge φ m : ℂ)) =
            C * (rho W 2 (cosetCharge φ m) : ℂ) *
              Complex.exp (Complex.I * (g' : ℂ) * (cosetCharge φ m : ℂ)) * denom :=
          (div_eq_iff hden_ne).mp h'
        have hmul2 : (rho W 2 (cosetCharge φ m) : ℂ) *
            (1 + 2 * Complex.I * (t : ℂ) * (cosetCharge φ m : ℂ)) =
            (rho W 2 (cosetCharge φ m) : ℂ) *
              (C * (windowNormZero W 2 φ : ℂ) * denom *
                Complex.exp (Complex.I * (g' : ℂ) * (cosetCharge φ m : ℂ))) := by
          have h3 := congr_arg (· * (windowNormZero W 2 φ : ℂ)) hmul1
          have hdiv : (rho W 2 (cosetCharge φ m) : ℂ) / (windowNormZero W 2 φ : ℂ) *
              (1 + 2 * Complex.I * (t : ℂ) * (cosetCharge φ m : ℂ)) * (windowNormZero W 2 φ : ℂ) =
              (rho W 2 (cosetCharge φ m) : ℂ) * (1 + 2 * Complex.I * (t : ℂ) * (cosetCharge φ m : ℂ)) := by
            rw [mul_right_comm, div_mul_cancel₀ _ hZC]
          rw [hdiv] at h3
          linear_combination h3
        exact mul_left_cancel₀ hrC hmul2
      rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
      have hunit : ‖Complex.exp (Complex.I * (g' : ℂ) * (cosetCharge φ m : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [hunit, mul_one]
    have hnorm0 := hnorm_eq n hn0
    have hnorm1 := hnorm_eq (n + 1) hn1
    have hsq_eq : ‖1 + 2 * Complex.I * (t : ℂ) * (cosetCharge φ n : ℂ)‖ ^ 2 =
        ‖1 + 2 * Complex.I * (t : ℂ) * (cosetCharge φ (n + 1) : ℂ)‖ ^ 2 := by
      rw [hnorm0, hnorm1]
    have hnsq : ∀ k : ℝ, ‖1 + 2 * Complex.I * (t : ℂ) * (k : ℂ)‖ ^ 2 =
        1 + (2 * t * k) ^ 2 := by
      intro k
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hnsq, hnsq] at hsq_eq
    have hdiff : (2 * t) ^ 2 * (2 * cosetCharge φ n + 1) = 0 := by
      have hk1 : cosetCharge φ (n + 1) = cosetCharge φ n + 1 := by unfold cosetCharge; push_cast; ring
      rw [hk1] at hsq_eq; linarith
    have htan2_ne : (2 * t) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero htan_ne)
    have hkn : 2 * cosetCharge φ n + 1 = 0 := (mul_eq_zero.mp hdiff).resolve_left htan2_ne
    -- `2 * (n + φ / (2π)) + 1 = 0` means `φ = -π * (2n + 1)`, impossible for `φ ∈ (-π, π)`!
    unfold cosetCharge at hkn
    have hφ_eq : φ = -(Real.pi * ((2 * n + 1 : ℤ) : ℝ)) := by
      have h1 : φ / Real.pi = -((2 * n + 1 : ℤ) : ℝ) := by push_cast; field_simp [Real.pi_ne_zero] at hkn ⊢; linarith
      exact (div_eq_iff Real.pi_ne_zero).mp h1 |> fun h => by linarith
    have hodd_abs : (1 : ℝ) ≤ |((2 * n + 1 : ℤ) : ℝ)| := by
      have hne0 : (2 * n + 1 : ℤ) ≠ 0 := by omega
      have h1 : (1 : ℤ) ≤ |2 * n + 1| := Int.one_le_abs hne0
      exact_mod_cast h1
    have hφ_abs : Real.pi ≤ |φ| := by
      rw [hφ_eq, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
      exact le_mul_of_one_le_right Real.pi_pos.le hodd_abs
    have hφ_abs_lt : |φ| < Real.pi := abs_lt.mpr ⟨hφ_lo, hφ_lt⟩
    linarith

/-- **Part (3c) Order-of-limits contrast — `N → ∞` first (at fixed `M1, M2 ≥ 1`):**
`normCondReg W M1 M2 g (sharpReg N) φ n` eventually stabilizes identically to
`normCondUnrestricted W M1 M2 g φ n` (`∀ᶠ N in atTop`). -/
theorem part3_sharpReg_N_first_stabilizes (W : PlaquetteWeight) {M1 M2 : ℕ}
    (hM1 : 1 ≤ M1) (hM2 : 1 ≤ M2) (g φ : ℝ) (n : ℤ) :
    ∀ᶠ N : ℕ in atTop,
      normCondReg W M1 M2 g (sharpReg N) φ n = normCondUnrestricted W M1 M2 g φ n := by
  -- Both `cosetCharge φ m` (where `rho W M1 > 0`) and `extCosetCharge φ Q m` (where `rho W M2 > 0`)
  -- force `|Q| ≤ (M1 + M2) / 2`!
  let N₀ : ℕ := M1 + M2 + 1
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hwt : ∀ m : ℤ, condWeightReg W M1 M2 g (sharpReg N) φ m =
      condWeightUnrestricted W M1 M2 g φ m := by
    intro m
    unfold condWeightReg condWeightUnrestricted
    refine tsum_congr fun Q => ?_
    by_cases hQ : |Q| ≤ (N : ℤ)
    · unfold sharpReg; rw [ite_eq_left_iff.mpr (fun h => absurd hQ h), Complex.ofReal_one, one_mul]
    · -- `|Q| > N ≥ M1 + M2 + 1`, so either `|k_m| > M1 / 2` or `|Q - k_m| > M2 / 2`, making `jointWeight = 0`!
      have hzero : jointWeight W M1 M2 φ m Q = 0 := by
        unfold jointWeight extCosetCharge
        by_cases hk : (M1 : ℝ) / 2 < |cosetCharge φ m|
        · rw [rho_eq_zero_of_abs_gt W hM1 hk, zero_mul]
        · push Not at hk
          have hgt : (M2 : ℝ) / 2 < |(Q : ℝ) - cosetCharge φ m| := by
            have htri : |(Q : ℝ)| ≤ |(Q : ℝ) - cosetCharge φ m| + |cosetCharge φ m| := by
              simpa using abs_add_le ((Q : ℝ) - cosetCharge φ m) (cosetCharge φ m)
            have hQN : (N : ℝ) < |(Q : ℝ)| := by
              push Not at hQ; exact_mod_cast hQ
            have hN0 : ((M1 + M2 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            push_cast at hN0
            linarith
          rw [rho_eq_zero_of_abs_gt W hM2 hgt, mul_zero]
      rw [hzero, Complex.ofReal_zero, mul_zero, mul_zero]
  unfold normCondReg normCondUnrestricted
  rw [hwt n]
  congr 1; exact tsum_congr hwt

/-- **Part (3c) Order-of-limits contrast — `M2 → ∞` first at `g = 2 π / 3`:**
for `M1 ≥ 1`, `φ ∈ (-π, π]`, and `M1 ≥ 3 ∨ (M1 = 2 ∧ φ ≠ 0)` (`|S_{M1}(φ)| ≥ 2`), there exists a
support point `n : ℤ` (with `k_n ≠ ⟨k⟩_0`) for which the inner `M2 → ∞` limit `L_N(n)` oscillates
between `p_0(n)` (at `N = 3 m`) and `p_0(n) (1 + 2 i √3 k_n) / (1 + 2 i √3 ⟨k⟩_0)` (at
`N = 3 m + 1`), so the outer `N → ∞` limit fails to converge. -/
theorem part3_sharpReg_outer_oscillates_two_pi_div_three (W : PlaquetteWeight) {M1 : ℕ}
    (hM1 : 1 ≤ M1) {φ : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi)
    (hcase : 3 ≤ M1 ∨ (M1 = 2 ∧ φ ≠ 0)) :
    ∃ n : ℤ, ¬ ∃ L : ℂ,
      Tendsto (fun N : ℕ =>
        limUnder atTop (fun M2 : ℕ => normCondReg W M1 M2 (2 * Real.pi / 3) (sharpReg N) φ n))
        atTop (𝓝 L) := by
  obtain ⟨n₀, hn0, hn1⟩ := exists_adjacent_support W hφ_lo hφ_hi hcase
  -- Since `cosetCharge φ n₀ ≠ cosetCharge φ (n₀ + 1)`, at least one of `n₀, n₀ + 1` has `k_n ≠ ⟨k⟩_0`!
  have hpick : ∃ n : ℤ, 0 < rho W M1 (cosetCharge φ n) ∧ cosetCharge φ n ≠ meanChargeZero W M1 φ := by
    by_cases h0 : cosetCharge φ n₀ = meanChargeZero W M1 φ
    · refine ⟨n₀ + 1, hn1, fun h1 => ?_⟩
      have hstep : cosetCharge φ (n₀ + 1) = cosetCharge φ n₀ + 1 := by unfold cosetCharge; push_cast; ring
      linarith
    · exact ⟨n₀, hn0, h0⟩
  obtain ⟨n, hn_pos, hn_ne⟩ := hpick
  refine ⟨n, ?_⟩
  let g : ℝ := 2 * Real.pi / 3
  -- At `N = 3 m`, `dirichletKernel (3 m) (2π/3) = 1 ≠ 0`, so inner limit is `p_0(n)`
  have hD_3m : ∀ m : ℕ, dirichletKernel (3 * m) g = 1 := by
    intro m
    have hsin := sin_mul_dirichletKernel (3 * m) g
    have hsin_half : Real.sin (g / 2) = Real.sqrt 3 / 2 := by
      dsimp only [g]; rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.sin_pi_div_three]
    have hsin_big : Real.sin (((3 * m : ℕ) : ℝ) + 1 / 2) * 1 = Real.sin (((3 * m : ℕ) : ℝ) + 1 / 2) := mul_one _
    have harg : (((3 * m : ℕ) : ℝ) + 1 / 2) * g = Real.pi / 3 + (m : ℝ) * (2 * Real.pi) := by
      dsimp only [g]; push_cast; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_three, hsin_half] at hsin
    have hne : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 / 2 ≠ 0)
    exact mul_left_cancel₀ hne (by simpa using hsin)
  have hlim_3m : ∀ m : ℕ,
      limUnder atTop (fun M2 : ℕ => normCondReg W M1 M2 g (sharpReg (3 * m)) φ n) =
        (p0Cond W M1 φ n : ℂ) := by
    intro m
    have hS0 : regMom (sharpReg (3 * m)) g 0 ≠ 0 := by
      rw [regMom_sharpReg_zero, hD_3m m]; exact one_ne_zero
    have ht := part3a_normCondReg_tendsto W hM1 hφ_lo hφ_hi (sharpReg_nonneg _)
      (by simpa using sharpReg_summable_pow (3 * m) 0) hS0 n
    exact ht.limUnder_eq
  -- At `N = 3 m + 1`, `g = 2 π (2 m + 1) / (2 (3 m + 1) + 1)`, a Dirichlet root!
  have hlim_3m1 : ∀ m : ℕ,
      limUnder atTop (fun M2 : ℕ => normCondReg W M1 M2 g (sharpReg (3 * m + 1)) φ n) =
        (p0Cond W M1 φ n : ℂ) * (1 + 2 * Complex.I * (Real.tan (g / 2) : ℂ) * (cosetCharge φ n : ℂ)) /
          (1 + 2 * Complex.I * (Real.tan (g / 2) : ℂ) * (meanChargeZero W M1 φ : ℂ)) := by
    intro m
    have hge : g = 2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ) / (2 * ((3 * m + 1 : ℕ) : ℝ) + 1) := by
      dsimp only [g]; push_cast; field_simp; ring
    have ⟨_, ht⟩ := part3_sharpReg_at_root W hM1 (N := 3 * m + 1) (p := 2 * m + 1)
      (by omega) (by omega) (by omega) hφ_lo hφ_hi n
    rw [← hge] at ht
    exact ht.limUnder_eq
  -- The two values are DISTINCT because `p_0(n) > 0`, `tan(π/3) = √3 ≠ 0`, and `k_n ≠ ⟨k⟩_0`!
  have hval_ne :
      (p0Cond W M1 φ n : ℂ) ≠
        (p0Cond W M1 φ n : ℂ) * (1 + 2 * Complex.I * (Real.tan (g / 2) : ℂ) * (cosetCharge φ n : ℂ)) /
          (1 + 2 * Complex.I * (Real.tan (g / 2) : ℂ) * (meanChargeZero W M1 φ : ℂ)) := by
    intro heq
    have hZpos : 0 < windowNormZero W M1 φ := windowNormZero_pos W hM1 hφ_lo hφ_hi
    have hp0_ne : (p0Cond W M1 φ n : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos hn_pos hZpos).ne'
    have hden_ne : 1 + 2 * Complex.I * (Real.tan (g / 2) : ℂ) * (meanChargeZero W M1 φ : ℂ) ≠ 0 := by
      intro h; set t : ℝ := Real.tan (g / 2); have := congr_arg Complex.re h; simp [Complex.mul_re] at this
    have htan_ne : (Real.tan (g / 2) : ℂ) ≠ 0 := by
      have hg1 : g = 2 * Real.pi * ((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 1) := by dsimp [g]; norm_num
      rw [hg1]; exact_mod_cast tan_half_dirichlet_root_ne_zero (N := 1) (p := 1) le_rfl le_rfl (by omega)
    have hmul := (eq_div_iff hden_ne).mp heq
    have hcancel : 1 + 2 * Complex.I * (Real.tan (g / 2) : ℂ) * (meanChargeZero W M1 φ : ℂ) =
        1 + 2 * Complex.I * (Real.tan (g / 2) : ℂ) * (cosetCharge φ n : ℂ) :=
      mul_left_cancel₀ hp0_ne (by linear_combination hmul)
    have hdiff : (2 * Complex.I * (Real.tan (g / 2) : ℂ)) *
        ((cosetCharge φ n : ℂ) - (meanChargeZero W M1 φ : ℂ)) = 0 := by linear_combination -hcancel
    have hsub0 : (cosetCharge φ n : ℂ) - (meanChargeZero W M1 φ : ℂ) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) htan_ne)
    exact hn_ne (by exact_mod_cast sub_eq_zero.mp hsub0)
  rintro ⟨L, hL⟩
  have h1 : Tendsto (fun m : ℕ =>
      limUnder atTop (fun M2 : ℕ => normCondReg W M1 M2 g (sharpReg (3 * m)) φ n)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) fun b => ⟨b, by omega⟩)
  have h2 : Tendsto (fun m : ℕ =>
      limUnder atTop (fun M2 : ℕ => normCondReg W M1 M2 g (sharpReg (3 * m + 1)) φ n)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) fun b => ⟨b, by omega⟩)
  simp_rw [hlim_3m] at h1
  simp_rw [hlim_3m1] at h2
  exact hval_ne ((tendsto_nhds_unique tendsto_const_nhds h1).trans (tendsto_nhds_unique h2 tendsto_const_nhds))

/-- **Part (3b) Vanishing Leading Denominator Witnesses:**
1. *Exact `0/0` breakdown:* asymmetric regulator `r(Q) = 1_{0 ≤ Q ≤ 1}` at `g = π`, `M1 = 1, φ = π`:
   `condWeightReg = 0` identically for ALL `M2 ≥ 2` (so both numerator and denominator vanish identically!).
2. *Even regulator with `S_0 = S_2 = 0, S_1 ≠ 0` (`r(0) = 3, r(±1) = 4/√3, r(±2) = 1` at `g = 5 π / 6`,
   `φ = 0`, `M1 ≥ 3`):* the `O(1/M2)` numerator is nonzero (`∝ i k_n` for `n = 1`) while the `O(1/M2)`
   denominator vanishes (`⟨k⟩_0 = 0` by parity), so `scaledNum → c ≠ 0` while `scaledDen → 0` (where
   `scaledNum` and `scaledDen` rescale the numerator and denominator of `normCondReg` by the common
   nonzero factor `M2 * σ(W) √M2 / (√(2π) Z₀(W)^M2)` for `M2 ≥ 1`, i.e., `M2` times the
   `scaledRegSum`-weighted numerator and denominator, meaning `normCondReg` CANNOT remain bounded on
   any tail where the denominator is nonzero!). -/
def asymTwoPointReg (Q : ℤ) : ℝ :=
  if Q = 0 ∨ Q = 1 then 1 else 0

theorem part3b_asymTwoPointReg_exact_zero (W : PlaquetteWeight) {M2 : ℕ} (hM2 : 2 ≤ M2) (n : ℤ) :
    condWeightReg W 1 M2 Real.pi asymTwoPointReg Real.pi n = 0 := by
  unfold condWeightReg jointWeight
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
  · simp only [Finset.sum_pair (zero_ne_one : (0 : ℤ) ≠ 1), Int.cast_zero, Int.cast_one]
    have h01 : asymTwoPointReg 0 = 1 ∧ asymTwoPointReg 1 = 1 := by unfold asymTwoPointReg; norm_num
    rw [h01.1, h01.2]
    have hpi : Complex.exp (Complex.I * (Real.pi : ℂ) * 1) = -1 := by
      rw [mul_one, mul_comm]; exact Complex.exp_pi_mul_I
    rw [mul_zero, Complex.exp_zero, hpi]
    have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    by_cases hn : n = 0
    · subst hn
      have he0 : extCosetCharge Real.pi 0 0 = -1 / 2 := by unfold extCosetCharge cosetCharge; rw [hhalf]; norm_num
      have he1 : extCosetCharge Real.pi 1 0 = 1 / 2 := by unfold extCosetCharge cosetCharge; rw [hhalf]; norm_num
      rw [he0, he1, show (-1 / 2 : ℝ) = -(1 / 2) by ring, rho_even W hM2 (1 / 2)]
      push_cast; ring
    · have hzero : rho W 1 (cosetCharge Real.pi n) = 0 := by
        apply baseDensity_eq_zero_of_not_mem
        unfold cosetCharge; rw [hhalf]
        rintro ⟨a, b⟩
        have h1 : (-1 : ℤ) < n := by
          by_contra h
          push Not at h
          have : (n : ℝ) ≤ -1 := by exact_mod_cast h
          linarith
        have h2 : n < (1 : ℤ) := by
          by_contra h
          push Not at h
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
          linarith
        exact hn (by omega)
      rw [hzero]; simp
  · intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hQ
    have h0 : asymTwoPointReg Q = 0 := by
      unfold asymTwoPointReg
      exact ite_eq_right_iff.mpr (fun h => h.elim (fun h0 => absurd h0 hQ.1) (fun h1 => absurd h1 hQ.2))
    rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]

/-- Even nonnegative compactly supported regulator `r(0) = 3, r(±1) = 4/√3, r(±2) = 1`
having `S_0 = 0`, `S_2 = 0`, `S_1 = -2 i / √3 ≠ 0` at `g = 5 π / 6`. -/
def degenerateEvenReg (Q : ℤ) : ℝ :=
  if Q = 0 then 3 else if |Q| = 1 then 4 / Real.sqrt 3 else if |Q| = 2 then 1 else 0

theorem degenerateEvenReg_moments :
    let g : ℝ := 5 * Real.pi / 6
    regMom degenerateEvenReg g 0 = 0 ∧
    regMom degenerateEvenReg g 1 = -(2 * Complex.I / (Real.sqrt 3 : ℂ)) ∧
    regMom degenerateEvenReg g 2 = 0 := by
  intro g
  have hsum : ∀ j : ℕ, regMom degenerateEvenReg g j =
      ∑ Q ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
        (degenerateEvenReg Q : ℂ) * (Q : ℂ) ^ j * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) := by
    intro j
    unfold regMom
    refine tsum_eq_sum fun Q hQ => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hQ
    have h0 : degenerateEvenReg Q = 0 := by
      unfold degenerateEvenReg
      rw [ite_eq_right_iff.mpr (fun h => absurd h hQ.2.2.1)]
      rw [ite_eq_right_iff.mpr (fun h => by
        exfalso
        rcases abs_cases Q with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact hQ.2.2.2.1 (by omega)
        · exact hQ.2.1 (by omega))]
      refine ite_eq_right_iff.mpr fun h => ?_
      exfalso
      rcases abs_cases Q with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hQ.2.2.2.2 (by omega)
      · exact hQ.1 (by omega)
    rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]
  have hval : degenerateEvenReg (-2) = 1 ∧ degenerateEvenReg (-1) = 4 / Real.sqrt 3 ∧
      degenerateEvenReg 0 = 3 ∧ degenerateEvenReg 1 = 4 / Real.sqrt 3 ∧ degenerateEvenReg 2 = 1 := by
    unfold degenerateEvenReg; norm_num
  have hcos1 : Real.cos g = -(Real.sqrt 3 / 2) := by
    dsimp only [g]; rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]
  have hsin1 : Real.sin g = 1 / 2 := by
    dsimp only [g]; rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
  have hcos2 : Real.cos (2 * g) = 1 / 2 := by
    dsimp only [g]; rw [show 2 * (5 * Real.pi / 6) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hsin2 : Real.sin (2 * g) = -(Real.sqrt 3 / 2) := by
    dsimp only [g]; rw [show 2 * (5 * Real.pi / 6) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have he1 : Complex.exp (Complex.I * (g : ℂ)) = (-(Real.sqrt 3 / 2) : ℂ) + (1 / 2 : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos1, hsin1]
    push_cast; ring
  have hem1 : Complex.exp (Complex.I * (g : ℂ) * (-1 : ℂ)) = (-(Real.sqrt 3 / 2) : ℂ) - (1 / 2 : ℂ) * Complex.I := by
    rw [show Complex.I * (g : ℂ) * (-1 : ℂ) = ((-g : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos1, hsin1]
    push_cast; ring
  have he2 : Complex.exp (Complex.I * (g : ℂ) * 2) = (1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
    rw [show Complex.I * (g : ℂ) * 2 = ((2 * g : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos2, hsin2]
    push_cast; ring
  have hem2 : Complex.exp (Complex.I * (g : ℂ) * (-2 : ℂ)) = (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
    rw [show Complex.I * (g : ℂ) * (-2 : ℂ) = ((-(2 * g) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos2, hsin2]
    push_cast; ring
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  rcases hval with ⟨hvm2, hvm1, hv0, hv1, hv2⟩
  have hsum_exp : ∀ j : ℕ, regMom degenerateEvenReg g j =
      (1 : ℂ) * (-2 : ℂ) ^ j * ((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) +
      ((4 / Real.sqrt 3 : ℝ) : ℂ) * (-1 : ℂ) ^ j * ((-(Real.sqrt 3 / 2) : ℂ) - (1 / 2 : ℂ) * Complex.I) +
      (3 : ℂ) * (0 : ℂ) ^ j +
      ((4 / Real.sqrt 3 : ℝ) : ℂ) * (1 : ℂ) ^ j * ((-(Real.sqrt 3 / 2) : ℂ) + (1 / 2 : ℂ) * Complex.I) +
      (1 : ℂ) * (2 : ℂ) ^ j * ((1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) := by
    intro j
    rw [hsum j, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hvm2, hvm1, hv0, hv1, hv2]
    have h0e : Complex.exp (Complex.I * (g : ℂ) * ((0 : ℤ) : ℂ)) = 1 := by simp
    have h1e : Complex.exp (Complex.I * (g : ℂ) * ((1 : ℤ) : ℂ)) =
        (-(Real.sqrt 3 / 2) : ℂ) + (1 / 2 : ℂ) * Complex.I := by simpa using he1
    have hm1e : Complex.exp (Complex.I * (g : ℂ) * ((-1 : ℤ) : ℂ)) =
        (-(Real.sqrt 3 / 2) : ℂ) - (1 / 2 : ℂ) * Complex.I := by simpa using hem1
    have h2e : Complex.exp (Complex.I * (g : ℂ) * ((2 : ℤ) : ℂ)) =
        (1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by simpa using he2
    have hm2e : Complex.exp (Complex.I * (g : ℂ) * ((-2 : ℤ) : ℂ)) =
        (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by simpa using hem2
    rw [h0e, h1e, hm1e, h2e, hm2e]
    push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_exp 0]; push_cast; field_simp [hne3]; ring
  · rw [hsum_exp 1]; push_cast; field_simp [hne3]; linear_combination -4 * Complex.I * hsq3
  · rw [hsum_exp 2]; push_cast; field_simp [hne3]; ring

/-- For `degenerateEvenReg` at `g = 5 π / 6`, `φ = 0`, `M1 ≥ 3`, the leading `O(1/M2)` denominator
vanishes (`meanChargeZero W M1 0 = 0` by parity and `S_2 = 0`), while the `O(1/M2)` numerator at
`n = 1` is strictly nonzero! Consequently, on any tail where the denominator is nonzero,
`‖normCondReg‖ → ∞` (specifically, for every `B : ℝ`, eventually `den = 0 ∨ B ≤ ‖normCondReg‖`). -/
theorem part3b_vanishing_leading_denom_blowup (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 3 ≤ M1) :
    let g : ℝ := 5 * Real.pi / 6
    let S : Finset ℤ := (finite_support_rho_shift W (M := M1) (by omega) 0).toFinset
    let scaledNum (M2 : ℕ) : ℂ :=
      (rho W M1 (cosetCharge 0 1) : ℂ) * ((M2 : ℂ) * scaledRegSum W M2 g degenerateEvenReg (cosetCharge 0 1))
    let scaledDen (M2 : ℕ) : ℂ :=
      ∑ m ∈ S, (rho W M1 (cosetCharge 0 m) : ℂ) * ((M2 : ℂ) * scaledRegSum W M2 g degenerateEvenReg (cosetCharge 0 m))
    (∃ c : ℂ, c ≠ 0 ∧ Tendsto scaledNum atTop (𝓝 c)) ∧
    Tendsto scaledDen atTop (𝓝 0) ∧
    (∀ B : ℝ, ∀ᶠ M2 : ℕ in atTop,
      (∑' m : ℤ, condWeightReg W M1 M2 g degenerateEvenReg 0 m) = 0 ∨
        B ≤ ‖normCondReg W M1 M2 g degenerateEvenReg 0 1‖) := by
  intro g S scaledNum scaledDen
  have ⟨h0, h1, h2⟩ := degenerateEvenReg_moments
  have hnn : ∀ Q, 0 ≤ degenerateEvenReg Q := fun Q => by
    unfold degenerateEvenReg; split_ifs <;> positivity
  have hfin : ∀ j : ℕ, Summable (fun Q : ℤ => degenerateEvenReg Q * (Q : ℝ) ^ j) := fun j => by
    refine summable_of_ne_finset_zero (s := ({-2, -1, 0, 1, 2} : Finset ℤ)) fun Q hQ => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hQ
    have h0' : degenerateEvenReg Q = 0 := by
      unfold degenerateEvenReg
      rw [ite_eq_right_iff.mpr (fun h => absurd h hQ.2.2.1)]
      rw [ite_eq_right_iff.mpr (fun h => by
        exfalso
        rcases abs_cases Q with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact hQ.2.2.2.1 (by omega)
        · exact hQ.2.1 (by omega))]
      refine ite_eq_right_iff.mpr fun h => ?_
      exfalso
      rcases abs_cases Q with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hQ.2.2.2.2 (by omega)
      · exact hQ.1 (by omega)
    rw [h0', zero_mul]
  have hr_sum : Summable degenerateEvenReg := by simpa using hfin 0
  have hr_m4 : Summable (fun Q : ℤ => degenerateEvenReg Q * (Q : ℝ) ^ 4) := hfin 4
  -- `scaledNum → c ≠ 0`
  let c0 : ℂ := ((-(2 * Real.pi ^ 2 / varW W) : ℝ) : ℂ)
  have hc0_ne : c0 ≠ 0 := by
    dsimp only [c0]; exact_mod_cast (neg_ne_zero.mpr (div_ne_zero (by positivity) (varW_pos W).ne'))
  have hrho1_pos : 0 < rho W M1 (cosetCharge 0 1) := by
    apply rho_pos_of_abs_lt W (by omega)
    unfold cosetCharge; simp only [Int.cast_one, zero_div, add_zero, abs_one]
    have : (3 : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hM1
    linarith
  let c : ℂ := (rho W M1 (cosetCharge 0 1) : ℂ) *
    (c0 * (regMom degenerateEvenReg g 2 - 2 * regMom degenerateEvenReg g 1 * (cosetCharge 0 1 : ℂ)))
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hrho1_ne : (rho W M1 (cosetCharge 0 1) : ℂ) ≠ 0 := by exact_mod_cast hrho1_pos.ne'
    rw [h2, h1]
    have hk1 : (cosetCharge 0 1 : ℂ) = 1 := by unfold cosetCharge; simp
    refine mul_ne_zero hrho1_ne (mul_ne_zero hc0_ne ?_)
    rw [hk1, mul_one, zero_sub]
    have hne3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    intro hz
    have hsimp : -(2 * -(2 * Complex.I / (Real.sqrt 3 : ℂ))) = 4 * Complex.I / (Real.sqrt 3 : ℂ) := by ring
    rw [hsimp] at hz
    have := div_eq_zero_iff.mp hz
    rcases this with h4 | h3
    · exact mul_ne_zero (by norm_num) Complex.I_ne_zero h4
    · exact hne3 h3
  have hnum_lim : Tendsto scaledNum atTop (𝓝 c) :=
    (tendsto_mul_scaledRegSum_of_S0_eq_zero W hnn hr_sum hr_m4 h0 (cosetCharge 0 1)).const_mul _
  -- `scaledDen → 0` because `meanChargeZero W M1 0 = 0` by parity `rho_even`
  have hS_zero : ∀ m : ℤ, m ∉ S → rho W M1 (cosetCharge 0 m) = 0 := by
    intro m hm; simp only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm
    unfold cosetCharge; simpa using hm
  have hsum_odd : ∑ m ∈ S, (rho W M1 (cosetCharge 0 m) : ℂ) * (cosetCharge 0 m : ℂ) = 0 := by
    have htsum : (∑ m ∈ S, (rho W M1 (cosetCharge 0 m) : ℂ) * (cosetCharge 0 m : ℂ)) =
        ∑' m : ℤ, (rho W M1 (cosetCharge 0 m) : ℂ) * (cosetCharge 0 m : ℂ) :=
      (tsum_eq_sum fun m hm => by rw [hS_zero m hm, Complex.ofReal_zero, zero_mul]).symm
    rw [htsum]
    have hneg : ∀ m : ℤ,
        (rho W M1 (cosetCharge 0 (-m)) : ℂ) * (cosetCharge 0 (-m) : ℂ) =
          -((rho W M1 (cosetCharge 0 m) : ℂ) * (cosetCharge 0 m : ℂ)) := by
      intro m
      unfold cosetCharge
      simp only [zero_div, add_zero, Int.cast_neg]
      rw [rho_even W (by omega) (m : ℝ)]
      push_cast; ring
    have heq : (∑' m : ℤ, (rho W M1 (cosetCharge 0 m) : ℂ) * (cosetCharge 0 m : ℂ)) =
        -(∑' m : ℤ, (rho W M1 (cosetCharge 0 m) : ℂ) * (cosetCharge 0 m : ℂ)) := by
      calc ∑' m : ℤ, (rho W M1 (cosetCharge 0 m) : ℂ) * (cosetCharge 0 m : ℂ)
          = ∑' m : ℤ, (rho W M1 (cosetCharge 0 (-m)) : ℂ) * (cosetCharge 0 (-m) : ℂ) :=
            (Equiv.tsum_eq (Equiv.neg ℤ) _).symm
        _ = ∑' m : ℤ, -((rho W M1 (cosetCharge 0 m) : ℂ) * (cosetCharge 0 m : ℂ)) :=
            tsum_congr hneg
        _ = -(∑' m : ℤ, (rho W M1 (cosetCharge 0 m) : ℂ) * (cosetCharge 0 m : ℂ)) := tsum_neg
    have h2' : (2 : ℂ) * (∑' m : ℤ, (rho W M1 (cosetCharge 0 m) : ℂ) * (cosetCharge 0 m : ℂ)) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp h2').resolve_left two_ne_zero
  have hden_lim : Tendsto scaledDen atTop (𝓝 0) := by
    have htarget : (0 : ℂ) = ∑ m ∈ S, (rho W M1 (cosetCharge 0 m) : ℂ) *
        (c0 * (regMom degenerateEvenReg g 2 - 2 * regMom degenerateEvenReg g 1 * (cosetCharge 0 m : ℂ))) := by
      rw [h2]
      have hrew : ∀ m ∈ S, (rho W M1 (cosetCharge 0 m) : ℂ) *
          (c0 * (0 - 2 * regMom degenerateEvenReg g 1 * (cosetCharge 0 m : ℂ))) =
          (-(2 * c0 * regMom degenerateEvenReg g 1)) *
            ((rho W M1 (cosetCharge 0 m) : ℂ) * (cosetCharge 0 m : ℂ)) := fun m _ => by ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, hsum_odd, mul_zero]
    rw [htarget]
    exact tendsto_finset_sum_gen S fun m _ =>
      (tendsto_mul_scaledRegSum_of_S0_eq_zero W hnn hr_sum hr_m4 h0 (cosetCharge 0 m)).const_mul _
  refine ⟨⟨c, hc_ne, hnum_lim⟩, hden_lim, fun B => ?_⟩
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hnum_ev : ∀ᶠ M2 : ℕ in atTop, ‖c‖ / 2 ≤ ‖scaledNum M2‖ := by
    filter_upwards [(continuous_norm.tendsto c).comp hnum_lim |>.eventually
      (lt_mem_nhds (half_lt_self hc_pos))] with M2 hM2
    exact le_of_lt hM2
  have hden_ev : ∀ᶠ M2 : ℕ in atTop, ‖scaledDen M2‖ ≤ ‖c‖ / (2 * B') := by
    filter_upwards [(continuous_norm.tendsto 0).comp hden_lim |>.eventually
      (by simpa [norm_zero] using gt_mem_nhds (by positivity : 0 < ‖c‖ / (2 * B')))] with M2 hM2
    exact le_of_lt hM2
  filter_upwards [hnum_ev, hden_ev,
    normCondReg_eventually_eq_scaled W (M1 := M1) (by omega) g degenerateEvenReg 0 1,
    eventually_ge_atTop 2] with M2 hnum_ge hden_le hEq hM2
  by_cases hden0 : (∑' m : ℤ, condWeightReg W M1 M2 g degenerateEvenReg 0 m) = 0
  · exact Or.inl hden0
  · right
    have hMC : (M2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < M2).ne'
    have hZ := Z0_pos W
    have hσ := sigmaW_pos W
    have hMpos : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast (by omega : 0 < M2)
    have hratio : normCondReg W M1 M2 g degenerateEvenReg 0 1 = scaledNum M2 / scaledDen M2 := by
      rw [hEq]
      dsimp only [scaledNum, scaledDen, S]
      have hS_eq : (finite_support_rho_shift W (M := M1) (by omega) (0 / (2 * Real.pi))).toFinset =
          (finite_support_rho_shift W (M := M1) (by omega) 0).toFinset := by simp
      rw [hS_eq]
      have hn1 : (rho W M1 (cosetCharge 0 1) : ℂ) * ((M2 : ℂ) * scaledRegSum W M2 g degenerateEvenReg (cosetCharge 0 1)) =
          (M2 : ℂ) * ((rho W M1 (cosetCharge 0 1) : ℂ) * scaledRegSum W M2 g degenerateEvenReg (cosetCharge 0 1)) := by
        ring
      have hd1 : (∑ m ∈ (finite_support_rho_shift W (M := M1) (by omega) 0).toFinset,
          (rho W M1 (cosetCharge 0 m) : ℂ) * ((M2 : ℂ) * scaledRegSum W M2 g degenerateEvenReg (cosetCharge 0 m))) =
          (M2 : ℂ) * ∑ m ∈ (finite_support_rho_shift W (M := M1) (by omega) 0).toFinset,
            (rho W M1 (cosetCharge 0 m) : ℂ) * scaledRegSum W M2 g degenerateEvenReg (cosetCharge 0 m) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hn1, hd1, mul_div_mul_left _ _ hMC]
    have hsden_ne : scaledDen M2 ≠ 0 := by
      intro h0'
      -- `scaledDen M2 = (M2 : ℂ) * (c_scale : ℂ) * ∑' m, condWeightReg ...`
      let c_s : ℝ := sigmaW W * Real.sqrt (M2 : ℝ) / (Real.sqrt (2 * Real.pi) * (Z0 W) ^ M2)
      have hcs_ne : (c_s : ℂ) ≠ 0 := by exact_mod_cast (by dsimp [c_s]; positivity : c_s ≠ 0)
      have hrel : scaledDen M2 = (M2 : ℂ) * (c_s : ℂ) *
          ∑' m : ℤ, condWeightReg W M1 M2 g degenerateEvenReg 0 m := by
        have htsum : (∑' m : ℤ, condWeightReg W M1 M2 g degenerateEvenReg 0 m) =
            ∑ m ∈ S, condWeightReg W M1 M2 g degenerateEvenReg 0 m := by
          refine tsum_eq_sum fun m hm => ?_
          unfold condWeightReg jointWeight; simp [hS_zero m hm]
        rw [htsum, Finset.mul_sum]
        dsimp only [scaledDen]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold scaledRegSum condWeightReg jointWeight extCosetCharge
        rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun Q => ?_
        unfold scaledRho; dsimp only [c_s]; push_cast; ring
      rw [hrel] at h0'
      exact hden0 ((mul_eq_zero.mp h0').resolve_left (mul_ne_zero hMC hcs_ne))
    have hsden_pos : 0 < ‖scaledDen M2‖ := norm_pos_iff.mpr hsden_ne
    rw [hratio, norm_div]
    have hleB' : B' ≤ ‖scaledNum M2‖ / ‖scaledDen M2‖ := by
      rw [le_div_iff₀ hsden_pos]
      calc B' * ‖scaledDen M2‖ ≤ B' * (‖c‖ / (2 * B')) := mul_le_mul_of_nonneg_left hden_le hB'_pos.le
        _ = ‖c‖ / 2 := by field_simp [hB'_pos.ne']
        _ ≤ ‖scaledNum M2‖ := hnum_ge
    exact le_trans (le_max_left B 1) hleB'

/-! ## Section 5: Part (4) — Comparison with Source Subvolume Phases Before and After Exterior Removal -/

/-- Source intrinsic determinant phase angle `β = α + N_f π` corresponding to
`((-1)^{N_f} exp(i α))^k` in `Ai:2024cnp#EQ-12, #EQ-13` and `Ai:2020ptm#EQ-14, #EQ-15`. -/
def sourceIntrinsicAngle (N_f : ℕ) (α : ℝ) : ℝ :=
  α + (N_f : ℝ) * Real.pi

/-- At integer topological charges `q : ℤ`, `exp(i * (α + N_f π) * q)` equals
`((-1)^{N_f})^q * exp(i α q)`. -/
lemma exp_sourceIntrinsicAngle_int (N_f : ℕ) (α : ℝ) (q : ℤ) :
    Complex.exp (Complex.I * (sourceIntrinsicAngle N_f α : ℂ) * (q : ℂ)) =
      ((-1 : ℂ) ^ N_f) ^ q * Complex.exp (Complex.I * (α : ℂ) * (q : ℂ)) := by
  have h1 : Complex.exp (Complex.I * (sourceIntrinsicAngle N_f α : ℂ) * (q : ℂ)) =
      Complex.exp (Complex.I * (((N_f : ℝ) * Real.pi : ℝ) : ℂ) * (q : ℂ)) *
        Complex.exp (Complex.I * (α : ℂ) * (q : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; unfold sourceIntrinsicAngle; push_cast; ring
  rw [h1]; congr 1
  have hneg1 : (-1 : ℂ) ^ N_f = Complex.exp (Complex.I * (((N_f : ℝ) * Real.pi : ℝ) : ℂ)) := by
    have hpi : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) := Complex.exp_pi_mul_I.symm
    rw [hpi, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  rw [hneg1]
  cases q with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, ← Complex.exp_natCast_mul]
    congr 1; ring
  | negSucc m =>
    rw [zpow_negSucc, Int.cast_negSucc, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
    congr 1; push_cast; ring

/-- Joint window-exterior weight incorporating intrinsic subvolume phase `exp(i β_W k_n)` and
exterior phase `exp(i β_E (Q - k_n))`. In the source papers (`Ai:2024cnp#EQ-12, #EQ-13`,
`Ai:2020ptm#EQ-14, #EQ-15`), `β_W = β_E = sourceIntrinsicAngle N_f α`. -/
def jointWeightWithPhase (W : PlaquetteWeight) (M1 M2 : ℕ) (φ β_W β_E : ℝ) (n Q : ℤ) : ℂ :=
  (jointWeight W M1 M2 φ n Q : ℂ) *
    Complex.exp (Complex.I * (β_W : ℂ) * (cosetCharge φ n : ℂ)) *
    Complex.exp (Complex.I * (β_E : ℂ) * (extCosetCharge φ Q n : ℂ))

/-- Exact algebraic reduction of the phased joint weight (using only `k_n + (Q - k_n) = Q`):
multiplying by `exp(i g Q)` shifts the effective total-charge angle to `g + β_E` and leaves the
local difference phase `exp(i (β_W - β_E) k_n)`. -/
lemma exp_mul_jointWeightWithPhase (W : PlaquetteWeight) (M1 M2 : ℕ)
    (g φ β_W β_E : ℝ) (n Q : ℤ) :
    Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * jointWeightWithPhase W M1 M2 φ β_W β_E n Q =
      Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ n : ℂ)) *
        (Complex.exp (Complex.I * ((g + β_E : ℝ) : ℂ) * (Q : ℂ)) *
          (jointWeight W M1 M2 φ n Q : ℂ)) := by
  unfold jointWeightWithPhase extCosetCharge
  have hL : Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
      ((jointWeight W M1 M2 φ n Q : ℂ) *
        Complex.exp (Complex.I * (β_W : ℂ) * (cosetCharge φ n : ℂ)) *
        Complex.exp (Complex.I * (β_E : ℂ) * (((Q : ℝ) - cosetCharge φ n : ℝ) : ℂ))) =
      (jointWeight W M1 M2 φ n Q : ℂ) *
        (Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
          Complex.exp (Complex.I * (β_W : ℂ) * (cosetCharge φ n : ℂ)) *
          Complex.exp (Complex.I * (β_E : ℂ) * (((Q : ℝ) - cosetCharge φ n : ℝ) : ℂ))) := by ring
  have hR : Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ n : ℂ)) *
      (Complex.exp (Complex.I * ((g + β_E : ℝ) : ℂ) * (Q : ℂ)) *
        (jointWeight W M1 M2 φ n Q : ℂ)) =
      (jointWeight W M1 M2 φ n Q : ℂ) *
        (Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ n : ℂ)) *
          Complex.exp (Complex.I * ((g + β_E : ℝ) : ℂ) * (Q : ℂ))) := by ring
  rw [hL, hR]
  refine congrArg ((jointWeight W M1 M2 φ n Q : ℂ) * ·) ?_
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Unrestricted finite-volume conditional weight with intrinsic phases `(β_W, β_E)`. -/
def condWeightUnrestrictedPhased (W : PlaquetteWeight) (M1 M2 : ℕ) (g φ β_W β_E : ℝ) (n : ℤ) : ℂ :=
  ∑' Q : ℤ, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
    jointWeightWithPhase W M1 M2 φ β_W β_E n Q

/-- Fixed-`Q` conditional weight with intrinsic phases `(β_W, β_E)`. -/
def condWeightFixedQPhased (W : PlaquetteWeight) (M1 M2 : ℕ) (g φ β_W β_E : ℝ) (Q n : ℤ) : ℂ :=
  Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * jointWeightWithPhase W M1 M2 φ β_W β_E n Q

/-- Normalized fixed-`Q` conditional weight with intrinsic phases `(β_W, β_E)`. -/
def normCondFixedQPhased (W : PlaquetteWeight) (M1 M2 : ℕ) (g φ β_W β_E : ℝ) (Q n : ℤ) : ℂ :=
  condWeightFixedQPhased W M1 M2 g φ β_W β_E Q n /
    ∑' m : ℤ, condWeightFixedQPhased W M1 M2 g φ β_W β_E Q m

/-- Regulated conditional weight with intrinsic phases `(β_W, β_E)`. -/
def condWeightRegPhased (W : PlaquetteWeight) (M1 M2 : ℕ) (g : ℝ) (r : ℤ → ℝ)
    (φ β_W β_E : ℝ) (n : ℤ) : ℂ :=
  ∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
    jointWeightWithPhase W M1 M2 φ β_W β_E n Q

/-- Normalized regulated conditional weight with intrinsic phases `(β_W, β_E)`. -/
def normCondRegPhased (W : PlaquetteWeight) (M1 M2 : ℕ) (g : ℝ) (r : ℤ → ℝ)
    (φ β_W β_E : ℝ) (n : ℤ) : ℂ :=
  condWeightRegPhased W M1 M2 g r φ β_W β_E n /
    ∑' m : ℤ, condWeightRegPhased W M1 M2 g r φ β_W β_E m

/-- **Part (4) unrestricted phased factorization (for `M2 ≥ 1`):**
`condWeightUnrestrictedPhased = extFactor(g + β_E) * ρ_{M1}(k_n) * exp(i (g + β_W) k_n)`. -/
theorem condWeightUnrestrictedPhased_eq (W : PlaquetteWeight) (M1 : ℕ) {M2 : ℕ} (hM2 : 1 ≤ M2)
    (g φ β_W β_E : ℝ) (n : ℤ) :
    condWeightUnrestrictedPhased W M1 M2 g φ β_W β_E n =
      extFactor W M2 (g + β_E) φ * (rho W M1 (cosetCharge φ n) : ℂ) *
        Complex.exp (Complex.I * ((g + β_W : ℝ) : ℂ) * (cosetCharge φ n : ℂ)) := by
  unfold condWeightUnrestrictedPhased
  simp_rw [exp_mul_jointWeightWithPhase, tsum_mul_left]
  change Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ n : ℂ)) *
      condWeightUnrestricted W M1 M2 (g + β_E) φ n = _
  rw [condWeightUnrestricted_eq W M1 hM2 (g + β_E) φ n]
  have hmul : Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ n : ℂ)) *
      (extFactor W M2 (g + β_E) φ * (rho W M1 (cosetCharge φ n) : ℂ) *
        Complex.exp (Complex.I * ((g + β_E : ℝ) : ℂ) * (cosetCharge φ n : ℂ))) =
      extFactor W M2 (g + β_E) φ * (rho W M1 (cosetCharge φ n) : ℂ) *
        (Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ n : ℂ)) *
          Complex.exp (Complex.I * ((g + β_E : ℝ) : ℂ) * (cosetCharge φ n : ℂ))) := by ring
  rw [hmul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- When `β_W = β_E = β` (uniform intrinsic phase as in the source), the normalized fixed-`Q`
phased conditional weight equals the unphased fixed-`Q` weight at shifted angle `g + β`. -/
theorem normCondFixedQPhased_eq_of_equal_phase (W : PlaquetteWeight) (M1 M2 : ℕ)
    (g φ β : ℝ) (Q n : ℤ) :
    normCondFixedQPhased W M1 M2 g φ β β Q n = normCondFixedQ W M1 M2 (g + β) φ Q n := by
  have hwt : ∀ m : ℤ, condWeightFixedQPhased W M1 M2 g φ β β Q m =
      condWeightFixedQ W M1 M2 (g + β) φ Q m := fun m => by
    unfold condWeightFixedQPhased condWeightFixedQ
    rw [exp_mul_jointWeightWithPhase]
    simp
  unfold normCondFixedQPhased normCondFixedQ
  rw [hwt n, tsum_congr hwt]

/-- When `β_W = β_E = β`, the normalized regulated phased conditional weight equals the unphased
regulated weight at shifted angle `g + β`. -/
theorem normCondRegPhased_eq_of_equal_phase (W : PlaquetteWeight) (M1 M2 : ℕ)
    (g : ℝ) (r : ℤ → ℝ) (φ β : ℝ) (n : ℤ) :
    normCondRegPhased W M1 M2 g r φ β β n = normCondReg W M1 M2 (g + β) r φ n := by
  have hwt : ∀ m : ℤ, condWeightRegPhased W M1 M2 g r φ β β m =
      condWeightReg W M1 M2 (g + β) r φ m := fun m => by
    unfold condWeightRegPhased condWeightReg
    refine tsum_congr fun Q => ?_
    rw [mul_assoc, exp_mul_jointWeightWithPhase]
    simp [mul_assoc]
  unfold normCondRegPhased normCondReg
  rw [hwt n, tsum_congr hwt]

/-- General phased fixed-`Q` limit (for `M1 ≥ 1` and arbitrary `β_W, β_E : ℝ`, including
`β_W ≠ β_E`): as `M2 → ∞`, the exterior phase contributes the compensating factor `exp(-i β_E k)`,
leaving net angle `β_W - β_E` whenever the tilted window normalization
`Z_tilt = ∑' m, ρ_{M1}(k_m) exp(i (β_W - β_E) k_m)` is nonzero. -/
theorem normCondFixedQPhased_general_tendsto (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 1 ≤ M1)
    (g φ β_W β_E : ℝ) (Q n : ℤ)
    (hZtilt : (∑' m : ℤ, (rho W M1 (cosetCharge φ m) : ℂ) *
      Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ m : ℂ))) ≠ 0) :
    Tendsto (fun M2 : ℕ => normCondFixedQPhased W M1 M2 g φ β_W β_E Q n) atTop
      (𝓝 (((rho W M1 (cosetCharge φ n) : ℂ) *
        Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ n : ℂ))) /
        (∑' m : ℤ, (rho W M1 (cosetCharge φ m) : ℂ) *
          Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ m : ℂ))))) := by
  let S : Finset ℤ := (finite_support_rho_shift W hM1 (φ / (2 * Real.pi))).toFinset
  have hS_zero : ∀ m : ℤ, m ∉ S → rho W M1 (cosetCharge φ m) = 0 := by
    intro m hm; simp only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm; exact hm
  let loc (m : ℤ) : ℂ := (rho W M1 (cosetCharge φ m) : ℂ) *
    Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ m : ℂ))
  have hZeq : (∑' m : ℤ, loc m) = ∑ m ∈ S, loc m :=
    tsum_eq_sum fun m hm => by dsimp [loc]; rw [hS_zero m hm, Complex.ofReal_zero, zero_mul]
  have hrew : (fun M2 : ℕ => normCondFixedQPhased W M1 M2 g φ β_W β_E Q n) =ᶠ[atTop]
      fun M2 : ℕ =>
        (loc n * (scaledRho W M2 (extCosetCharge φ Q n) : ℂ)) /
          (∑ m ∈ S, loc m * (scaledRho W M2 (extCosetCharge φ Q m) : ℂ)) := by
    filter_upwards [eventually_ge_atTop 2] with M2 hM2
    have hZ := Z0_pos W
    have hσ := sigmaW_pos W
    have hMpos : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast (by omega : 0 < M2)
    let c : ℂ := ((sigmaW W * Real.sqrt (M2 : ℝ) / (Real.sqrt (2 * Real.pi) * (Z0 W) ^ M2) : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := by dsimp [c]; exact_mod_cast (by positivity :
      sigmaW W * Real.sqrt (M2 : ℝ) / (Real.sqrt (2 * Real.pi) * (Z0 W) ^ M2) ≠ 0)
    have hphase_ne : Complex.exp (Complex.I * ((g + β_E : ℝ) : ℂ) * (Q : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hterm : ∀ m : ℤ,
        loc m * (scaledRho W M2 (extCosetCharge φ Q m) : ℂ) *
          Complex.exp (Complex.I * ((g + β_E : ℝ) : ℂ) * (Q : ℂ)) =
        c * condWeightFixedQPhased W M1 M2 g φ β_W β_E Q m := by
      intro m
      unfold condWeightFixedQPhased
      rw [exp_mul_jointWeightWithPhase]
      unfold jointWeight scaledRho; dsimp only [loc, c]; push_cast; ring
    have htsum : (∑' m : ℤ, condWeightFixedQPhased W M1 M2 g φ β_W β_E Q m) =
        ∑ m ∈ S, condWeightFixedQPhased W M1 M2 g φ β_W β_E Q m := by
      refine tsum_eq_sum fun m hm => ?_
      unfold condWeightFixedQPhased
      rw [exp_mul_jointWeightWithPhase]
      unfold jointWeight; rw [hS_zero m hm, zero_mul, Complex.ofReal_zero, mul_zero, mul_zero]
    unfold normCondFixedQPhased
    rw [htsum]
    have hnum_eq : c * condWeightFixedQPhased W M1 M2 g φ β_W β_E Q n =
        (loc n * (scaledRho W M2 (extCosetCharge φ Q n) : ℂ)) *
          Complex.exp (Complex.I * ((g + β_E : ℝ) : ℂ) * (Q : ℂ)) := (hterm n).symm
    have hden_eq : c * (∑ m ∈ S, condWeightFixedQPhased W M1 M2 g φ β_W β_E Q m) =
        (∑ m ∈ S, loc m * (scaledRho W M2 (extCosetCharge φ Q m) : ℂ)) *
          Complex.exp (Complex.I * ((g + β_E : ℝ) : ℂ) * (Q : ℂ)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => (hterm m).symm
    rw [← mul_div_mul_left _ _ hc_ne, hnum_eq, hden_eq, mul_div_mul_right _ _ hphase_ne]
  refine Tendsto.congr' hrew.symm ?_
  have hnum : Tendsto (fun M2 : ℕ => loc n * (scaledRho W M2 (extCosetCharge φ Q n) : ℂ))
      atTop (𝓝 (loc n)) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp
      (tendsto_scaledRho W (extCosetCharge φ Q n))).const_mul (loc n)
  have hden : Tendsto (fun M2 : ℕ => ∑ m ∈ S, loc m * (scaledRho W M2 (extCosetCharge φ Q m) : ℂ))
      atTop (𝓝 (∑' m : ℤ, loc m)) := by
    rw [hZeq]
    refine tendsto_finset_sum_gen S fun m _ => ?_
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp
      (tendsto_scaledRho W (extCosetCharge φ Q m))).const_mul (loc m)
  exact hnum.div hden hZtilt

/-- Setting `g = 0` WITHOUT the exterior compensating phase `exp(-i β k)` leaves the bare intrinsic
phase `ρ_{M1}(k_n) exp(i β k_n)` (angle `β`), which disagrees with the post-exterior net angle `0`
(`p0Cond`) whenever `φ ∈ (-π, π]`, `3 ≤ M1 ∨ (M1 = 2 ∧ φ ≠ 0)` (i.e. `|S_{M1}(φ)| ≥ 2`), and
`β ∉ 2 π ℤ`. -/
theorem part4_naive_zero_angle_disagrees_with_post_exterior (W : PlaquetteWeight) {M1 : ℕ}
    {φ β : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi)
    (hcase : 3 ≤ M1 ∨ (M1 = 2 ∧ φ ≠ 0))
    (hβ : ∀ m : ℤ, β ≠ 2 * Real.pi * (m : ℝ)) :
    ¬ HasRealExpConditionalForm W M1 φ
        (fun n => (rho W M1 (cosetCharge φ n) : ℂ) *
          Complex.exp (Complex.I * (β : ℂ) * (cosetCharge φ n : ℂ))) 0 := by
  intro h0
  obtain ⟨n, hn0, hn1⟩ := exists_adjacent_support W hφ_lo hφ_hi hcase
  have hβ_form : HasRealExpConditionalForm W M1 φ
      (fun n => (rho W M1 (cosetCharge φ n) : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (cosetCharge φ n : ℂ))) β :=
    ⟨1, one_ne_zero, fun m => by ring⟩
  have hexp := expConditionalForm_unique_of_adjacent_support hβ_form h0 n hn0 hn1
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hexp
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
  have hmI : (β : ℂ) = (2 * Real.pi * (m : ℝ) : ℂ) := by
    have h1 : Complex.I * (β : ℂ) = Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := by
      rw [hm]; push_cast; ring
    have := mul_left_cancel₀ Complex.I_ne_zero h1
    simpa using this
  have hmR : β = 2 * Real.pi * (m : ℝ) := by exact_mod_cast hmI
  exact hβ m hmR

/-- **Part (4) unified source-phase comparison theorem (for `M1 ≥ 1`, `φ ∈ (-π, π]`, and uniform
intrinsic phase `β_W = β_E = β`, e.g. `β = sourceIntrinsicAngle N_f α`):**
1. **Unrestricted finite volume (Part 1):** for `M2 ≥ 1`, matches the **pre-exterior** source
   weight with net angle `g + β` whenever `extFactor W M2 (g + β) φ ≠ 0` (see
   `extFactor_pi_pi_eq_zero` / `part1_fails_at_pi_pi` for the universal `(g + β, φ) = (π, π)` zero).
2. **Fixed total charge `Q`, `M2 → ∞` (Part 2):** converges to `p0Cond W M1 φ n` (net angle `0`),
   canceling BOTH `g` and `β` and matching the **post-exterior** source weight with compensating
   phase `exp(-i β k)` (`Ai:2024cnp#EQ-13`, `Ai:2020ptm#EQ-15`).
3. **Regulated sum with `S₀(r, g + β) ≠ 0` (Part 3a):** for nonnegative summable `r`, converges to
   `p0Cond W M1 φ n` (net angle `0`), matching the **post-exterior** source weight
   (`Ai:2024cnp#EQ-13`, `Ai:2020ptm#EQ-14`; even-order vanishing `(3b-even)` follows separately by
   combining `normCondRegPhased_eq_of_equal_phase` with `part3b_even_order_recovers_zero_angle`).
4. **Sharp cutoff `r_N` at a shifted Dirichlet root `g + β = 2 π p / (2 N + 1)` (`1 ≤ N, 1 ≤ p ≤ 2 N`):**
   - For `M1 ≥ 4` (any `φ ∈ (-π, π]`) or `M1 = 3, φ < π`: the limit matches **NEITHER**
     `HasRealExpConditionalForm` at pre-exterior angle `g + β` **NOR** at post-exterior angle `0`
     (see `part3_sharpReg_at_root_exp_classification` for full complex-angle exclusion).
   - Exceptionally at `M1 ∈ {2, 3}, φ = π`: it matches `HasRealExpConditionalForm` at the
     **pre-exterior** phase `g + β`. -/
theorem part4_source_phase_comparison (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 1 ≤ M1)
    {φ : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) (g β : ℝ) :
    -- (1) Unrestricted finite volume: pre-exterior net angle `g + β` whenever `extFactor ≠ 0`
    (∀ M2 : ℕ, 1 ≤ M2 → extFactor W M2 (g + β) φ ≠ 0 →
      HasRealExpConditionalForm W M1 φ
        (condWeightUnrestrictedPhased W M1 M2 g φ β β) (g + β)) ∧
    -- (2) Fixed `Q`, `M2 → ∞`: post-exterior net angle `0` (`p0Cond`)
    (∀ Q n : ℤ,
      Tendsto (fun M2 : ℕ => normCondFixedQPhased W M1 M2 g φ β β Q n) atTop
        (𝓝 ((p0Cond W M1 φ n : ℝ) : ℂ))) ∧
    -- (3a) Regulated sum with `S₀(r, g + β) ≠ 0`: post-exterior net angle `0` (`p0Cond`)
    (∀ (r : ℤ → ℝ), (∀ Q, 0 ≤ r Q) → Summable r → regMom r (g + β) 0 ≠ 0 → ∀ n : ℤ,
      Tendsto (fun M2 : ℕ => normCondRegPhased W M1 M2 g r φ β β n) atTop
        (𝓝 ((p0Cond W M1 φ n : ℝ) : ℂ))) ∧
    -- (3b-odd) Sharp cutoff `r_N` at shifted Dirichlet root `g + β = 2 π p / (2 N + 1)`:
    -- matches NEITHER pre-exterior `g + β` NOR post-exterior `0` when `|S_{M1}(φ)| ≥ 3`,
    -- while matching pre-exterior `g + β` when `M1 ∈ {2, 3}, φ = π`
    (∀ (N p : ℕ), 1 ≤ N → 1 ≤ p → p ≤ 2 * N →
      g + β = 2 * Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1) →
      let limWt (n : ℤ) : ℂ :=
        (p0Cond W M1 φ n : ℂ) *
          (1 + 2 * Complex.I * (Real.tan ((g + β) / 2) : ℂ) * (cosetCharge φ n : ℂ)) /
          (1 + 2 * Complex.I * (Real.tan ((g + β) / 2) : ℂ) * (meanChargeZero W M1 φ : ℂ))
      (∀ n : ℤ, Tendsto (fun M2 : ℕ => normCondRegPhased W M1 M2 g (sharpReg N) φ β β n)
        atTop (𝓝 (limWt n))) ∧
      ((4 ≤ M1 ∨ (M1 = 3 ∧ φ < Real.pi)) →
        ¬ HasRealExpConditionalForm W M1 φ limWt (g + β) ∧
        ¬ HasRealExpConditionalForm W M1 φ limWt 0) ∧
      ((M1 = 2 ∨ M1 = 3) → φ = Real.pi →
        HasRealExpConditionalForm W M1 φ limWt (g + β))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M2 hM2 hF
    exact ⟨extFactor W M2 (g + β) φ, hF, fun n => condWeightUnrestrictedPhased_eq W M1 hM2 g φ β β n⟩
  · intro Q n
    simp_rw [normCondFixedQPhased_eq_of_equal_phase]
    exact part2_normCondFixedQ_tendsto W hM1 hφ_lo hφ_hi (g + β) Q n
  · intro r hr_nn hr_sum hS0 n
    simp_rw [normCondRegPhased_eq_of_equal_phase]
    exact part3a_normCondReg_tendsto W hM1 hφ_lo hφ_hi hr_nn hr_sum hS0 n
  · intro N p hN hp1 hp2 hroot limWt
    have ⟨hno3, hpi2, _⟩ := part3_sharpReg_at_root_exp_classification W hN hp1 hp2
    refine ⟨?_, ?_, ?_⟩
    · intro n
      simp_rw [normCondRegPhased_eq_of_equal_phase]
      have ⟨_, ht⟩ := part3_sharpReg_at_root W hM1 hN hp1 hp2 hφ_lo hφ_hi n
      rw [← hroot] at ht
      exact ht
    · intro hcase
      have hnone : ¬ ∃ g' : ℂ, HasExpConditionalForm W M1 φ limWt g' := by
        have h := hno3 M1 φ hφ_lo hφ_hi hcase
        simpa only [limWt, hroot] using h
      exact ⟨fun h => hnone ⟨((g + β : ℝ) : ℂ), h⟩, fun h => hnone ⟨((0 : ℝ) : ℂ), h⟩⟩
    · intro hM1_23 hφpi
      subst hφpi
      have h := hpi2 M1 hM1_23
      simpa only [limWt, hroot] using h

/-! ## Section 6: Part (5) — Which Conclusions Use Two-Dimensional Factorization? -/

/-- General (not necessarily factorized) unrestricted conditional weight for a joint weight
`J : ℤ → ℤ → ℝ` (`J n Q`). -/
def genCondUnrestricted (J : ℤ → ℤ → ℝ) (g : ℝ) (n : ℤ) : ℂ :=
  ∑' Q : ℤ, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (J n Q : ℂ)

/-- General (not necessarily factorized) normalized fixed-`Q` conditional weight. -/
def genNormFixedQ (J : ℕ → ℤ → ℤ → ℝ) (M2 : ℕ) (g : ℝ) (Q n : ℤ) : ℂ :=
  (Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (J M2 n Q : ℂ)) /
    ∑' m : ℤ, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (J M2 m Q : ℂ)

/-- General (not necessarily factorized) regulated conditional weight. -/
def genCondReg (J : ℕ → ℤ → ℤ → ℝ) (M2 : ℕ) (g : ℝ) (r : ℤ → ℝ) (n : ℤ) : ℂ :=
  ∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (J M2 n Q : ℂ)

/-- General (not necessarily factorized) normalized regulated conditional weight. -/
def genNormReg (J : ℕ → ℤ → ℤ → ℝ) (M2 : ℕ) (g : ℝ) (r : ℤ → ℝ) (n : ℤ) : ℂ :=
  genCondReg J M2 g r n / ∑' m : ℤ, genCondReg J M2 g r m

/-! ### Positive Sufficiency Theorems (Separating Conditional Factorization from 2D Convolution) -/

/-- **Part (5) sufficiency for Part (1):**
Part (1) (`g' = g` away from zeros of the exterior Fourier sum) uses **ONLY conditional
factorization across the interface** `J n Q = ρ_W n * E (Q - n)` — it does NOT use 2D i.i.d.
plaquette convolution, evenness of `W`, or finite volume asymptotics!
(Conversely, the universal zero locus at `(g, φ) = (π, π)` and dual-mode representation DO use
2D i.i.d. even factorization.) -/
theorem part5_part1_of_conditional_factorization (ρ_W E : ℤ → ℝ) (g α : ℝ) (n : ℤ) :
    genCondUnrestricted (fun m Q => ρ_W m * E (Q - m)) g n =
      (∑' m : ℤ, Complex.exp (Complex.I * (g : ℂ) * (((m : ℝ) - α : ℝ) : ℂ)) * (E m : ℂ)) *
        (ρ_W n : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (((n : ℝ) + α : ℝ) : ℂ)) := by
  unfold genCondUnrestricted
  rw [← Equiv.tsum_eq (Equiv.addRight n)]
  change ∑' m : ℤ, Complex.exp (Complex.I * (g : ℂ) * ((m + n : ℤ) : ℂ)) *
      ((ρ_W n * E (m + n - n) : ℝ) : ℂ) = _
  have hrew : ∀ m : ℤ,
      Complex.exp (Complex.I * (g : ℂ) * ((m + n : ℤ) : ℂ)) * ((ρ_W n * E (m + n - n) : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (g : ℂ) * (((m : ℝ) - α : ℝ) : ℂ)) * (E m : ℂ)) *
          ((ρ_W n : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (((n : ℝ) + α : ℝ) : ℂ))) := by
    intro m
    have hsub : m + n - n = m := by ring
    rw [hsub]
    have hexp : Complex.exp (Complex.I * (g : ℂ) * ((m + n : ℤ) : ℂ)) =
        Complex.exp (Complex.I * (g : ℂ) * (((m : ℝ) - α : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (g : ℂ) * (((n : ℝ) + α : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; push_cast; ring
  rw [tsum_congr hrew, tsum_mul_right]; ring

/-- **Part (5) sufficiency for Part (2) WITHOUT 2D factorization:**
Part (2) (`g' = 0` at fixed total charge `Q`) uses **NEITHER conditional factorization NOR 2D
convolution** — ONLY finite window support `S` and weak pointwise exterior scaling
`(Weak-FixQ)`: `a M2 * J M2 m Q → ρ_W m` for all `m ∈ S` (with `∑_{m ∈ S} ρ_W m ≠ 0`). -/
theorem part5_part2_without_factorization {J : ℕ → ℤ → ℤ → ℝ} {ρ_W : ℤ → ℝ} {S : Finset ℤ}
    {g : ℝ} {Q : ℤ}
    (hsupp_J : ∀ᶠ M2 : ℕ in atTop, ∀ m : ℤ, m ∉ S → J M2 m Q = 0)
    (hsupp_ρ : ∀ m : ℤ, m ∉ S → ρ_W m = 0)
    (hZne : (∑ m ∈ S, ρ_W m) ≠ 0)
    (hWeak : ∃ a : ℕ → ℝ, (∀ᶠ M2 : ℕ in atTop, a M2 ≠ 0) ∧
      ∀ m ∈ S, Tendsto (fun M2 : ℕ => a M2 * J M2 m Q) atTop (𝓝 (ρ_W m)))
    (n : ℤ) :
    Tendsto (fun M2 : ℕ => genNormFixedQ J M2 g Q n) atTop
      (𝓝 (((ρ_W n / ∑ m ∈ S, ρ_W m : ℝ) : ℂ))) := by
  obtain ⟨a, ha_ne, hlim_a⟩ := hWeak
  have hlim_all : ∀ m : ℤ, Tendsto (fun M2 : ℕ => a M2 * J M2 m Q) atTop (𝓝 (ρ_W m)) := by
    intro m
    by_cases hm : m ∈ S
    · exact hlim_a m hm
    · rw [hsupp_ρ m hm]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsupp_J] with M2 hJ
      rw [hJ m hm, mul_zero]
  have hrew : (fun M2 : ℕ => genNormFixedQ J M2 g Q n) =ᶠ[atTop]
      fun M2 : ℕ => (((a M2 * J M2 n Q) / (∑ m ∈ S, a M2 * J M2 m Q) : ℝ) : ℂ) := by
    filter_upwards [hsupp_J, ha_ne] with M2 hJ ha
    unfold genNormFixedQ
    have htsum : (∑' m : ℤ, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (J M2 m Q : ℂ)) =
        Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * ((∑ m ∈ S, J M2 m Q : ℝ) : ℂ) := by
      rw [tsum_mul_left, tsum_eq_sum (s := S)]
      · simp [Complex.ofReal_sum]
      · intro m hm; rw [hJ m hm, Complex.ofReal_zero]
    rw [htsum, mul_div_mul_left _ _ (Complex.exp_ne_zero _), ← Complex.ofReal_div]
    congr 1
    rw [← Finset.mul_sum, mul_div_mul_left _ _ ha]
  refine Tendsto.congr' hrew.symm ?_
  have hden : Tendsto (fun M2 : ℕ => ∑ m ∈ S, a M2 * J M2 m Q) atTop (𝓝 (∑ m ∈ S, ρ_W m)) :=
    tendsto_finset_sum_gen S fun m hm => hlim_a m hm
  exact (Complex.continuous_ofReal.tendsto _).comp ((hlim_all n).div hden hZne)

/-- **Part (5) sufficiency for Part (3a) WITHOUT 2D factorization:**
Part (3a) (`g' = 0` for any nonnegative summable regulator `r` with `S₀(r, g) ≠ 0`) uses
**NEITHER conditional factorization NOR 2D convolution** — ONLY finite window support `S`,
nonzero normalization `∑_{m ∈ S} ρ_W m ≠ 0`, and dominated weak exterior scaling `(Weak-Reg)`. -/
theorem part5_part3a_without_factorization {J : ℕ → ℤ → ℤ → ℝ} {ρ_W : ℤ → ℝ} {S : Finset ℤ}
    {r : ℤ → ℝ} (hr_nn : ∀ Q, 0 ≤ r Q) (hr_sum : Summable r)
    {g : ℝ} (hS0 : regMom r g 0 ≠ 0)
    (hsupp_J : ∀ᶠ M2 : ℕ in atTop, ∀ m : ℤ, m ∉ S → ∀ Q : ℤ, J M2 m Q = 0)
    (hsupp_ρ : ∀ m : ℤ, m ∉ S → ρ_W m = 0)
    (hZne : (∑ m ∈ S, ρ_W m) ≠ 0)
    (hWeakReg : ∃ (a : ℕ → ℝ) (B : ℝ),
      (∀ᶠ M2 : ℕ in atTop, a M2 ≠ 0) ∧
      (∀ m ∈ S, ∀ Q : ℤ, Tendsto (fun M2 : ℕ => a M2 * J M2 m Q) atTop (𝓝 (ρ_W m))) ∧
      (∀ᶠ M2 : ℕ in atTop, ∀ m ∈ S, ∀ Q : ℤ, |a M2 * J M2 m Q| ≤ B))
    (n : ℤ) :
    Tendsto (fun M2 : ℕ => genNormReg J M2 g r n) atTop
      (𝓝 (((ρ_W n / ∑ m ∈ S, ρ_W m : ℝ) : ℂ))) := by
  obtain ⟨a, B, ha_ne, hpt, hdom_ev⟩ := hWeakReg
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hdom_ev
  let B' : ℝ := max B 0
  have hscaled_lim : ∀ m ∈ S,
      Tendsto (fun M2 : ℕ => (a M2 : ℂ) * genCondReg J M2 g r m) atTop
        (𝓝 ((ρ_W m : ℂ) * regMom r g 0)) := by
    intro m hm
    let trunc (M2 : ℕ) (Q : ℤ) : ℂ :=
      (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
        (if N₀ ≤ M2 then ((a M2 * J M2 m Q : ℝ) : ℂ) else 0)
    have hdom_sum : Summable (fun Q : ℤ => B' * r Q) := hr_sum.mul_left B'
    have htsum_lim : Tendsto (fun M2 : ℕ => ∑' Q : ℤ, trunc M2 Q) atTop
        (𝓝 (∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (ρ_W m : ℂ))) := by
      refine tendsto_tsum_of_dominated_convergence hdom_sum (fun Q => ?_)
        (Filter.Eventually.of_forall fun M2 Q => ?_)
      · have hev : (fun M2 : ℕ => trunc M2 Q) =ᶠ[atTop]
            fun M2 : ℕ => (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
              ((a M2 * J M2 m Q : ℝ) : ℂ) := by
          filter_upwards [eventually_ge_atTop N₀] with M2 hM2
          dsimp only [trunc]; rw [ite_eq_left_iff.mpr (fun h => absurd hM2 h)]
        refine Tendsto.congr' hev.symm ?_
        exact ((Complex.continuous_ofReal.tendsto (ρ_W m)).comp (hpt m hm Q)).const_mul _
      · dsimp only [trunc]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn Q)]
        have hunit : ‖Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp [Complex.mul_re]
        rw [hunit, mul_one]
        split_ifs with hM2
        · rw [Complex.norm_real, Real.norm_eq_abs]
          calc r Q * |a M2 * J M2 m Q| ≤ r Q * B' :=
                mul_le_mul_of_nonneg_left (le_trans (hN₀ M2 hM2 m hm Q) (le_max_left _ _)) (hr_nn Q)
            _ = B' * r Q := mul_comm _ _
        · rw [norm_zero, mul_zero]; exact mul_nonneg (le_max_right B 0) (hr_nn Q)
    have htarget : (∑' Q : ℤ, (r Q : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (ρ_W m : ℂ)) =
        (ρ_W m : ℂ) * regMom r g 0 := by
      rw [tsum_mul_right, mul_comm]; congr 1
      unfold regMom; refine tsum_congr fun Q => by simp
    rw [htarget] at htsum_lim
    refine htsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with M2 hM2
    unfold genCondReg
    rw [← tsum_mul_left]
    refine tsum_congr fun Q => ?_
    dsimp only [trunc]; rw [ite_eq_left_iff.mpr (fun h => absurd hM2 h)]; push_cast; ring
  have hscaled_all : Tendsto (fun M2 : ℕ => (a M2 : ℂ) * genCondReg J M2 g r n) atTop
      (𝓝 ((ρ_W n : ℂ) * regMom r g 0)) := by
    by_cases hn : n ∈ S
    · exact hscaled_lim n hn
    · rw [hsupp_ρ n hn, Complex.ofReal_zero, zero_mul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsupp_J] with M2 hJ
      unfold genCondReg
      simp [hJ n hn]
  have hrew : (fun M2 : ℕ => genNormReg J M2 g r n) =ᶠ[atTop]
      fun M2 : ℕ => ((a M2 : ℂ) * genCondReg J M2 g r n) /
        (∑ m ∈ S, (a M2 : ℂ) * genCondReg J M2 g r m) := by
    filter_upwards [hsupp_J, ha_ne] with M2 hJ ha
    have haC : (a M2 : ℂ) ≠ 0 := by exact_mod_cast ha
    unfold genNormReg
    have htsum : (∑' m : ℤ, genCondReg J M2 g r m) = ∑ m ∈ S, genCondReg J M2 g r m := by
      refine tsum_eq_sum fun m hm => ?_
      unfold genCondReg; simp [hJ m hm]
    rw [htsum, ← Finset.mul_sum, mul_div_mul_left _ _ haC]
  refine Tendsto.congr' hrew.symm ?_
  have hden : Tendsto (fun M2 : ℕ => ∑ m ∈ S, (a M2 : ℂ) * genCondReg J M2 g r m) atTop
      (𝓝 (((∑ m ∈ S, ρ_W m : ℝ) : ℂ) * regMom r g 0)) := by
    have hsum_eq : ((∑ m ∈ S, ρ_W m : ℝ) : ℂ) * regMom r g 0 =
        ∑ m ∈ S, (ρ_W m : ℂ) * regMom r g 0 := by
      rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [hsum_eq]
    exact tendsto_finset_sum_gen S fun m hm => hscaled_lim m hm
  have hden_ne : ((∑ m ∈ S, ρ_W m : ℝ) : ℂ) * regMom r g 0 ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hZne) hS0
  have hlim := hscaled_all.div hden hden_ne
  rw [mul_div_mul_right _ _ hS0, ← Complex.ofReal_div] at hlim
  exact hlim

/-- **Part (5) sufficiency for Part (4) algebraic phase shift:**
The phase reduction `exp(i g Q + i β_W k_n + i β_E (Q - k_n)) = exp(i (β_W - β_E) k_n) * exp(i (g + β_E) Q)`
holds pointwise for EVERY joint weight `J` (using NO factorization at all — only `k_n + (Q - k_n) = Q`). -/
theorem part5_part4_algebraic_without_factorization (J : ℤ → ℤ → ℝ)
    (g φ β_W β_E : ℝ) (n Q : ℤ) :
    Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
      ((J n Q : ℂ) * Complex.exp (Complex.I * (β_W : ℂ) * (cosetCharge φ n : ℂ)) *
        Complex.exp (Complex.I * (β_E : ℂ) * (extCosetCharge φ Q n : ℂ))) =
    Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ n : ℂ)) *
      (Complex.exp (Complex.I * ((g + β_E : ℝ) : ℂ) * (Q : ℂ)) * (J n Q : ℂ)) := by
  have hL : Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
      ((J n Q : ℂ) * Complex.exp (Complex.I * (β_W : ℂ) * (cosetCharge φ n : ℂ)) *
        Complex.exp (Complex.I * (β_E : ℂ) * (extCosetCharge φ Q n : ℂ))) =
      (J n Q : ℂ) * (Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
        Complex.exp (Complex.I * (β_W : ℂ) * (cosetCharge φ n : ℂ)) *
        Complex.exp (Complex.I * (β_E : ℂ) * (extCosetCharge φ Q n : ℂ))) := by ring
  have hR : Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ n : ℂ)) *
      (Complex.exp (Complex.I * ((g + β_E : ℝ) : ℂ) * (Q : ℂ)) * (J n Q : ℂ)) =
      (J n Q : ℂ) * (Complex.exp (Complex.I * ((β_W - β_E : ℝ) : ℂ) * (cosetCharge φ n : ℂ)) *
        Complex.exp (Complex.I * ((g + β_E : ℝ) : ℂ) * (Q : ℂ))) := by ring
  rw [hL, hR]
  refine congrArg ((J n Q : ℂ) * ·) ?_
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  unfold extCosetCharge; congr 1; push_cast; ring

/-! ### Explicit Non-Factorized Counterexamples (Showing What Breaks Without 2D Factorization) -/

/-- **Counterexample 5.1 (Hidden interface mode `J_hid`):**
Non-factorized nonnegative joint weight on window `M1 = 4, φ = 0` (`W = flatWeight`, 3-point
support `{-1, 0, 1}`) where `n = 0` couples to a convexly shifted exterior kernel
`(1/2) ρ_{M2}(Q) + (1/4) ρ_{M2}(Q - 1) + (1/4) ρ_{M2}(Q + 1)` while `n ≠ 0` uses `ρ_{M2}(Q - n)`. -/
def J_hid (M2 : ℕ) (n Q : ℤ) : ℝ :=
  rho flatWeight 4 (n : ℝ) *
    (if n = 0 then
      (1 / 2) * rho flatWeight M2 (Q : ℝ) +
      (1 / 4) * rho flatWeight M2 ((Q : ℝ) - 1) +
      (1 / 4) * rho flatWeight M2 ((Q : ℝ) + 1)
    else
      rho flatWeight M2 ((Q : ℝ) - (n : ℝ)))

/-- **Part (5) Counterexample 5.1 (`J_hid`):**
- **Parts (2) and (3a) (for every nonnegative summable `r` with `regMom r g 0 ≠ 0`) STILL HOLD with
  `g' = 0`** (converging to `p0Cond flatWeight 4 0 n`), because `J_hid` satisfies `(Weak-FixQ)` and
  `(Weak-Reg)`.
- **Part (1) BREAKS at `g = π / 2` for EVERY even exterior size `M2 = 2 m ≥ 2` (hence for
  arbitrarily large even `M2`)**: the unrestricted conditional weight has NO exponential form
  `C ρ₄(n) exp(i g' n)` for ANY `g' ∈ ℂ` (its 3-point ratio satisfies
  `u(0)² = (1/4) u(-1) u(1) ≠ u(-1) u(1)`). -/
theorem part5_counterexample_hidden_mode :
    -- (a) Part (2) still holds (`g' = 0`)
    (∀ (g : ℝ) (Q n : ℤ),
      Tendsto (fun M2 : ℕ => genNormFixedQ J_hid M2 g Q n) atTop
        (𝓝 ((p0Cond flatWeight 4 0 n : ℝ) : ℂ))) ∧
    -- (b) Part (3a) still holds (`g' = 0`) for every nonnegative summable `r` with `S₀ ≠ 0`
    (∀ (r : ℤ → ℝ), (∀ Q, 0 ≤ r Q) → Summable r → ∀ g : ℝ, regMom r g 0 ≠ 0 → ∀ n : ℤ,
      Tendsto (fun M2 : ℕ => genNormReg J_hid M2 g r n) atTop
        (𝓝 ((p0Cond flatWeight 4 0 n : ℝ) : ℂ))) ∧
    -- (c) Part (1) fails at `g = π / 2` for EVERY even `M2 = 2 m` (`1 ≤ m`)!
    (∀ m : ℕ, 1 ≤ m →
      ¬ ∃ g' : ℂ, HasExpConditionalForm flatWeight 4 0
        (genCondUnrestricted (J_hid (2 * m)) (Real.pi / 2)) g') := by
  let S : Finset ℤ := (finite_support_rho_shift flatWeight (M := 4) (by omega) 0).toFinset
  have hS_zero : ∀ m : ℤ, m ∉ S → rho flatWeight 4 (m : ℝ) = 0 := by
    intro m hm; simp only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm
    simpa using hm
  have hZpos : 0 < windowNormZero flatWeight 4 0 :=
    windowNormZero_pos flatWeight (by omega) (by linarith [Real.pi_pos]) Real.pi_pos.le
  have hZeq : (∑ m ∈ S, rho flatWeight 4 (m : ℝ)) = windowNormZero flatWeight 4 0 := by
    unfold windowNormZero cosetCharge
    simp only [zero_div, add_zero]
    exact (tsum_eq_sum fun m hm => hS_zero m hm).symm
  have hZne : (∑ m ∈ S, rho flatWeight 4 (m : ℝ)) ≠ 0 := by rw [hZeq]; exact hZpos.ne'
  have hp0_eq : ∀ n : ℤ, rho flatWeight 4 (n : ℝ) / (∑ m ∈ S, rho flatWeight 4 (m : ℝ)) =
      p0Cond flatWeight 4 0 n := fun n => by
    rw [hZeq]; unfold p0Cond cosetCharge; simp
  let a : ℕ → ℝ := fun M2 =>
    sigmaW flatWeight * Real.sqrt (M2 : ℝ) / (Real.sqrt (2 * Real.pi) * (Z0 flatWeight) ^ M2)
  have ha_ne : ∀ᶠ M2 : ℕ in atTop, a M2 ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with M2 hM2
    have hZ := Z0_pos flatWeight
    have hσ := sigmaW_pos flatWeight
    have hMpos : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast (by omega : 0 < M2)
    dsimp only [a]; positivity
  have hpt : ∀ m ∈ S, ∀ Q : ℤ,
      Tendsto (fun M2 : ℕ => a M2 * J_hid M2 m Q) atTop (𝓝 (rho flatWeight 4 (m : ℝ))) := by
    intro m _ Q
    by_cases hm0 : m = 0
    · subst hm0
      have hrew : ∀ M2 : ℕ, a M2 * J_hid M2 0 Q =
          rho flatWeight 4 0 *
            ((1 / 2) * scaledRho flatWeight M2 (Q : ℝ) +
              (1 / 4) * scaledRho flatWeight M2 ((Q : ℝ) - 1) +
              (1 / 4) * scaledRho flatWeight M2 ((Q : ℝ) + 1)) := fun M2 => by
        unfold J_hid scaledRho; dsimp only [a]; simp; ring
      simp_rw [hrew]
      have hsum := (((tendsto_scaledRho flatWeight (Q : ℝ)).const_mul (1 / 2 : ℝ)).add
        ((tendsto_scaledRho flatWeight ((Q : ℝ) - 1)).const_mul (1 / 4 : ℝ))).add
        ((tendsto_scaledRho flatWeight ((Q : ℝ) + 1)).const_mul (1 / 4 : ℝ))
      have h1 : ((1 / 2 : ℝ) * 1 + (1 / 4 : ℝ) * 1 + (1 / 4 : ℝ) * 1) = 1 := by norm_num
      rw [h1] at hsum
      simpa using hsum.const_mul (rho flatWeight 4 0)
    · have hrew : ∀ M2 : ℕ, a M2 * J_hid M2 m Q =
          rho flatWeight 4 (m : ℝ) * scaledRho flatWeight M2 ((Q : ℝ) - (m : ℝ)) := fun M2 => by
        unfold J_hid scaledRho; dsimp only [a]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hm0)]; ring
      simp_rw [hrew]
      simpa using (tendsto_scaledRho flatWeight ((Q : ℝ) - (m : ℝ))).const_mul (rho flatWeight 4 (m : ℝ))
  obtain ⟨Cu, hCu_pos, hCu⟩ := scaledRho_uniform_bound flatWeight
  let Rmax : ℝ := ∑ m ∈ S, rho flatWeight 4 (m : ℝ)
  have hdom : ∀ᶠ M2 : ℕ in atTop, ∀ m ∈ S, ∀ Q : ℤ, |a M2 * J_hid M2 m Q| ≤ Rmax * Cu := by
    filter_upwards [eventually_ge_atTop 2] with M2 hM2 m hm Q
    have hrm_nn : 0 ≤ rho flatWeight 4 (m : ℝ) := rho_nonneg flatWeight 4 _
    have hrm_le : rho flatWeight 4 (m : ℝ) ≤ Rmax :=
      Finset.single_le_sum (fun k _ => rho_nonneg flatWeight 4 _) hm
    by_cases hm0 : m = 0
    · subst hm0
      have hrew : a M2 * J_hid M2 0 Q =
          rho flatWeight 4 0 *
            ((1 / 2) * scaledRho flatWeight M2 (Q : ℝ) +
              (1 / 4) * scaledRho flatWeight M2 ((Q : ℝ) - 1) +
              (1 / 4) * scaledRho flatWeight M2 ((Q : ℝ) + 1)) := by
        unfold J_hid scaledRho; dsimp only [a]; simp; ring
      rw [hrew, abs_mul, abs_of_nonneg (rho_nonneg flatWeight 4 0)]
      have htri : |(1 / 2) * scaledRho flatWeight M2 (Q : ℝ) +
          (1 / 4) * scaledRho flatWeight M2 ((Q : ℝ) - 1) +
          (1 / 4) * scaledRho flatWeight M2 ((Q : ℝ) + 1)| ≤ Cu := by
        have h1 := abs_add_le ((1 / 2) * scaledRho flatWeight M2 (Q : ℝ) +
          (1 / 4) * scaledRho flatWeight M2 ((Q : ℝ) - 1))
          ((1 / 4) * scaledRho flatWeight M2 ((Q : ℝ) + 1))
        have h2 := abs_add_le ((1 / 2) * scaledRho flatWeight M2 (Q : ℝ))
          ((1 / 4) * scaledRho flatWeight M2 ((Q : ℝ) - 1))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h2
        linarith [hCu M2 hM2 (Q : ℝ), hCu M2 hM2 ((Q : ℝ) - 1), hCu M2 hM2 ((Q : ℝ) + 1)]
      have hrm0_le : rho flatWeight 4 0 ≤ Rmax := by simpa using hrm_le
      exact mul_le_mul hrm0_le htri (abs_nonneg _) (le_trans (rho_nonneg flatWeight 4 0) hrm0_le)
    · have hrew : a M2 * J_hid M2 m Q =
          rho flatWeight 4 (m : ℝ) * scaledRho flatWeight M2 ((Q : ℝ) - (m : ℝ)) := by
        unfold J_hid scaledRho; dsimp only [a]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hm0)]; ring
      rw [hrew, abs_mul, abs_of_nonneg hrm_nn]
      exact mul_le_mul hrm_le (hCu M2 hM2 _) (abs_nonneg _) (le_trans hrm_nn hrm_le)
  refine ⟨?_, ?_, ?_⟩
  · intro g Q n
    rw [← hp0_eq n]
    exact part5_part2_without_factorization
      (Filter.Eventually.of_forall fun M2 m hm => by unfold J_hid; rw [hS_zero m hm, zero_mul])
      hS_zero hZne ⟨a, ha_ne, fun m hm => hpt m hm Q⟩ n
  · intro r hr_nn hr_sum g hS0 n
    rw [← hp0_eq n]
    exact part5_part3a_without_factorization hr_nn hr_sum hS0
      (Filter.Eventually.of_forall fun M2 m hm Q => by unfold J_hid; rw [hS_zero m hm, zero_mul])
      hS_zero hZne ⟨a, Rmax * Cu, ha_ne, hpt, hdom⟩ n
  · -- Part (1) fails at `g = π / 2` for every `M2 = 2 * m` (`1 ≤ m`)
    intro m hm
    let M2 : ℕ := 2 * m
    let g : ℝ := Real.pi / 2
    let F : ℂ := extFactor flatWeight M2 g 0
    have hF_ne : F ≠ 0 := (extFactor_even_zero_pos flatWeight hm g).2
    -- Evaluate `genCondUnrestricted (J_hid M2) g n` for `n = -1, 0, 1`
    have hnonzero : ∀ n : ℤ, n ≠ 0 →
        genCondUnrestricted (J_hid M2) g n =
          F * (rho flatWeight 4 (n : ℝ) : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (n : ℂ)) := by
      intro n hn
      have hEq : genCondUnrestricted (J_hid M2) g n = condWeightUnrestricted flatWeight 4 M2 g 0 n := by
        unfold genCondUnrestricted condWeightUnrestricted J_hid jointWeight extCosetCharge cosetCharge
        refine tsum_congr fun Q => ?_
        rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]; simp
      rw [hEq, condWeightUnrestricted_eq flatWeight 4 (by omega) g 0 n]
      unfold cosetCharge; simp [F]
    have hzero_pt : genCondUnrestricted (J_hid M2) g 0 =
        ((1 / 2 : ℂ) * F) * (rho flatWeight 4 0 : ℂ) := by
      have hsum_rho : ∀ c : ℝ, Summable (fun Q : ℤ =>
          Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (rho flatWeight M2 ((Q : ℝ) + c) : ℂ)) := by
        intro c
        refine summable_of_ne_finset_zero
          (s := (finite_support_rho_shift flatWeight (M := M2) (by omega) c).toFinset) fun Q hQ => ?_
        simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hQ
        rw [hQ, Complex.ofReal_zero, mul_zero]
      have hF0 : (∑' Q : ℤ, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
          (rho flatWeight M2 (Q : ℝ) : ℂ)) = F := by
        unfold F extFactor; refine tsum_congr fun Q => by simp
      have hFm1 : (∑' Q : ℤ, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
          (rho flatWeight M2 ((Q : ℝ) - 1) : ℂ)) = Complex.exp (Complex.I * (g : ℂ)) * F := by
        rw [← Equiv.tsum_eq (Equiv.addRight (1 : ℤ)), ← hF0, ← tsum_mul_left]
        refine tsum_congr fun Q => ?_
        change Complex.exp (Complex.I * (g : ℂ) * ((Q + 1 : ℤ) : ℂ)) *
          (rho flatWeight M2 (((Q + 1 : ℤ) : ℝ) - 1) : ℂ) = _
        have h1 : ((Q + 1 : ℤ) : ℝ) - 1 = (Q : ℝ) := by push_cast; ring
        rw [h1]
        have he : Complex.exp (Complex.I * (g : ℂ) * ((Q + 1 : ℤ) : ℂ)) =
            Complex.exp (Complex.I * (g : ℂ)) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [he]; ring
      have hFp1 : (∑' Q : ℤ, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
          (rho flatWeight M2 ((Q : ℝ) + 1) : ℂ)) = Complex.exp (-(Complex.I * (g : ℂ))) * F := by
        rw [← Equiv.tsum_eq (Equiv.subRight (1 : ℤ)), ← hF0, ← tsum_mul_left]
        refine tsum_congr fun Q => ?_
        dsimp only [Equiv.subRight, Equiv.coe_fn_mk]
        have h1 : ((Q - 1 : ℤ) : ℝ) + 1 = (Q : ℝ) := by push_cast; ring
        rw [h1]
        have he : Complex.exp (Complex.I * (g : ℂ) * ((Q - 1 : ℤ) : ℂ)) =
            Complex.exp (-(Complex.I * (g : ℂ))) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [he]; ring
      have hsum0 : Summable (fun Q : ℤ =>
          Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (rho flatWeight M2 (Q : ℝ) : ℂ)) := by
        simpa using hsum_rho 0
      have hsumm1 : Summable (fun Q : ℤ =>
          Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (rho flatWeight M2 ((Q : ℝ) - 1) : ℂ)) := by
        simpa [sub_eq_add_neg] using hsum_rho (-1)
      have hsump1 : Summable (fun Q : ℤ =>
          Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (rho flatWeight M2 ((Q : ℝ) + 1) : ℂ)) :=
        hsum_rho 1
      unfold genCondUnrestricted J_hid
      have hrew : ∀ Q : ℤ, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
          ((rho flatWeight 4 ((0 : ℤ) : ℝ) *
            (if (0 : ℤ) = 0 then
              (1 / 2) * rho flatWeight M2 (Q : ℝ) +
              (1 / 4) * rho flatWeight M2 ((Q : ℝ) - 1) +
              (1 / 4) * rho flatWeight M2 ((Q : ℝ) + 1)
            else rho flatWeight M2 ((Q : ℝ) - ((0 : ℤ) : ℝ))) : ℝ) : ℂ) =
          (rho flatWeight 4 0 : ℂ) *
            (((1 / 2 : ℂ) * (Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (rho flatWeight M2 (Q : ℝ) : ℂ)) +
              (1 / 4 : ℂ) * (Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (rho flatWeight M2 ((Q : ℝ) - 1) : ℂ))) +
              (1 / 4 : ℂ) * (Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * (rho flatWeight M2 ((Q : ℝ) + 1) : ℂ))) := by
        intro Q; simp only [Int.cast_zero, ↓reduceIte]; push_cast; ring
      rw [tsum_congr hrew, tsum_mul_left,
        ((hsum0.mul_left _).add (hsumm1.mul_left _)).tsum_add (hsump1.mul_left _),
        (hsum0.mul_left _).tsum_add (hsumm1.mul_left _),
        tsum_mul_left, tsum_mul_left, tsum_mul_left, hF0, hFm1, hFp1]
      have hpi2 : Complex.exp (Complex.I * (g : ℂ)) + Complex.exp (-(Complex.I * (g : ℂ))) = 0 := by
        dsimp only [g]
        have h1 : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by ring
        have h2 : -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h2, h1, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two]
        push_cast; ring
      linear_combination (rho flatWeight 4 0 : ℂ) * (1 / 4 : ℂ) * F * hpi2
    -- Now refute `HasExpConditionalForm flatWeight 4 0 _ g'` using the 3 support points `{-1, 0, 1}`!
    rintro ⟨g', C, hC, hw⟩
    have hpos : ∀ k : ℤ, |k| ≤ 1 → 0 < rho flatWeight 4 (k : ℝ) := fun k hk => by
      apply rho_pos_of_abs_lt flatWeight (by omega)
      have : |(k : ℝ)| ≤ 1 := by exact_mod_cast hk
      norm_num; linarith
    have hpt_eq : ∀ k : ℤ, |k| ≤ 1 →
        (rho flatWeight 4 (k : ℝ) : ℂ) ≠ 0 := fun k hk => by exact_mod_cast (hpos k hk).ne'
    have eq_m1 : F * Complex.exp (Complex.I * (g : ℂ) * (-1 : ℂ)) =
        C * Complex.exp (Complex.I * g' * (-1 : ℂ)) := by
      have h := hw (-1); rw [hnonzero (-1) (by decide)] at h
      unfold cosetCharge at h
      simp only [zero_div, add_zero, Int.cast_neg, Int.cast_one, Complex.ofReal_neg,
        Complex.ofReal_one] at h
      have hne : (rho flatWeight 4 (-1 : ℝ) : ℂ) ≠ 0 := by simpa using hpt_eq (-1) (by decide)
      exact mul_left_cancel₀ hne (by linear_combination h)
    have eq_0 : (1 / 2 : ℂ) * F = C := by
      have h := hw 0; rw [hzero_pt] at h
      unfold cosetCharge at h
      simp only [zero_div, add_zero, Int.cast_zero, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one] at h
      have hne : (rho flatWeight 4 0 : ℂ) ≠ 0 := by simpa using hpt_eq 0 (by decide)
      exact mul_left_cancel₀ hne (by linear_combination h)
    have eq_1 : F * Complex.exp (Complex.I * (g : ℂ) * 1) =
        C * Complex.exp (Complex.I * g' * 1) := by
      have h := hw 1; rw [hnonzero 1 (by decide)] at h
      unfold cosetCharge at h
      simp only [zero_div, add_zero, Int.cast_one, Complex.ofReal_one] at h
      have hne : (rho flatWeight 4 (1 : ℝ) : ℂ) ≠ 0 := by simpa using hpt_eq 1 (by decide)
      exact mul_left_cancel₀ hne (by linear_combination h)
    have hprod : (F * Complex.exp (Complex.I * (g : ℂ) * (-1 : ℂ))) *
        (F * Complex.exp (Complex.I * (g : ℂ) * 1)) = F ^ 2 := by
      have : (F * Complex.exp (Complex.I * (g : ℂ) * (-1 : ℂ))) *
          (F * Complex.exp (Complex.I * (g : ℂ) * 1)) =
          F ^ 2 * (Complex.exp (Complex.I * (g : ℂ) * (-1 : ℂ)) *
            Complex.exp (Complex.I * (g : ℂ) * 1)) := by ring
      rw [this, ← Complex.exp_add]
      have : Complex.I * (g : ℂ) * (-1 : ℂ) + Complex.I * (g : ℂ) * 1 = 0 := by ring
      rw [this, Complex.exp_zero, mul_one]
    have hprodC : (C * Complex.exp (Complex.I * g' * (-1 : ℂ))) *
        (C * Complex.exp (Complex.I * g' * 1)) = C ^ 2 := by
      have : (C * Complex.exp (Complex.I * g' * (-1 : ℂ))) *
          (C * Complex.exp (Complex.I * g' * 1)) =
          C ^ 2 * (Complex.exp (Complex.I * g' * (-1 : ℂ)) *
            Complex.exp (Complex.I * g' * 1)) := by ring
      rw [this, ← Complex.exp_add]
      have : Complex.I * g' * (-1 : ℂ) + Complex.I * g' * 1 = 0 := by ring
      rw [this, Complex.exp_zero, mul_one]
    have hF2 : F ^ 2 = C ^ 2 := by rw [← hprod, eq_m1, eq_1, hprodC]
    rw [← eq_0] at hF2
    have h34 : (3 / 4 : ℂ) * F ^ 2 = 0 := by linear_combination hF2
    have hF2_zero : F ^ 2 = 0 := (mul_eq_zero.mp h34).resolve_left (by norm_num)
    exact hF_ne (sq_eq_zero_iff.mp hF2_zero)

/-- Elementary derivative limit `M * (exp (c / M) - 1) → c` as `M → ∞`. -/
lemma tendsto_nat_mul_exp_div_sub_one (c : ℝ) :
    Tendsto (fun M : ℕ => (M : ℝ) * (Real.exp (c / (M : ℝ)) - 1)) atTop (𝓝 c) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hd : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hcomp : Tendsto (fun M : ℕ => c / (M : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < M).ne'
      exact div_ne_zero hc hMne
    have hlim := (hslope.comp hcomp).const_mul c
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < M).ne'
    dsimp only [Function.comp_def, smul_eq_mul]
    rw [zero_add, Real.exp_zero]
    field_simp [hc, hMne]

/-- **Counterexample 5.2 (Weak `O(1/M2)` cross-coupling `J_weak`):**
Strictly positive non-factorized cross-coupling `exp((λ / M2) * k_n * (Q - k_n))` multiplying the
2D joint weight. -/
def J_weak (W : PlaquetteWeight) (M1 : ℕ) (φ lam : ℝ) (M2 : ℕ) (n Q : ℤ) : ℝ :=
  jointWeight W M1 M2 φ n Q *
    Real.exp ((lam / (M2 : ℝ)) * cosetCharge φ n * extCosetCharge φ Q n)

/-- **Part (5) Counterexample 5.2 (`J_weak`):**
For ANY `PlaquetteWeight W`, `1 ≤ M1`, `φ ∈ (-π, π]`, and `lam : ℝ`:
- **Part (2) STILL HOLDS with `g' = 0`** (for every `g, Q, n`).
- **Part (3a) for `sharpReg N` (away from Dirichlet zeros) STILL HOLDS with `g' = 0`**.
- **Part (3b-odd) at every Dirichlet root `g_p = 2 π p / (2 N + 1)` (`1 ≤ N, 1 ≤ p ≤ 2 N`)
  DEPENDS on 2D factorization:** the `O(1/M2)` cross-coupling rescales the affine slope by the
  factor `1 + lam * varW W / (4 π²)` (see `part5_counterexample_weak_coupling_cancels_root` for the
  critical coupling `lam = -4 π² / varW W`, where the affine `k`-dependence cancels completely and
  `genNormReg → p_0` even at every Dirichlet root). -/
theorem part5_counterexample_weak_coupling (W : PlaquetteWeight) {M1 : ℕ} (hM1 : 1 ≤ M1)
    {φ : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) (lam : ℝ) :
    -- (a) Part (2) still holds (`g' = 0`)
    (∀ (g : ℝ) (Q n : ℤ),
      Tendsto (fun M2 : ℕ => genNormFixedQ (J_weak W M1 φ lam) M2 g Q n) atTop
        (𝓝 ((p0Cond W M1 φ n : ℝ) : ℂ))) ∧
    -- (b) Part (3a) for `sharpReg N` (away from Dirichlet zeros) still holds (`g' = 0`)
    (∀ (N : ℕ) (g : ℝ), dirichletKernel N g ≠ 0 → ∀ n : ℤ,
      Tendsto (fun M2 : ℕ => genNormReg (J_weak W M1 φ lam) M2 g (sharpReg N) n) atTop
        (𝓝 ((p0Cond W M1 φ n : ℝ) : ℂ))) ∧
    -- (c) Part (3b-odd) at Dirichlet root `g_p`: slope is rescaled by `1 + lam * varW W / (4 π²)`
    (∀ (N p : ℕ), 1 ≤ N → 1 ≤ p → p ≤ 2 * N →
      let g_p : ℝ := 2 * Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1)
      let κ : ℝ := 1 + lam * varW W / (4 * Real.pi ^ 2)
      let denom : ℂ := 1 + 2 * Complex.I * (κ : ℂ) * (Real.tan (g_p / 2) : ℂ) *
        (meanChargeZero W M1 φ : ℂ)
      denom ≠ 0 ∧
      ∀ n : ℤ, Tendsto (fun M2 : ℕ => genNormReg (J_weak W M1 φ lam) M2 g_p (sharpReg N) n) atTop
        (𝓝 ((p0Cond W M1 φ n : ℂ) *
          (1 + 2 * Complex.I * (κ : ℂ) * (Real.tan (g_p / 2) : ℂ) * (cosetCharge φ n : ℂ)) /
          denom))) := by
  let S : Finset ℤ := (finite_support_rho_shift W hM1 (φ / (2 * Real.pi))).toFinset
  have hS_zero : ∀ m : ℤ, m ∉ S → rho W M1 (cosetCharge φ m) = 0 := by
    intro m hm; simp only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm; exact hm
  have hZpos : 0 < windowNormZero W M1 φ := windowNormZero_pos W hM1 hφ_lo hφ_hi
  have hZeq : (∑ m ∈ S, rho W M1 (cosetCharge φ m)) = windowNormZero W M1 φ := by
    unfold windowNormZero; exact (tsum_eq_sum fun m hm => hS_zero m hm).symm
  have hZne : (∑ m ∈ S, rho W M1 (cosetCharge φ m)) ≠ 0 := by rw [hZeq]; exact hZpos.ne'
  have hmean_eq : meanChargeZero W M1 φ = ∑ m ∈ S, p0Cond W M1 φ m * cosetCharge φ m := by
    unfold meanChargeZero p0Cond
    exact tsum_eq_sum fun m hm => by rw [hS_zero m hm, zero_div, zero_mul]
  let a : ℕ → ℝ := fun M2 =>
    sigmaW W * Real.sqrt (M2 : ℝ) / (Real.sqrt (2 * Real.pi) * (Z0 W) ^ M2)
  have ha_ne : ∀ᶠ M2 : ℕ in atTop, a M2 ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with M2 hM2
    have hZ := Z0_pos W; have hσ := sigmaW_pos W
    have hMpos : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast (by omega : 0 < M2)
    dsimp only [a]; positivity
  have hexp_lim : ∀ (m Q : ℤ),
      Tendsto (fun M2 : ℕ =>
        Real.exp ((lam / (M2 : ℝ)) * cosetCharge φ m * extCosetCharge φ Q m)) atTop (𝓝 1) := by
    intro m Q
    have h0 : Tendsto (fun M2 : ℕ =>
        (lam * cosetCharge φ m * extCosetCharge φ Q m) / (M2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrew : ∀ M2 : ℕ, (lam / (M2 : ℝ)) * cosetCharge φ m * extCosetCharge φ Q m =
        (lam * cosetCharge φ m * extCosetCharge φ Q m) / (M2 : ℝ) := fun M2 => by ring
    simp_rw [hrew]
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  have hpt : ∀ m Q : ℤ,
      Tendsto (fun M2 : ℕ => a M2 * J_weak W M1 φ lam M2 m Q) atTop
        (𝓝 (rho W M1 (cosetCharge φ m))) := by
    intro m Q
    have hrew : ∀ M2 : ℕ, a M2 * J_weak W M1 φ lam M2 m Q =
        rho W M1 (cosetCharge φ m) *
          (scaledRho W M2 (extCosetCharge φ Q m) *
            Real.exp ((lam / (M2 : ℝ)) * cosetCharge φ m * extCosetCharge φ Q m)) := fun M2 => by
      unfold J_weak jointWeight scaledRho; dsimp only [a]; ring
    simp_rw [hrew]
    simpa using ((tendsto_scaledRho W (extCosetCharge φ Q m)).mul (hexp_lim m Q)).const_mul _
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Part (2)
    intro g Q n
    have hp0 : rho W M1 (cosetCharge φ n) / (∑ m ∈ S, rho W M1 (cosetCharge φ m)) =
        p0Cond W M1 φ n := by rw [hZeq]; rfl
    rw [← hp0]
    exact part5_part2_without_factorization
      (Filter.Eventually.of_forall fun M2 m hm => by
        unfold J_weak jointWeight; rw [hS_zero m hm, zero_mul, zero_mul])
      hS_zero hZne ⟨a, ha_ne, fun m _ => hpt m Q⟩ n
  · -- (b) Part (3a) for finite-support `sharpReg N`
    intro N g hDne n
    let Qs : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hcond_eq : ∀ (M2 : ℕ) (m : ℤ),
        (a M2 : ℂ) * genCondReg (J_weak W M1 φ lam) M2 g (sharpReg N) m =
          ∑ Q ∈ Qs, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
            ((a M2 * J_weak W M1 φ lam M2 m Q : ℝ) : ℂ) := by
      intro M2 m
      unfold genCondReg
      rw [tsum_eq_sum (s := Qs), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun Q hQ => ?_
        have habs : |Q| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hQ)
        unfold sharpReg
        rw [ite_eq_left_iff.mpr (fun h => absurd habs h), Complex.ofReal_one, one_mul]
        push_cast; ring
      · intro Q hQ
        have hnot : ¬ |Q| ≤ (N : ℤ) := fun h => hQ (Finset.mem_Icc.mpr (abs_le.mp h))
        unfold sharpReg
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), Complex.ofReal_zero, zero_mul, zero_mul]
    have hcond_lim : ∀ m : ℤ,
        Tendsto (fun M2 : ℕ => (a M2 : ℂ) * genCondReg (J_weak W M1 φ lam) M2 g (sharpReg N) m)
          atTop (𝓝 ((rho W M1 (cosetCharge φ m) : ℂ) * dirichletKernel N g)) := by
      intro m
      simp_rw [hcond_eq]
      have htarget : (rho W M1 (cosetCharge φ m) : ℂ) * dirichletKernel N g =
          ∑ Q ∈ Qs, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
            (rho W M1 (cosetCharge φ m) : ℂ) := by
        unfold dirichletKernel; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ => by ring
      rw [htarget]
      exact tendsto_finset_sum_gen Qs fun Q _ =>
        ((Complex.continuous_ofReal.tendsto _).comp (hpt m Q)).const_mul _
    have hrew : (fun M2 : ℕ => genNormReg (J_weak W M1 φ lam) M2 g (sharpReg N) n) =ᶠ[atTop]
        fun M2 : ℕ => ((a M2 : ℂ) * genCondReg (J_weak W M1 φ lam) M2 g (sharpReg N) n) /
          (∑ m ∈ S, (a M2 : ℂ) * genCondReg (J_weak W M1 φ lam) M2 g (sharpReg N) m) := by
      filter_upwards [ha_ne] with M2 ha
      have haC : (a M2 : ℂ) ≠ 0 := by exact_mod_cast ha
      unfold genNormReg
      have htsum : (∑' m : ℤ, genCondReg (J_weak W M1 φ lam) M2 g (sharpReg N) m) =
          ∑ m ∈ S, genCondReg (J_weak W M1 φ lam) M2 g (sharpReg N) m := by
        refine tsum_eq_sum fun m hm => ?_
        unfold genCondReg J_weak jointWeight; simp [hS_zero m hm]
      rw [htsum, ← Finset.mul_sum, mul_div_mul_left _ _ haC]
    refine Tendsto.congr' hrew.symm ?_
    have hden : Tendsto (fun M2 : ℕ =>
        ∑ m ∈ S, (a M2 : ℂ) * genCondReg (J_weak W M1 φ lam) M2 g (sharpReg N) m) atTop
        (𝓝 ((windowNormZero W M1 φ : ℂ) * dirichletKernel N g)) := by
      have htarget : (windowNormZero W M1 φ : ℂ) * dirichletKernel N g =
          ∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * dirichletKernel N g := by
        rw [← hZeq, Complex.ofReal_sum, Finset.sum_mul]
      rw [htarget]
      exact tendsto_finset_sum_gen S fun m _ => hcond_lim m
    have hden_ne : (windowNormZero W M1 φ : ℂ) * dirichletKernel N g ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hZpos.ne') hDne
    have hlim := (hcond_lim n).div hden hden_ne
    rw [mul_div_mul_right _ _ hDne, ← Complex.ofReal_div] at hlim
    exact hlim
  · -- (c) Part (3b-odd) at Dirichlet root `g_p`: shifted affine slope!
    intro N p hN hp1 hp2 g_p κ denom
    have hdir : dirichletKernel N g_p = 0 ∧ dirichletMom2 N g_p ≠ 0 ∧
        dirichletMom1 N g_p / (-dirichletMom2 N g_p) = Complex.I * (Real.tan (g_p / 2) : ℂ) :=
      dirichlet_at_root hN hp1 hp2
    rcases hdir with ⟨hD0, hM2_ne, hratio⟩
    have hdenom_ne : denom ≠ 0 := by
      intro h
      dsimp only [denom] at h
      set t : ℝ := Real.tan (g_p / 2)
      have hre := congr_arg Complex.re h
      simp [Complex.mul_re] at hre
    refine ⟨hdenom_ne, fun n => ?_⟩
    let Qs : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    -- Pointwise `O(1/M2)` limit for each fixed `(m, Q)`:
    -- `M2 * (scaledRho(Q - k_m) * exp((lam/M2) k_m (Q - k_m)) - 1) → γ₄/8 - 2π²/σ² (Q - k_m)² + lam k_m (Q - k_m)`
    have hpt_deriv : ∀ (m Q : ℤ),
        Tendsto (fun M2 : ℕ => (M2 : ℝ) *
          (scaledRho W M2 (extCosetCharge φ Q m) *
            Real.exp ((lam / (M2 : ℝ)) * cosetCharge φ m * extCosetCharge φ Q m) - 1))
          atTop
          (𝓝 (kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * (extCosetCharge φ Q m) ^ 2 +
            lam * cosetCharge φ m * extCosetCharge φ Q m)) := by
      intro m Q
      have hrew : ∀ M2 : ℕ,
          (M2 : ℝ) * (scaledRho W M2 (extCosetCharge φ Q m) *
            Real.exp ((lam / (M2 : ℝ)) * cosetCharge φ m * extCosetCharge φ Q m) - 1) =
          ((M2 : ℝ) * (scaledRho W M2 (extCosetCharge φ Q m) - 1)) *
            Real.exp ((lam / (M2 : ℝ)) * cosetCharge φ m * extCosetCharge φ Q m) +
          (M2 : ℝ) * (Real.exp ((lam * cosetCharge φ m * extCosetCharge φ Q m) / (M2 : ℝ)) - 1) := by
        intro M2
        have harg : (lam / (M2 : ℝ)) * cosetCharge φ m * extCosetCharge φ Q m =
            (lam * cosetCharge φ m * extCosetCharge φ Q m) / (M2 : ℝ) := by ring
        rw [harg]; ring
      simp_rw [hrew]
      have h1 := (tendsto_mul_scaledRho_sub_one W (extCosetCharge φ Q m)).mul (hexp_lim m Q)
      rw [mul_one] at h1
      exact h1.add (tendsto_nat_mul_exp_div_sub_one (lam * cosetCharge φ m * extCosetCharge φ Q m))
    -- Sum over `Q ∈ Qs`: since `dirichletKernel N g_p = 0`, all `Q`-independent terms drop out!
    let c0 : ℂ := ((-(2 * Real.pi ^ 2 / varW W) : ℝ) : ℂ)
    have hc0_ne : c0 ≠ 0 := by
      dsimp only [c0]; exact_mod_cast (neg_ne_zero.mpr (div_ne_zero (by positivity) (varW_pos W).ne'))
    have hM1_eq : dirichletMom1 N g_p = -(Complex.I * (Real.tan (g_p / 2) : ℂ)) * dirichletMom2 N g_p := by
      have h := (div_eq_iff (neg_ne_zero.mpr hM2_ne)).mp hratio
      linear_combination h
    have hcond_M2_lim : ∀ m : ℤ,
        Tendsto (fun M2 : ℕ =>
          (M2 : ℂ) * ((a M2 : ℂ) * genCondReg (J_weak W M1 φ lam) M2 g_p (sharpReg N) m))
          atTop
          (𝓝 ((rho W M1 (cosetCharge φ m) : ℂ) * (c0 * dirichletMom2 N g_p *
            (1 + 2 * Complex.I * (κ : ℂ) * (Real.tan (g_p / 2) : ℂ) * (cosetCharge φ m : ℂ))))) := by
      intro m
      have hrew : ∀ M2 : ℕ,
          (M2 : ℂ) * ((a M2 : ℂ) * genCondReg (J_weak W M1 φ lam) M2 g_p (sharpReg N) m) =
          (rho W M1 (cosetCharge φ m) : ℂ) *
            ∑ Q ∈ Qs, Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ)) *
              (((M2 : ℝ) * (scaledRho W M2 (extCosetCharge φ Q m) *
                Real.exp ((lam / (M2 : ℝ)) * cosetCharge φ m * extCosetCharge φ Q m) - 1) : ℝ) : ℂ) := by
        intro M2
        unfold genCondReg
        rw [tsum_eq_sum (s := Qs)]
        · have hsub0 : (∑ Q ∈ Qs, Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ)) * ((M2 : ℝ) : ℂ)) = 0 := by
            rw [← Finset.sum_mul]
            change dirichletKernel N g_p * (M2 : ℂ) = 0
            rw [hD0, zero_mul]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          have hzero_add : (∑ Q ∈ Qs, (rho W M1 (cosetCharge φ m) : ℂ) *
              (Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ)) * ((M2 : ℝ) : ℂ))) = 0 := by
            rw [← Finset.mul_sum, hsub0, mul_zero]
          have hsub_eq : (∑ Q ∈ Qs, (rho W M1 (cosetCharge φ m) : ℂ) *
              (Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ)) *
                (((M2 : ℝ) * (scaledRho W M2 (extCosetCharge φ Q m) *
                  Real.exp ((lam / (M2 : ℝ)) * cosetCharge φ m * extCosetCharge φ Q m) - 1) : ℝ) : ℂ))) =
              (∑ Q ∈ Qs, (M2 : ℂ) * ((a M2 : ℂ) * ((sharpReg N Q : ℂ) *
                Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ)) *
                (J_weak W M1 φ lam M2 m Q : ℂ)))) -
              (∑ Q ∈ Qs, (rho W M1 (cosetCharge φ m) : ℂ) *
                (Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ)) * ((M2 : ℝ) : ℂ))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun Q hQ => ?_
            have habs : |Q| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hQ)
            unfold sharpReg J_weak jointWeight scaledRho
            rw [ite_eq_left_iff.mpr (fun h => absurd habs h)]
            dsimp only [a]; push_cast; ring
          rw [hsub_eq, hzero_add, sub_zero]
        · intro Q hQ
          have hnot : ¬ |Q| ≤ (N : ℤ) := fun h => hQ (Finset.mem_Icc.mpr (abs_le.mp h))
          unfold sharpReg
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), Complex.ofReal_zero, zero_mul, zero_mul]
      simp_rw [hrew]
      have hsum_lim : Tendsto (fun M2 : ℕ =>
          ∑ Q ∈ Qs, Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ)) *
            (((M2 : ℝ) * (scaledRho W M2 (extCosetCharge φ Q m) *
              Real.exp ((lam / (M2 : ℝ)) * cosetCharge φ m * extCosetCharge φ Q m) - 1) : ℝ) : ℂ))
          atTop
          (𝓝 (∑ Q ∈ Qs, Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ)) *
            (((kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * (extCosetCharge φ Q m) ^ 2 +
              lam * cosetCharge φ m * extCosetCharge φ Q m : ℝ) : ℂ)))) :=
        tendsto_finset_sum_gen Qs fun Q _ =>
          ((Complex.continuous_ofReal.tendsto _).comp (hpt_deriv m Q)).const_mul _
      have heval : (∑ Q ∈ Qs, Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ)) *
            (((kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * (extCosetCharge φ Q m) ^ 2 +
              lam * cosetCharge φ m * extCosetCharge φ Q m : ℝ) : ℂ))) =
          c0 * dirichletMom2 N g_p *
            (1 + 2 * Complex.I * (κ : ℂ) * (Real.tan (g_p / 2) : ℂ) * (cosetCharge φ m : ℂ)) := by
        let k : ℂ := (cosetCharge φ m : ℂ)
        let b0 : ℂ := ((kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * (cosetCharge φ m) ^ 2 -
          lam * (cosetCharge φ m) ^ 2 : ℝ) : ℂ)
        let b1 : ℂ := (((4 * Real.pi ^ 2 / varW W + lam) * cosetCharge φ m : ℝ) : ℂ)
        have hpoly : ∀ Q : ℤ,
            Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ)) *
              (((kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * (extCosetCharge φ Q m) ^ 2 +
                lam * cosetCharge φ m * extCosetCharge φ Q m : ℝ) : ℂ)) =
            (b0 * Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ)) +
              b1 * ((Q : ℂ) * Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ)))) +
              c0 * ((Q : ℂ) ^ 2 * Complex.exp (Complex.I * (g_p : ℂ) * (Q : ℂ))) := by
          intro Q; unfold extCosetCharge; dsimp only [b0, b1, c0]; push_cast; ring
        rw [Finset.sum_congr rfl fun Q _ => hpoly Q, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        change b0 * dirichletKernel N g_p + b1 * dirichletMom1 N g_p + c0 * dirichletMom2 N g_p = _
        rw [hD0, mul_zero, zero_add, hM1_eq]
        dsimp only [b1, c0, κ]
        have hσ2C : (varW W : ℂ) ≠ 0 := by exact_mod_cast (varW_pos W).ne'
        have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        set tC : ℂ := (Real.tan (g_p / 2) : ℂ)
        set M2C : ℂ := dirichletMom2 N g_p
        push_cast
        field_simp [hσ2C, hpiC]
        ring
      rw [heval] at hsum_lim
      exact hsum_lim.const_mul _
    have hrew_ratio : (fun M2 : ℕ => genNormReg (J_weak W M1 φ lam) M2 g_p (sharpReg N) n) =ᶠ[atTop]
        fun M2 : ℕ =>
          ((M2 : ℂ) * ((a M2 : ℂ) * genCondReg (J_weak W M1 φ lam) M2 g_p (sharpReg N) n)) /
          (∑ m ∈ S, (M2 : ℂ) * ((a M2 : ℂ) * genCondReg (J_weak W M1 φ lam) M2 g_p (sharpReg N) m)) := by
      filter_upwards [ha_ne, eventually_ge_atTop 2] with M2 ha hM2
      have hMC : (M2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < M2).ne'
      have haC : (a M2 : ℂ) ≠ 0 := by exact_mod_cast ha
      unfold genNormReg
      have htsum : (∑' m : ℤ, genCondReg (J_weak W M1 φ lam) M2 g_p (sharpReg N) m) =
          ∑ m ∈ S, genCondReg (J_weak W M1 φ lam) M2 g_p (sharpReg N) m := by
        refine tsum_eq_sum fun m hm => ?_
        unfold genCondReg J_weak jointWeight; simp [hS_zero m hm]
      rw [htsum, ← Finset.mul_sum, ← Finset.mul_sum,
        mul_div_mul_left _ _ hMC, mul_div_mul_left _ _ haC]
    refine Tendsto.congr' hrew_ratio.symm ?_
    have hden_lim : Tendsto (fun M2 : ℕ =>
        ∑ m ∈ S, (M2 : ℂ) * ((a M2 : ℂ) * genCondReg (J_weak W M1 φ lam) M2 g_p (sharpReg N) m))
        atTop (𝓝 ((windowNormZero W M1 φ : ℂ) * (c0 * dirichletMom2 N g_p * denom))) := by
      have hsum_target : (windowNormZero W M1 φ : ℂ) * (c0 * dirichletMom2 N g_p * denom) =
          ∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * (c0 * dirichletMom2 N g_p *
            (1 + 2 * Complex.I * (κ : ℂ) * (Real.tan (g_p / 2) : ℂ) * (cosetCharge φ m : ℂ))) := by
        have h1 : (∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * (cosetCharge φ m : ℂ)) =
            (windowNormZero W M1 φ : ℂ) * (meanChargeZero W M1 φ : ℂ) := by
          rw [hmean_eq, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          unfold p0Cond; rw [Complex.ofReal_mul, Complex.ofReal_div]
          have hZC : (windowNormZero W M1 φ : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
          field_simp [hZC]
        have h2 : ∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * (c0 * dirichletMom2 N g_p *
            (1 + 2 * Complex.I * (κ : ℂ) * (Real.tan (g_p / 2) : ℂ) * (cosetCharge φ m : ℂ))) =
            c0 * dirichletMom2 N g_p * (∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ)) +
            c0 * dirichletMom2 N g_p * (2 * Complex.I * (κ : ℂ) * (Real.tan (g_p / 2) : ℂ)) *
              (∑ m ∈ S, (rho W M1 (cosetCharge φ m) : ℂ) * (cosetCharge φ m : ℂ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [h2, ← Complex.ofReal_sum, hZeq, h1]; dsimp only [denom]; ring
      rw [hsum_target]
      exact tendsto_finset_sum_gen S fun m _ => hcond_M2_lim m
    have hden_tot_ne : (windowNormZero W M1 φ : ℂ) * (c0 * dirichletMom2 N g_p * denom) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hZpos.ne') (mul_ne_zero (mul_ne_zero hc0_ne hM2_ne) hdenom_ne)
    have hlim := (hcond_M2_lim n).div hden_lim hden_tot_ne
    have hsimp : (rho W M1 (cosetCharge φ n) : ℂ) * (c0 * dirichletMom2 N g_p *
        (1 + 2 * Complex.I * (κ : ℂ) * (Real.tan (g_p / 2) : ℂ) * (cosetCharge φ n : ℂ))) /
        ((windowNormZero W M1 φ : ℂ) * (c0 * dirichletMom2 N g_p * denom)) =
        (p0Cond W M1 φ n : ℂ) *
          (1 + 2 * Complex.I * (κ : ℂ) * (Real.tan (g_p / 2) : ℂ) * (cosetCharge φ n : ℂ)) /
          denom := by
      unfold p0Cond; rw [Complex.ofReal_div]
      have hZC : (windowNormZero W M1 φ : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
      set tC : ℂ := (Real.tan (g_p / 2) : ℂ)
      field_simp [hZC, hc0_ne, hM2_ne, hdenom_ne]
    rwa [hsimp] at hlim

/-- Corollary of Counterexample 5.2 (for `M1 ≥ 1, φ ∈ (-π, π], 1 ≤ N, 1 ≤ p ≤ 2 N`): at critical
weak cross-coupling `λ = -4 π² / varW W`, the Dirichlet-root affine anomaly at
`g_p = 2 π p / (2 N + 1)` cancels completely and `genNormReg → p_0` (`g' = 0`). -/
theorem part5_counterexample_weak_coupling_cancels_root (W : PlaquetteWeight) {M1 N p : ℕ}
    (hM1 : 1 ≤ M1) (hN : 1 ≤ N) (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * N)
    {φ : ℝ} (hφ_lo : -Real.pi < φ) (hφ_hi : φ ≤ Real.pi) (n : ℤ) :
    let g_p : ℝ := 2 * Real.pi * (p : ℝ) / (2 * (N : ℝ) + 1)
    let lam_crit : ℝ := -(4 * Real.pi ^ 2 / varW W)
    Tendsto (fun M2 : ℕ => genNormReg (J_weak W M1 φ lam_crit) M2 g_p (sharpReg N) n) atTop
      (𝓝 ((p0Cond W M1 φ n : ℝ) : ℂ)) := by
  intro g_p lam_crit
  have ⟨_, _, hroot⟩ := part5_counterexample_weak_coupling W hM1 hφ_lo hφ_hi lam_crit
  have ⟨_, ht⟩ := hroot N p hN hp1 hp2
  have hκ : 1 + lam_crit * varW W / (4 * Real.pi ^ 2) = 0 := by
    dsimp only [lam_crit]; field_simp [(varW_pos W).ne', Real.pi_ne_zero]; ring
  have htn := ht n
  rw [hκ] at htn
  simpa using htn

/-- **Counterexample 5.3 (`O(1)` cross-coupling `J_O1`):**
Strictly positive `O(1)` non-factorized cross-coupling multiplying `jointWeight flatWeight 4 M2 0`
by `2` at `(n = 0, Q = 0)` and `1` elsewhere. -/
def J_O1 (M2 : ℕ) (n Q : ℤ) : ℝ :=
  jointWeight flatWeight 4 M2 0 n Q * (if n = 0 ∧ Q = 0 then 2 else 1)

/-- **Part (5) Counterexample 5.3 (`J_O1`):**
An `O(1)` window-exterior cross-coupling breaks BOTH Part (2) (limiting weight retains explicit
`Q`-dependence: `lim_{Q=0} ≠ lim_{Q=1}`) AND Part (3a) for `sharpReg 1` (limiting weight retains
explicit `g`-dependence away from Dirichlet zeros: `lim_{g=0} ≠ lim_{g=π/2}`). -/
theorem part5_counterexample_O1_coupling :
    let p0 := p0Cond flatWeight 4 0 0
    -- (a) Part (2) breaks: distinct limits at `Q = 0` vs `Q = 1`
    (Tendsto (fun M2 : ℕ => genNormFixedQ J_O1 M2 0 0 0) atTop
        (𝓝 (((2 * p0 / (1 + p0) : ℝ) : ℂ))) ∧
      Tendsto (fun M2 : ℕ => genNormFixedQ J_O1 M2 0 1 0) atTop
        (𝓝 ((p0 : ℝ) : ℂ)) ∧
      ((2 * p0 / (1 + p0) : ℝ) : ℂ) ≠ (p0 : ℂ)) ∧
    -- (b) Part (3a) breaks away from Dirichlet zeros (`sharpReg 1`, `g = 0` vs `g = π / 2`)
    (dirichletKernel 1 0 ≠ 0 ∧ dirichletKernel 1 (Real.pi / 2) ≠ 0 ∧
      Tendsto (fun M2 : ℕ => genNormReg J_O1 M2 0 (sharpReg 1) 0) atTop
        (𝓝 ((((4 / 3) * p0 / (1 + (1 / 3) * p0) : ℝ) : ℂ))) ∧
      Tendsto (fun M2 : ℕ => genNormReg J_O1 M2 (Real.pi / 2) (sharpReg 1) 0) atTop
        (𝓝 (((2 * p0 / (1 + p0) : ℝ) : ℂ))) ∧
      ((((4 / 3) * p0 / (1 + (1 / 3) * p0) : ℝ) : ℂ) ≠ ((2 * p0 / (1 + p0) : ℝ) : ℂ))) := by
  intro p0
  let S : Finset ℤ := (finite_support_rho_shift flatWeight (M := 4) (by omega) 0).toFinset
  have hS_zero : ∀ m : ℤ, m ∉ S → rho flatWeight 4 (cosetCharge 0 m) = 0 := by
    intro m hm; simp only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm
    unfold cosetCharge; simpa using hm
  have hZpos : 0 < windowNormZero flatWeight 4 0 :=
    windowNormZero_pos flatWeight (by omega) (by linarith [Real.pi_pos]) Real.pi_pos.le
  have hZeq : (∑ m ∈ S, rho flatWeight 4 (cosetCharge 0 m)) = windowNormZero flatWeight 4 0 := by
    unfold windowNormZero; exact (tsum_eq_sum fun m hm => hS_zero m hm).symm
  have h0_pos : 0 < rho flatWeight 4 (cosetCharge 0 0) := by
    apply rho_pos_of_abs_lt flatWeight (by omega); unfold cosetCharge; norm_num
  have h1_pos : 0 < rho flatWeight 4 (cosetCharge 0 1) := by
    apply rho_pos_of_abs_lt flatWeight (by omega); unfold cosetCharge; norm_num
  have h0_mem : (0 : ℤ) ∈ S := by
    simp only [S, Set.Finite.mem_toFinset, Function.mem_support]
    unfold cosetCharge at h0_pos; simpa using h0_pos.ne'
  have h1_mem : (1 : ℤ) ∈ S := by
    simp only [S, Set.Finite.mem_toFinset, Function.mem_support]
    unfold cosetCharge at h1_pos; simpa using h1_pos.ne'
  have hp0_pos : 0 < p0 := div_pos h0_pos hZpos
  have hp0_lt1 : p0 < 1 := by
    dsimp only [p0]; unfold p0Cond
    rw [div_lt_one hZpos, ← hZeq]
    have hsub : ({0, 1} : Finset ℤ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => rho flatWeight 4 (cosetCharge 0 m))
      hsub fun m _ _ => rho_nonneg flatWeight 4 _
    rw [Finset.sum_pair (zero_ne_one : (0 : ℤ) ≠ 1)] at hle
    linarith
  let a : ℕ → ℝ := fun M2 =>
    sigmaW flatWeight * Real.sqrt (M2 : ℝ) / (Real.sqrt (2 * Real.pi) * (Z0 flatWeight) ^ M2)
  have ha_ne : ∀ᶠ M2 : ℕ in atTop, a M2 ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with M2 hM2
    have hZ := Z0_pos flatWeight; have hσ := sigmaW_pos flatWeight
    have hMpos : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast (by omega : 0 < M2)
    dsimp only [a]; positivity
  have hpt : ∀ (m Q : ℤ),
      Tendsto (fun M2 : ℕ => a M2 * J_O1 M2 m Q) atTop
        (𝓝 (rho flatWeight 4 (cosetCharge 0 m) * (if m = 0 ∧ Q = 0 then 2 else 1))) := by
    intro m Q
    have hrew : ∀ M2 : ℕ, a M2 * J_O1 M2 m Q =
        (rho flatWeight 4 (cosetCharge 0 m) * (if m = 0 ∧ Q = 0 then 2 else 1)) *
          scaledRho flatWeight M2 (extCosetCharge 0 Q m) := fun M2 => by
      unfold J_O1 jointWeight scaledRho; dsimp only [a]; ring
    simp_rw [hrew]
    have h := (tendsto_scaledRho flatWeight (extCosetCharge 0 Q m)).const_mul
      (rho flatWeight 4 (cosetCharge 0 m) * (if m = 0 ∧ Q = 0 then 2 else 1))
    rwa [mul_one] at h
  -- Helper for Part (2) at `Q = 0` and `Q = 1`
  have hQ0 : Tendsto (fun M2 : ℕ => genNormFixedQ J_O1 M2 0 0 0) atTop
      (𝓝 (((2 * p0 / (1 + p0) : ℝ) : ℂ))) := by
    let ρ0 (m : ℤ) : ℝ := rho flatWeight 4 (cosetCharge 0 m) * (if m = 0 ∧ (0 : ℤ) = 0 then 2 else 1)
    have hsum0 : ∑ m ∈ S, ρ0 m = windowNormZero flatWeight 4 0 + rho flatWeight 4 (cosetCharge 0 0) := by
      have hrew : ∀ m ∈ S, ρ0 m = rho flatWeight 4 (cosetCharge 0 m) +
          if m = 0 then rho flatWeight 4 (cosetCharge 0 0) else 0 := fun m _ => by
        dsimp only [ρ0]; split_ifs with h1 h2 <;> simp_all; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, hZeq, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h => absurd h0_mem h)]
    have hZ0ne : ∑ m ∈ S, ρ0 m ≠ 0 := by rw [hsum0]; positivity
    have hrat : ρ0 0 / (∑ m ∈ S, ρ0 m) = 2 * p0 / (1 + p0) := by
      rw [hsum0]; dsimp only [ρ0, p0]; unfold p0Cond; simp only [and_self, ↓reduceIte]
      field_simp [hZpos.ne', (by positivity : windowNormZero flatWeight 4 0 + rho flatWeight 4 (cosetCharge 0 0) ≠ 0)]
    rw [← hrat]
    exact part5_part2_without_factorization
      (Filter.Eventually.of_forall fun M2 m hm => by unfold J_O1 jointWeight; rw [hS_zero m hm, zero_mul, zero_mul])
      (fun m hm => by dsimp only [ρ0]; rw [hS_zero m hm, zero_mul])
      hZ0ne ⟨a, ha_ne, fun m _ => hpt m 0⟩ 0
  have hQ1 : Tendsto (fun M2 : ℕ => genNormFixedQ J_O1 M2 0 1 0) atTop (𝓝 ((p0 : ℝ) : ℂ)) := by
    have hrat : rho flatWeight 4 (cosetCharge 0 0) / (∑ m ∈ S, rho flatWeight 4 (cosetCharge 0 m)) = p0 := by
      rw [hZeq]; rfl
    rw [← hrat]
    exact part5_part2_without_factorization
      (Filter.Eventually.of_forall fun M2 m hm => by unfold J_O1 jointWeight; rw [hS_zero m hm, zero_mul, zero_mul])
      hS_zero (by rw [hZeq]; exact hZpos.ne')
      ⟨a, ha_ne, fun m _ => by simpa using hpt m 1⟩ 0
  -- Helper for `dirichletKernel 1 g`
  have hD1_eq : ∀ g : ℝ, dirichletKernel 1 g =
      Complex.exp (-(Complex.I * (g : ℂ))) + 1 + Complex.exp (Complex.I * (g : ℂ)) := by
    intro g; unfold dirichletKernel
    simp only [Nat.cast_one]
    rw [show Finset.Icc (-(1 : ℤ)) 1 = ({-1, 0, 1} : Finset ℤ) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_zero, Complex.exp_zero, mul_one, mul_neg]
    ring
  have hD1_0 : dirichletKernel 1 0 = 3 := by rw [hD1_eq]; norm_num
  have hD1_pi2 : dirichletKernel 1 (Real.pi / 2) = 1 := by
    rw [hD1_eq]
    have h1 : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by ring
    have h2 : -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h2, h1, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two]
    push_cast; ring
  -- General limit of `genNormReg J_O1 M2 g (sharpReg 1) 0` for `g` with `dirichletKernel 1 g = d > 0`
  have hReg1 : ∀ (g : ℝ) (d : ℝ), 0 < d → dirichletKernel 1 g = (d : ℂ) →
      Tendsto (fun M2 : ℕ => genNormReg J_O1 M2 g (sharpReg 1) 0) atTop
        (𝓝 ((((1 + 1 / d) * p0 / (1 + (1 / d) * p0) : ℝ) : ℂ))) := by
    intro g d hd hDg
    let Qs : Finset ℤ := Finset.Icc (-1) 1
    have hcond_eq : ∀ (M2 : ℕ) (m : ℤ),
        (a M2 : ℂ) * genCondReg J_O1 M2 g (sharpReg 1) m =
          ∑ Q ∈ Qs, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) * ((a M2 * J_O1 M2 m Q : ℝ) : ℂ) := by
      intro M2 m; unfold genCondReg
      rw [tsum_eq_sum (s := Qs), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun Q hQ => ?_
        have habs : |Q| ≤ (1 : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hQ)
        unfold sharpReg; simp only [Nat.cast_one]
        rw [ite_eq_left_iff.mpr (fun h => absurd habs h), Complex.ofReal_one, one_mul]
        push_cast; ring
      · intro Q hQ
        have hnot : ¬ |Q| ≤ (1 : ℤ) := fun h => hQ (Finset.mem_Icc.mpr (abs_le.mp h))
        unfold sharpReg; simp only [Nat.cast_one]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), Complex.ofReal_zero, zero_mul, zero_mul]
    have hcond_lim : ∀ m : ℤ,
        Tendsto (fun M2 : ℕ => (a M2 : ℂ) * genCondReg J_O1 M2 g (sharpReg 1) m) atTop
          (𝓝 ((rho flatWeight 4 (cosetCharge 0 m) : ℂ) * ((d : ℂ) + if m = 0 then 1 else 0))) := by
      intro m; simp_rw [hcond_eq]
      have htarget : (rho flatWeight 4 (cosetCharge 0 m) : ℂ) * ((d : ℂ) + if m = 0 then 1 else 0) =
          ∑ Q ∈ Qs, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
            ((rho flatWeight 4 (cosetCharge 0 m) * (if m = 0 ∧ Q = 0 then 2 else 1) : ℝ) : ℂ) := by
        have hrew : ∀ Q ∈ Qs, Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) *
            ((rho flatWeight 4 (cosetCharge 0 m) * (if m = 0 ∧ Q = 0 then 2 else 1) : ℝ) : ℂ) =
            (rho flatWeight 4 (cosetCharge 0 m) : ℂ) * Complex.exp (Complex.I * (g : ℂ) * (Q : ℂ)) +
            (if Q = 0 then (if m = 0 then (rho flatWeight 4 (cosetCharge 0 m) : ℂ) else 0) else 0) := by
          intro Q _
          by_cases hQ0 : Q = 0
          · subst hQ0; by_cases hm0 : m = 0 <;> simp [hm0]; ring
          · simp [hQ0]; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd (by decide : (0 : ℤ) ∈ Qs) h)]
        change _ = (rho flatWeight 4 (cosetCharge 0 m) : ℂ) * dirichletKernel 1 g + _
        rw [hDg]; split_ifs <;> ring
      rw [htarget]
      exact tendsto_finset_sum_gen Qs fun Q _ =>
        ((Complex.continuous_ofReal.tendsto _).comp (hpt m Q)).const_mul _
    have hrew : (fun M2 : ℕ => genNormReg J_O1 M2 g (sharpReg 1) 0) =ᶠ[atTop]
        fun M2 : ℕ => ((a M2 : ℂ) * genCondReg J_O1 M2 g (sharpReg 1) 0) /
          (∑ m ∈ S, (a M2 : ℂ) * genCondReg J_O1 M2 g (sharpReg 1) m) := by
      filter_upwards [ha_ne] with M2 ha
      have haC : (a M2 : ℂ) ≠ 0 := by exact_mod_cast ha
      unfold genNormReg
      have htsum : (∑' m : ℤ, genCondReg J_O1 M2 g (sharpReg 1) m) =
          ∑ m ∈ S, genCondReg J_O1 M2 g (sharpReg 1) m := by
        refine tsum_eq_sum fun m hm => ?_
        unfold genCondReg J_O1 jointWeight; simp [hS_zero m hm]
      rw [htsum, ← Finset.mul_sum, mul_div_mul_left _ _ haC]
    refine Tendsto.congr' hrew.symm ?_
    have hden_val : ∑ m ∈ S, (rho flatWeight 4 (cosetCharge 0 m) : ℂ) * ((d : ℂ) + if m = 0 then 1 else 0) =
        ((windowNormZero flatWeight 4 0 * d + rho flatWeight 4 (cosetCharge 0 0) : ℝ) : ℂ) := by
      have hrew : ∀ m ∈ S, (rho flatWeight 4 (cosetCharge 0 m) : ℂ) * ((d : ℂ) + if m = 0 then 1 else 0) =
          (rho flatWeight 4 (cosetCharge 0 m) : ℂ) * (d : ℂ) +
          if m = 0 then (rho flatWeight 4 (cosetCharge 0 0) : ℂ) else 0 := fun m _ => by
        split_ifs with hm <;> [subst hm; skip] <;> ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Complex.ofReal_sum, hZeq, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd h0_mem h)]
      push_cast; ring
    have hden_lim : Tendsto (fun M2 : ℕ => ∑ m ∈ S, (a M2 : ℂ) * genCondReg J_O1 M2 g (sharpReg 1) m)
        atTop (𝓝 (((windowNormZero flatWeight 4 0 * d + rho flatWeight 4 (cosetCharge 0 0) : ℝ) : ℂ))) := by
      rw [← hden_val]; exact tendsto_finset_sum_gen S fun m _ => hcond_lim m
    have hden_ne : ((windowNormZero flatWeight 4 0 * d + rho flatWeight 4 (cosetCharge 0 0) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < windowNormZero flatWeight 4 0 * d + rho flatWeight 4 (cosetCharge 0 0)).ne'
    have hlim := (hcond_lim 0).div hden_lim hden_ne
    have hsimp : (rho flatWeight 4 (cosetCharge 0 0) : ℂ) * ((d : ℂ) + if (0 : ℤ) = 0 then 1 else 0) /
        ((windowNormZero flatWeight 4 0 * d + rho flatWeight 4 (cosetCharge 0 0) : ℝ) : ℂ) =
        (((1 + 1 / d) * p0 / (1 + (1 / d) * p0) : ℝ) : ℂ) := by
      simp only [↓reduceIte]
      have h1 : (rho flatWeight 4 (cosetCharge 0 0) : ℂ) * ((d : ℂ) + 1) =
          (((rho flatWeight 4 (cosetCharge 0 0) * (d + 1) : ℝ) : ℂ)) := by push_cast; ring
      rw [h1, ← Complex.ofReal_div]
      congr 1; dsimp only [p0]; unfold p0Cond
      field_simp [hZpos.ne', hd.ne',
        (by positivity : windowNormZero flatWeight 4 0 * d + rho flatWeight 4 (cosetCharge 0 0) ≠ 0)]
    rwa [hsimp] at hlim
  refine ⟨⟨hQ0, hQ1, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hR : 2 * p0 / (1 + p0) = p0 := by exact_mod_cast heq
    have h1 : 2 * p0 = p0 * (1 + p0) := (div_eq_iff (by linarith)).mp hR
    nlinarith
  · rw [hD1_0]; norm_num
  · rw [hD1_pi2]; norm_num
  · have h := hReg1 0 3 (by norm_num) (by rw [hD1_0]; norm_num)
    rwa [show ((1 + 1 / (3 : ℝ)) * p0 / (1 + 1 / (3 : ℝ) * p0)) =
      (4 / 3) * p0 / (1 + (1 / 3) * p0) by ring] at h
  · have h := hReg1 (Real.pi / 2) 1 (by norm_num) (by rw [hD1_pi2]; norm_num)
    rwa [show ((1 + 1 / (1 : ℝ)) * p0 / (1 + 1 / (1 : ℝ) * p0)) =
      2 * p0 / (1 + p0) by ring] at h
  · intro heq
    have hR : (4 / 3) * p0 / (1 + (1 / 3) * p0) = 2 * p0 / (1 + p0) := by exact_mod_cast heq
    have h1 : (4 / 3) * p0 * (1 + p0) = 2 * p0 * (1 + (1 / 3) * p0) := by
      have ha : 1 + (1 / 3) * p0 ≠ 0 := by linarith
      have hb : 1 + p0 ≠ 0 := by linarith
      field_simp [ha, hb] at hR
      linarith
    nlinarith

/-! ## Section 7: Headline Provenance Records -/

/-- Headline provenance record for `Ai:2024cnp#EQ-08` (regulated expectation over sectors, `Ω → ∞` first). -/
def condWeightReg_eq08_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_184.part3_sharpReg_outer_oscillates_two_pi_div_three"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 592
    lineEnd := 595
    latexLabel := some "eq:Ocluster"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#EQ-10` (cluster-compatible sector phase). -/
def unrestrictedFactorization_eq10_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_184.condWeightUnrestricted_eq"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 609
    lineEnd := 612
    latexLabel := some "eq:ftheta"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-04", "Ai:2024cnp#ASSUMP-05"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#EQ-13` (finite-subvolume expectation with exterior removed). -/
def sourcePhaseComparison_eq13_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_184.part4_source_phase_comparison"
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
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#ASSUMP-04` (cluster decomposition and exterior cancellation). -/
def conditionalFactorization_assump04_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_184.part5_part1_of_conditional_factorization"
  kind := .assumption
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 608
    lineEnd := 608
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-03"]
  validityLimits := ["Ai:2024cnp#LIMIT-04"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#ASSUMP-05` (unit-modulus sector weight). -/
def extFactorFailureLocus_assump05_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_184.part1_fails_at_pi_pi"
  kind := .assumption
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 609
    lineEnd := 612
    latexLabel := some "eq:ftheta"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2020ptm#EQ-14` (local subvolume expectation after exterior removal). -/
def sharpCutoffClassification_eq14_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-14"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_184.part3_sharpReg_at_root_exp_classification"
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
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2020ptm#EQ-15` (fixed-sector expectation value in finite volume). -/
def fixedTotalCharge_eq15_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-15"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_184.part2_normCondFixedQ_tendsto"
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
    reasoningEffort := .xhigh
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_184
