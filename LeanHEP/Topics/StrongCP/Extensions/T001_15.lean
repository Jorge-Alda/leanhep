/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Common.Regime
import LeanHEP.Topics.StrongCP.Defs.SectorPartition
import LeanHEP.Topics.StrongCP.Extensions.SubleadingRootOfUnityRatio
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Exact Failure-Locus Classification and Subleading Limits for `ANOM-001-01` (`T001-15`)

Formalizes the complete mathematical classification of the non-vanishing phase-sum hypothesis
`hPhase : PhaseFactorizedSectorModel.phaseWindowSum θ N ≠ 0` from `T001-08` (`Ai:2022htq#EQ-03`)
and the exact subleading large-volume (`x → +∞`) limits of both the derivative ratio `A_N` and
the shifted sector ratio `B_N` across all angles `θ : ℝ` and cutoffs `N : ℕ`, generalizing
`T001-14` (`SubleadingRootOfUnityRatio.lean`) from `q = 3` to all odd `q ≥ 3`.

**Main Results (`0 sorryAx`):**
1. **Exact Failure-Locus Classification:**
   - `phaseWindowSum θ N = 0 ↔ exp (I * θ) ≠ 1 ∧ exp (I * θ) ^ (2 * N + 1) = 1`.
   - For `θ = 2π p / q` in lowest terms (`q > 0`, `Int.gcd p q = 1`):
     - `q = 1` or `Even q`: `phaseWindowSum θ N ≠ 0` for all `N : ℕ`.
     - `Odd q` and `q ≥ 3`: `phaseWindowSum θ N = 0 ↔ ∃ k : ℕ, N = q * k + (q - 1) / 2`.
   - For irrational `θ / (2π)`: `phaseWindowSum θ N ≠ 0` for all `N : ℕ`.
   - The failure angle set `{θ : ℝ | ∃ N : ℕ, phaseWindowSum θ N = 0}` is **dense in `ℝ`**.
2. **Exact Moment Identities & Non-Vanishing on the Failure Locus:**
   - On `phaseWindowSum θ N = 0`, the second moment `M_2(θ, N) = ∑_{|n| ≤ N} n^2 e^{i n θ}`
     satisfies `(w - 1) M_2 = -(w + 1) M_1` and is **strictly nonzero** (since `w ≠ -1` on
     `w^{2N+1} = 1`), with `M_1(θ, N) / M_2(θ, N) = -i tan(θ / 2) ≠ 0`.
3. **Universal Limit `1` of the Derivative Ratio `A_N`:**
   - Under `SubleadingSectorAsymptotic b` and `DerivativeSectorAsymptotic d c` (instantiated by
     the modified-Bessel derivative combination `(b (n - 1) x + b (n + 1) x) / 2` with `c = 1`),
     `A_N(θ, x) → 1` as `x → +∞` for **every** `(θ, N) ∈ ℝ × ℕ`, and the iterated limit
     `lim_{N → ∞} lim_{x → ∞} A_N(θ, x) = 1` holds for all `θ : ℝ`.
4. **Dense Non-Convergence of the Shifted Ratio `B_N`:**
   - If `phaseWindowSum θ N ≠ 0`, `B_N(θ, x) → 1`.
   - If `phaseWindowSum θ N = 0`, `B_N(θ, x) → 1 - 2 i tan(θ / 2) ≠ 1`.
   - Hence `lim_{N → ∞} lim_{x → ∞} B_N(θ, x) = 1` whenever `θ` is outside the failure locus,
     while the iterated limit **does not exist** for every odd-denominator rational `θ = 2π p / q`
     (`q ≥ 3` odd, `gcd(p, q) = 1`) — a dense set of angles in `ℝ`.
5. **Sign-Flipped Regime (`x → -∞`):**
   - `∑_{|n| ≤ N} e^{i n θ} (-1)^n = phaseWindowSum (θ + π) N`, shifting the failure locus by `π`.
-/

namespace LeanHEP.Topics.StrongCP.OddRootOfUnityClassification

open Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.SubleadingRootOfUnity

noncomputable section

/-! ### Phase Exponential Helper Lemmas -/

/-- Unit-circle phase factor `w(θ) = exp(i θ)`. -/
def phaseExp (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

lemma phaseExp_ne_zero (θ : ℝ) : phaseExp θ ≠ 0 :=
  Complex.exp_ne_zero _

lemma phaseExp_zpow (θ : ℝ) (n : ℤ) :
    phaseExp θ ^ n = Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  unfold phaseExp
  rw [← Complex.exp_intCast_mul]
  congr 1
  ring

lemma phaseExp_mul_zpow (θ : ℝ) (n : ℤ) :
    phaseExp θ * phaseExp θ ^ n = phaseExp θ ^ (n + 1) := by
  rw [← zpow_one_add₀ (phaseExp_ne_zero θ), add_comm]

lemma phaseExp_pow (θ : ℝ) (k : ℕ) :
    phaseExp θ ^ k = Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  simpa using phaseExp_zpow θ (k : ℤ)

lemma phaseWindowSum_eq_zpow (θ : ℝ) (N : ℕ) :
    PhaseFactorizedSectorModel.phaseWindowSum θ N =
      ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, phaseExp θ ^ n := by
  unfold PhaseFactorizedSectorModel.phaseWindowSum
  refine Finset.sum_congr rfl fun n _ => ?_
  exact (phaseExp_zpow θ n).symm

lemma sectorWindow_eq_symWindow (N : ℕ) :
    PhaseFactorizedSectorModel.sectorWindow N = symWindow N := rfl

lemma phaseExp_eq_one_iff (θ : ℝ) :
    phaseExp θ = 1 ↔ ∃ m : ℤ, θ = 2 * Real.pi * (m : ℝ) := by
  unfold phaseExp
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : Complex.I * (θ : ℂ) = Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := by
      push_cast
      linear_combination hm
    have h2 : (θ : ℂ) = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) :=
      mul_left_cancel₀ Complex.I_ne_zero h1
    exact Complex.ofReal_injective h2
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    ring

lemma phaseExp_pow_eq_one_iff (θ : ℝ) (k : ℕ) :
    phaseExp θ ^ k = 1 ↔ ∃ m : ℤ, (k : ℝ) * θ = 2 * Real.pi * (m : ℝ) := by
  rw [phaseExp_pow]
  have h : Complex.I * (k : ℂ) * (θ : ℂ) = Complex.I * (((k : ℝ) * θ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h]
  exact phaseExp_eq_one_iff ((k : ℝ) * θ)

/-! ### Part 1: Exact Failure-Locus Classification of `phaseWindowSum θ N = 0` -/

/-- Exact telescoping identity `(w - 1) * S_N(θ) = w^{N+1} - w^{-N} = w^{-N} (w^{2N+1} - 1)`. -/
lemma phaseWindowSum_mul_sub_one (θ : ℝ) (N : ℕ) :
    (phaseExp θ - 1) * PhaseFactorizedSectorModel.phaseWindowSum θ N =
      phaseExp θ ^ (-(N : ℤ)) * (phaseExp θ ^ (2 * N + 1) - 1) := by
  rw [phaseWindowSum_eq_zpow]
  induction N with
  | zero =>
    simp [PhaseFactorizedSectorModel.sectorWindow]
  | succ N ih =>
    have hstep : PhaseFactorizedSectorModel.sectorWindow (N + 1) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (PhaseFactorizedSectorModel.sectorWindow N)) := by
      ext n
      simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hstep, Finset.sum_insert, Finset.sum_insert]
    · rw [mul_add, mul_add, ih]
      have hw : phaseExp θ ≠ 0 := phaseExp_ne_zero θ
      have h1 : phaseExp θ ^ (-(N : ℤ)) * phaseExp θ ^ (2 * N + 1) =
          phaseExp θ ^ ((N + 1 : ℕ) : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ hw]
        congr 1
        omega
      have h2 : phaseExp θ * phaseExp θ ^ (-((N + 1 : ℕ) : ℤ)) =
          phaseExp θ ^ (-(N : ℤ)) := by
        rw [phaseExp_mul_zpow]
        congr 1
        omega
      have h3 : phaseExp θ ^ (-((N + 1 : ℕ) : ℤ)) * phaseExp θ ^ (2 * (N + 1) + 1) =
          phaseExp θ * phaseExp θ ^ ((N + 1 : ℕ) : ℤ) := by
        rw [phaseExp_mul_zpow, ← zpow_natCast, ← zpow_add₀ hw]
        congr 1
        omega
      linear_combination h1 + h2 - h3
    · simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_Icc]
      omega
    · simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_insert, Finset.mem_Icc]
      omega

/-- At `w = 1`, `phaseWindowSum θ N = 2N + 1`. -/
lemma phaseWindowSum_of_phaseExp_eq_one {θ : ℝ} (N : ℕ) (h1 : phaseExp θ = 1) :
    PhaseFactorizedSectorModel.phaseWindowSum θ N = ((2 * N + 1 : ℕ) : ℂ) := by
  rw [phaseWindowSum_eq_zpow]
  have hterm : ∀ n ∈ PhaseFactorizedSectorModel.sectorWindow N, phaseExp θ ^ n = 1 := by
    intro n _
    rw [h1, one_zpow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const]
  have hcard : (PhaseFactorizedSectorModel.sectorWindow N).card = 2 * N + 1 := by
    unfold PhaseFactorizedSectorModel.sectorWindow
    rw [Int.card_Icc]
    omega
  rw [hcard, nsmul_eq_mul, mul_one]

/-- Exact characterization of `phaseWindowSum θ N = 0` in terms of `phaseExp θ`. -/
theorem phaseWindowSum_eq_zero_iff (θ : ℝ) (N : ℕ) :
    PhaseFactorizedSectorModel.phaseWindowSum θ N = 0 ↔
      phaseExp θ ≠ 1 ∧ phaseExp θ ^ (2 * N + 1) = 1 := by
  constructor
  · intro h0
    have hne1 : phaseExp θ ≠ 1 := by
      intro h1
      rw [phaseWindowSum_of_phaseExp_eq_one N h1] at h0
      exact Nat.cast_ne_zero.mpr (by omega) h0
    have hmul := phaseWindowSum_mul_sub_one θ N
    rw [h0, mul_zero] at hmul
    have hpow_ne : phaseExp θ ^ (-(N : ℤ)) ≠ 0 := zpow_ne_zero _ (phaseExp_ne_zero θ)
    have hsub : phaseExp θ ^ (2 * N + 1) - 1 = 0 :=
      (mul_eq_zero.mp hmul.symm).resolve_left hpow_ne
    exact ⟨hne1, sub_eq_zero.mp hsub⟩
  · rintro ⟨hne1, hpow⟩
    have hmul := phaseWindowSum_mul_sub_one θ N
    rw [hpow, sub_self, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)

/-- Real-angle characterization of `phaseWindowSum θ N = 0`. -/
theorem phaseWindowSum_eq_zero_iff_real (θ : ℝ) (N : ℕ) :
    PhaseFactorizedSectorModel.phaseWindowSum θ N = 0 ↔
      (¬ ∃ m : ℤ, θ = 2 * Real.pi * (m : ℝ)) ∧
      (∃ m : ℤ, ((2 * N + 1 : ℕ) : ℝ) * θ = 2 * Real.pi * (m : ℝ)) := by
  rw [phaseWindowSum_eq_zero_iff, ne_eq, phaseExp_eq_one_iff, phaseExp_pow_eq_one_iff]

/-- Helper: for rational `θ = 2π p / q` (`q > 0`), `phaseExp θ ^ k = 1 ↔ (q : ℤ) ∣ (k : ℤ) * p`. -/
lemma phaseExp_pow_rat_eq_one_iff (p : ℤ) {q : ℕ} (hq : 0 < q) (k : ℕ) :
    phaseExp (2 * Real.pi * (p : ℝ) / (q : ℝ)) ^ k = 1 ↔ (q : ℤ) ∣ (k : ℤ) * p := by
  rw [phaseExp_pow_eq_one_iff]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : (2 * Real.pi) * (((k : ℝ) * (p : ℝ)) / (q : ℝ)) = (2 * Real.pi) * (m : ℝ) := by
      linarith [show (k : ℝ) * (2 * Real.pi * (p : ℝ) / (q : ℝ)) =
        (2 * Real.pi) * (((k : ℝ) * (p : ℝ)) / (q : ℝ)) by ring]
    have h2 : ((k : ℝ) * (p : ℝ)) / (q : ℝ) = (m : ℝ) := mul_left_cancel₀ hpi h1
    have h3 : (k : ℝ) * (p : ℝ) = (q : ℝ) * (m : ℝ) := by
      have := (div_eq_iff hqR).mp h2
      linarith
    exact_mod_cast h3
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h3 : (k : ℝ) * (p : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
    have h2 : ((k : ℝ) * (p : ℝ)) / (q : ℝ) = (m : ℝ) := (div_eq_iff hqR).mpr (by linarith)
    calc (k : ℝ) * (2 * Real.pi * (p : ℝ) / (q : ℝ))
        = (2 * Real.pi) * (((k : ℝ) * (p : ℝ)) / (q : ℝ)) := by ring
      _ = 2 * Real.pi * (m : ℝ) := by rw [h2]

/-- For `θ = 2π p / q` in lowest terms (`q > 0`, `Int.gcd p q = 1`),
`phaseWindowSum θ N = 0 ↔ q > 1 ∧ q ∣ (2 * N + 1)`. -/
theorem phaseWindowSum_rat_eq_zero_iff (p : ℤ) {q : ℕ} (hq : 0 < q)
    (hcop : Int.gcd p q = 1) (N : ℕ) :
    PhaseFactorizedSectorModel.phaseWindowSum (2 * Real.pi * (p : ℝ) / (q : ℝ)) N = 0 ↔
      1 < q ∧ q ∣ (2 * N + 1) := by
  rw [phaseWindowSum_eq_zero_iff]
  have h1 : phaseExp (2 * Real.pi * (p : ℝ) / (q : ℝ)) = 1 ↔ (q : ℤ) ∣ p := by
    simpa using phaseExp_pow_rat_eq_one_iff p hq 1
  have h2 := phaseExp_pow_rat_eq_one_iff p hq (2 * N + 1)
  have hcopZ : IsCoprime (q : ℤ) p := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    simpa [Int.gcd] using hcop
  have hdvd1 : (q : ℤ) ∣ p ↔ q = 1 := by
    constructor
    · intro hd
      have hq1 : (q : ℤ) ∣ 1 := by
        obtain ⟨u, v, huv⟩ := hcopZ
        obtain ⟨c, rfl⟩ := hd
        refine ⟨u + v * c, ?_⟩
        linarith
      have := Int.natAbs_dvd_natAbs.mpr hq1
      simp only [Int.natAbs_natCast, Int.natAbs_one, Nat.dvd_one] at this
      exact this
    · rintro rfl
      exact one_dvd p
  have hdvd2 : (q : ℤ) ∣ ((2 * N + 1 : ℕ) : ℤ) * p ↔ q ∣ (2 * N + 1) := by
    rw [← Int.ofNat_dvd]
    constructor
    · exact hcopZ.dvd_of_dvd_mul_right
    · exact fun h => dvd_mul_of_dvd_left h p
  rw [ne_eq, h1, hdvd1, h2, hdvd2]
  omega

/-- If `θ = 2π p / q` in lowest terms with `q` even, `phaseWindowSum θ N` never vanishes. -/
theorem phaseWindowSum_ne_zero_of_even_denom (p : ℤ) {q : ℕ} (hq : 0 < q)
    (hcop : Int.gcd p q = 1) (heven : Even q) (N : ℕ) :
    PhaseFactorizedSectorModel.phaseWindowSum (2 * Real.pi * (p : ℝ) / (q : ℝ)) N ≠ 0 := by
  rw [ne_eq, phaseWindowSum_rat_eq_zero_iff p hq hcop N]
  rintro ⟨_, hdvd⟩
  obtain ⟨r, rfl⟩ := heven
  obtain ⟨s, hs⟩ := hdvd
  have hev : 2 ∣ (2 * N + 1) := ⟨r * s, by linarith⟩
  omega

/-- If `θ = 2π p / q` in lowest terms with `q ≥ 3` odd, then
`phaseWindowSum θ N = 0 ↔ ∃ k : ℕ, N = q * k + (q - 1) / 2`. -/
theorem phaseWindowSum_odd_rat_eq_zero_iff (p : ℤ) {q : ℕ} (hodd : Odd q) (hq3 : 3 ≤ q)
    (hcop : Int.gcd p q = 1) (N : ℕ) :
    PhaseFactorizedSectorModel.phaseWindowSum (2 * Real.pi * (p : ℝ) / (q : ℝ)) N = 0 ↔
      ∃ k : ℕ, N = q * k + (q - 1) / 2 := by
  have hq : 0 < q := by omega
  rw [phaseWindowSum_rat_eq_zero_iff p hq hcop N]
  obtain ⟨m, rfl⟩ := hodd
  have hdiv2 : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hdiv2]
  constructor
  · rintro ⟨_, ⟨s, hs⟩⟩
    have hodd_prod : Odd ((2 * m + 1) * s) := hs ▸ (⟨N, rfl⟩ : Odd (2 * N + 1))
    have hs_odd : Odd s := (Nat.odd_mul.mp hodd_prod).2
    obtain ⟨t, rfl⟩ := hs_odd
    refine ⟨t, ?_⟩
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨by omega, ⟨2 * k + 1, ?_⟩⟩
    ring

/-- If `θ / (2π)` is irrational, `phaseWindowSum θ N` never vanishes for any `N : ℕ`. -/
theorem phaseWindowSum_ne_zero_of_irrational (θ : ℝ)
    (hirr : ∀ (p : ℤ) (q : ℕ), q ≠ 0 → θ ≠ 2 * Real.pi * (p : ℝ) / (q : ℝ)) (N : ℕ) :
    PhaseFactorizedSectorModel.phaseWindowSum θ N ≠ 0 := by
  intro h0
  rw [phaseWindowSum_eq_zero_iff_real] at h0
  obtain ⟨_, ⟨m, hm⟩⟩ := h0
  have hq : 2 * N + 1 ≠ 0 := by omega
  have hqR : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hθ : θ = 2 * Real.pi * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by
    rw [eq_div_iff hqR]
    linarith
  exact hirr m (2 * N + 1) hq hθ

/-- The set of angles `θ : ℝ` where `hPhase` (`phaseWindowSum θ N ≠ 0`) fails for some `N`
is dense in `ℝ`. -/
theorem dense_phaseWindowSum_zero_locus :
    Dense {θ : ℝ | ∃ N : ℕ, PhaseFactorizedSectorModel.phaseWindowSum θ N = 0} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * Real.pi / ε)
  let q : ℕ := 2 * (k + 1) + 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge3 : 3 ≤ q := by omega
  have hstep_lt : 4 * Real.pi / (q : ℝ) < ε := by
    have h2k : 2 * Real.pi / ε < (k : ℝ) := hk
    have hq_gt : 2 * (2 * Real.pi / ε) < (q : ℝ) := by
      have : (q : ℝ) = 2 * (k : ℝ) + 3 := by push_cast [q]; ring
      linarith
    rw [div_lt_iff₀ hq_pos]
    have hmul := mul_lt_mul_of_pos_right hq_gt hε
    have hsimp : 2 * (2 * Real.pi / ε) * ε = 4 * Real.pi := by
      field_simp [ne_of_gt hε]
      ring
    linarith
  let p0 : ℤ := ⌊(q : ℝ) * x / (2 * Real.pi)⌋
  have hp0_le : (p0 : ℝ) ≤ (q : ℝ) * x / (2 * Real.pi) := Int.floor_le _
  have hp0_gt : (q : ℝ) * x / (2 * Real.pi) < (p0 : ℝ) + 1 := Int.lt_floor_add_one _
  -- At least one of p0 or p0 + 1 is not divisible by q (since q ≥ 3)
  have hex_p : ∃ p : ℤ, (p = p0 ∨ p = p0 + 1) ∧ ¬ ((q : ℤ) ∣ p) := by
    by_cases hd : (q : ℤ) ∣ p0
    · refine ⟨p0 + 1, Or.inr rfl, ?_⟩
      intro hd1
      have hq1 : (q : ℤ) ∣ 1 := by
        simpa using dvd_sub hd1 hd
      have := Int.natAbs_dvd_natAbs.mpr hq1
      simp only [Int.natAbs_natCast, Int.natAbs_one, Nat.dvd_one] at this
      omega
    · exact ⟨p0, Or.inl rfl, hd⟩
  obtain ⟨p, hp_cases, hp_ndvd⟩ := hex_p
  let θ : ℝ := 2 * Real.pi * (p : ℝ) / (q : ℝ)
  refine ⟨θ, ?_, ?_⟩
  · -- θ ∈ Metric.ball x ε
    rw [Metric.mem_ball, Real.dist_eq]
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hdiff_bound : |(p : ℝ) - (q : ℝ) * x / (2 * Real.pi)| < 2 := by
      rw [abs_lt]
      rcases hp_cases with rfl | rfl
      · constructor <;> linarith
      · push_cast
        constructor <;> linarith
    have hrew : θ - x = (2 * Real.pi / (q : ℝ)) * ((p : ℝ) - (q : ℝ) * x / (2 * Real.pi)) := by
      dsimp only [θ]
      field_simp [ne_of_gt hq_pos, ne_of_gt hpi_pos]
    rw [hrew, abs_mul, abs_of_pos (div_pos hpi_pos hq_pos)]
    have hlt2 : (2 * Real.pi / (q : ℝ)) * |(p : ℝ) - (q : ℝ) * x / (2 * Real.pi)| <
        (2 * Real.pi / (q : ℝ)) * 2 :=
      mul_lt_mul_of_pos_left hdiff_bound (div_pos hpi_pos hq_pos)
    have h4 : (2 * Real.pi / (q : ℝ)) * 2 = 4 * Real.pi / (q : ℝ) := by ring
    linarith
  · -- ∃ N, phaseWindowSum θ N = 0
    refine ⟨k + 1, ?_⟩
    rw [phaseWindowSum_eq_zero_iff]
    constructor
    · intro h1
      have := (phaseExp_pow_rat_eq_one_iff p (by omega : 0 < q) 1).mp (by simpa using h1)
      exact hp_ndvd (by simpa using this)
    · rw [phaseExp_pow_rat_eq_one_iff p (by omega : 0 < q) (2 * (k + 1) + 1)]
      exact ⟨p, by push_cast [q]; ring⟩

/-! ### Part 2: Exact Moment Sums `M_1`, `M_2` and Non-Vanishing on the Failure Locus -/

/-- First moment sum `M_1(θ, N) = ∑_{|n| ≤ N} n e^{i n θ}`. -/
def moment1 (θ : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, (n : ℂ) * phaseExp θ ^ n

/-- Second moment sum `M_2(θ, N) = ∑_{|n| ≤ N} n^2 e^{i n θ}`. -/
def moment2 (θ : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, (n : ℂ) ^ 2 * phaseExp θ ^ n

/-- Telescoping identity for `M_1`:
`(w - 1) * M_1(θ, N) = -S_N(θ) + N w^{N+1} + (N + 1) w^{-N}`. -/
lemma moment1_mul_sub_one (θ : ℝ) (N : ℕ) :
    (phaseExp θ - 1) * moment1 θ N =
      -PhaseFactorizedSectorModel.phaseWindowSum θ N +
        (N : ℂ) * phaseExp θ ^ ((N + 1 : ℕ) : ℤ) +
        ((N + 1 : ℕ) : ℂ) * phaseExp θ ^ (-(N : ℤ)) := by
  rw [phaseWindowSum_eq_zpow]
  unfold moment1
  induction N with
  | zero =>
    simp [PhaseFactorizedSectorModel.sectorWindow]
  | succ N ih =>
    have hstep : PhaseFactorizedSectorModel.sectorWindow (N + 1) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (PhaseFactorizedSectorModel.sectorWindow N)) := by
      ext n
      simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hstep, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert]
    · rw [mul_add, mul_add, ih]
      have hpos : phaseExp θ * phaseExp θ ^ ((N + 1 : ℕ) : ℤ) =
          phaseExp θ ^ ((N + 2 : ℕ) : ℤ) := by
        rw [phaseExp_mul_zpow]
        rfl
      have hneg : phaseExp θ * phaseExp θ ^ (-((N + 1 : ℕ) : ℤ)) =
          phaseExp θ ^ (-(N : ℤ)) := by
        rw [phaseExp_mul_zpow]
        congr 1
        omega
      have hcast1 : ((-((N + 1 : ℕ) : ℤ) : ℤ) : ℂ) = -((N : ℂ) + 1) := by push_cast; ring
      have hcast2 : (((N + 1 : ℕ) : ℤ) : ℂ) = (N : ℂ) + 1 := by push_cast; ring
      have hcast3 : ((N + 1 : ℕ) : ℂ) = (N : ℂ) + 1 := by push_cast; ring
      have hcast4 : ((N + 1 + 1 : ℕ) : ℂ) = (N : ℂ) + 2 := by push_cast; ring
      have hcast5 : ((N + 1 + 1 : ℕ) : ℤ) = ((N + 2 : ℕ) : ℤ) := by omega
      rw [hcast1, hcast2, hcast3, hcast4, hcast5]
      linear_combination ((N : ℂ) + 1) * hpos - ((N : ℂ) + 1) * hneg
    · simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_Icc]; omega
    · simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_insert, Finset.mem_Icc]; omega
    · simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_Icc]; omega
    · simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_insert, Finset.mem_Icc]; omega

/-- Telescoping identity for `M_2`:
`(w - 1) * M_2(θ, N) = -2 M_1(θ, N) + S_N(θ) + N^2 w^{N+1} - (N + 1)^2 w^{-N}`. -/
lemma moment2_mul_sub_one (θ : ℝ) (N : ℕ) :
    (phaseExp θ - 1) * moment2 θ N =
      -2 * moment1 θ N + PhaseFactorizedSectorModel.phaseWindowSum θ N +
        (N : ℂ) ^ 2 * phaseExp θ ^ ((N + 1 : ℕ) : ℤ) -
        ((N + 1 : ℕ) : ℂ) ^ 2 * phaseExp θ ^ (-(N : ℤ)) := by
  rw [phaseWindowSum_eq_zpow]
  unfold moment1 moment2
  induction N with
  | zero =>
    simp [PhaseFactorizedSectorModel.sectorWindow]
  | succ N ih =>
    have hstep : PhaseFactorizedSectorModel.sectorWindow (N + 1) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (PhaseFactorizedSectorModel.sectorWindow N)) := by
      ext n
      simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hstep, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_insert]
    · rw [mul_add, mul_add, ih]
      have hpos : phaseExp θ * phaseExp θ ^ ((N + 1 : ℕ) : ℤ) =
          phaseExp θ ^ ((N + 2 : ℕ) : ℤ) := by
        rw [phaseExp_mul_zpow]
        rfl
      have hneg : phaseExp θ * phaseExp θ ^ (-((N + 1 : ℕ) : ℤ)) =
          phaseExp θ ^ (-(N : ℤ)) := by
        rw [phaseExp_mul_zpow]
        congr 1
        omega
      have hcast1 : ((-((N + 1 : ℕ) : ℤ) : ℤ) : ℂ) = -((N : ℂ) + 1) := by push_cast; ring
      have hcast2 : (((N + 1 : ℕ) : ℤ) : ℂ) = (N : ℂ) + 1 := by push_cast; ring
      have hcast3 : ((N + 1 : ℕ) : ℂ) = (N : ℂ) + 1 := by push_cast; ring
      have hcast4 : ((N + 1 + 1 : ℕ) : ℂ) = (N : ℂ) + 2 := by push_cast; ring
      have hcast5 : ((N + 1 + 1 : ℕ) : ℤ) = ((N + 2 : ℕ) : ℤ) := by omega
      rw [hcast1, hcast2, hcast3, hcast4, hcast5]
      linear_combination ((N : ℂ) + 1) ^ 2 * hpos + ((N : ℂ) + 1) ^ 2 * hneg
    · simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_Icc]; omega
    · simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_insert, Finset.mem_Icc]; omega
    · simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_Icc]; omega
    · simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_insert, Finset.mem_Icc]; omega
    · simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_Icc]; omega
    · simp only [PhaseFactorizedSectorModel.sectorWindow, Finset.mem_insert, Finset.mem_Icc]; omega

/-- On the failure locus `S_N(θ) = 0`, `w^{N+1} = w^{-N}`. -/
lemma phaseExp_zpow_succ_eq_neg {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    phaseExp θ ^ ((N + 1 : ℕ) : ℤ) = phaseExp θ ^ (-(N : ℤ)) := by
  have hpow : phaseExp θ ^ (2 * N + 1) = 1 := ((phaseWindowSum_eq_zero_iff θ N).mp h0).2
  have hw := phaseExp_ne_zero θ
  have h : phaseExp θ ^ ((N + 1 : ℕ) : ℤ) =
      phaseExp θ ^ (-(N : ℤ)) * phaseExp θ ^ (2 * N + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hw]
    congr 1
    omega
  rw [h, hpow, mul_one]

/-- On `S_N(θ) = 0`, `w + 1 ≠ 0` (equivalently `cos(θ / 2) ≠ 0`), because `(-1)^{2N+1} = -1 ≠ 1`. -/
lemma phaseExp_add_one_ne_zero_of_phaseWindowSum_eq_zero {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    phaseExp θ + 1 ≠ 0 := by
  intro hadd
  have hw : phaseExp θ = -1 := eq_neg_of_add_eq_zero_left hadd
  have hpow : phaseExp θ ^ (2 * N + 1) = 1 := ((phaseWindowSum_eq_zero_iff θ N).mp h0).2
  rw [hw, Odd.neg_one_pow ⟨N, rfl⟩] at hpow
  norm_num at hpow

/-- On `S_N(θ) = 0`, `cos(θ / 2) ≠ 0`. -/
lemma cos_half_ne_zero_of_phaseWindowSum_eq_zero {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    Real.cos (θ / 2) ≠ 0 := by
  intro hcos
  have hadd : phaseExp θ + 1 =
      2 * (Real.cos (θ / 2) : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    unfold phaseExp
    have hhalf : Complex.I * (θ : ℂ) =
        Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hhalf, Complex.exp_add]
    have hcosC : (Real.cos (θ / 2) : ℂ) =
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
          Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      congr 1
      ring_nf
    rw [hcosC]
    have hexp_inv : Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination -hexp_inv
  rw [hcos, Complex.ofReal_zero, mul_zero, zero_mul] at hadd
  exact phaseExp_add_one_ne_zero_of_phaseWindowSum_eq_zero h0 hadd

/-- On `S_N(θ) = 0`, `(w - 1) * M_1(θ, N) = (2N + 1) w^{-N}`. -/
lemma moment1_mul_sub_one_of_eq_zero {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    (phaseExp θ - 1) * moment1 θ N = ((2 * N + 1 : ℕ) : ℂ) * phaseExp θ ^ (-(N : ℤ)) := by
  rw [moment1_mul_sub_one, h0, phaseExp_zpow_succ_eq_neg h0]
  push_cast
  ring

/-- On `S_N(θ) = 0`, `M_1(θ, N) ≠ 0`. -/
lemma moment1_ne_zero_of_phaseWindowSum_eq_zero {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    moment1 θ N ≠ 0 := by
  intro hm1
  have h := moment1_mul_sub_one_of_eq_zero h0
  rw [hm1, mul_zero] at h
  have hne : ((2 * N + 1 : ℕ) : ℂ) * phaseExp θ ^ (-(N : ℤ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (zpow_ne_zero _ (phaseExp_ne_zero θ))
  exact hne h.symm

/-- On `S_N(θ) = 0`, `(w - 1) * M_2(θ, N) = -(w + 1) * M_1(θ, N)`. -/
lemma moment2_rel_moment1_of_eq_zero {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    (phaseExp θ - 1) * moment2 θ N = -(phaseExp θ + 1) * moment1 θ N := by
  have hm2 := moment2_mul_sub_one θ N
  have hm1 := moment1_mul_sub_one_of_eq_zero h0
  rw [h0, phaseExp_zpow_succ_eq_neg h0] at hm2
  push_cast at hm1 hm2
  linear_combination hm2 + hm1

/-- On the entire failure locus `S_N(θ) = 0`, the second moment `M_2(θ, N)` is strictly nonzero. -/
theorem moment2_ne_zero_of_phaseWindowSum_eq_zero {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    moment2 θ N ≠ 0 := by
  intro hm2
  have h := moment2_rel_moment1_of_eq_zero h0
  rw [hm2, mul_zero] at h
  have hne : -(phaseExp θ + 1) * moment1 θ N ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (phaseExp_add_one_ne_zero_of_phaseWindowSum_eq_zero h0))
      (moment1_ne_zero_of_phaseWindowSum_eq_zero h0)
  exact hne h.symm

/-- Trigonometric identity `(e^{iθ} - 1) / (e^{iθ} + 1) = i tan(θ / 2)` when `cos(θ / 2) ≠ 0`. -/
lemma phaseExp_sub_div_add_eq_I_tan {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    (phaseExp θ - 1) / (phaseExp θ + 1) = Complex.I * (Real.tan (θ / 2) : ℂ) := by
  let u : ℂ := Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
  let v : ℂ := Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hcosC : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have huv : u * v = 1 := by
    dsimp only [u, v]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hphase : phaseExp θ = u * u := by
    dsimp only [phaseExp, u]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsin_eq : 2 * Complex.I * (Real.sin (θ / 2) : ℂ) = u - v := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) := by ring
    have h2 : -((θ / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((θ / 2 : ℝ) : ℂ)) := by ring
    rw [h1, h2]
    change 2 * Complex.I * ((v - u) * Complex.I / 2) = u - v
    linear_combination (v - u) * Complex.I_sq
  have hcos_eq : 2 * (Real.cos (θ / 2) : ℂ) = u + v := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) := by ring
    have h2 : -((θ / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((θ / 2 : ℝ) : ℂ)) := by ring
    rw [h1, h2]
    change 2 * ((u + v) / 2) = u + v
    ring
  have hnum : phaseExp θ - 1 = 2 * Complex.I * (Real.sin (θ / 2) : ℂ) * u := by
    rw [hphase, hsin_eq]
    linear_combination huv
  have hden : phaseExp θ + 1 = 2 * (Real.cos (θ / 2) : ℂ) * u := by
    rw [hphase, hcos_eq]
    linear_combination -huv
  rw [hnum, hden, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  have h2u : (2 : ℂ) * u ≠ 0 := mul_ne_zero (by norm_num) hu_ne
  calc (2 * Complex.I * (Real.sin (θ / 2) : ℂ) * u) / (2 * (Real.cos (θ / 2) : ℂ) * u)
      = ((Complex.I * (Real.sin (θ / 2) : ℂ)) * (2 * u)) /
          ((Real.cos (θ / 2) : ℂ) * (2 * u)) := by ring
    _ = (Complex.I * (Real.sin (θ / 2) : ℂ)) / (Real.cos (θ / 2) : ℂ) :=
        mul_div_mul_right _ _ h2u
    _ = Complex.I * ((Real.sin (θ / 2) : ℂ) / (Real.cos (θ / 2) : ℂ)) := by ring

/-- Exact universal ratio `M_1(θ, N) / M_2(θ, N) = -i tan(θ / 2)` on the failure locus `S_N(θ) = 0`. -/
theorem moment1_div_moment2_eq_neg_I_tan {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    moment1 θ N / moment2 θ N = -Complex.I * (Real.tan (θ / 2) : ℂ) := by
  have hrel := moment2_rel_moment1_of_eq_zero h0
  have hm2 : moment2 θ N ≠ 0 := moment2_ne_zero_of_phaseWindowSum_eq_zero h0
  have hadd : phaseExp θ + 1 ≠ 0 := phaseExp_add_one_ne_zero_of_phaseWindowSum_eq_zero h0
  have hcos : Real.cos (θ / 2) ≠ 0 := cos_half_ne_zero_of_phaseWindowSum_eq_zero h0
  have hrat : moment1 θ N / moment2 θ N = -((phaseExp θ - 1) / (phaseExp θ + 1)) := by
    field_simp [hm2, hadd]
    linear_combination hrel
  rw [hrat, phaseExp_sub_div_add_eq_I_tan hcos]
  ring

/-- On `S_N(θ) = 0`, `1 - 2i tan(θ / 2) ≠ 1`. -/
lemma one_sub_two_I_tan_ne_one {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    (1 : ℂ) - 2 * Complex.I * (Real.tan (θ / 2) : ℂ) ≠ 1 := by
  intro heq
  have htan0 : (Real.tan (θ / 2) : ℂ) = 0 := by
    have h1 : 2 * Complex.I * (Real.tan (θ / 2) : ℂ) = 0 := by linear_combination -heq
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hcos := cos_half_ne_zero_of_phaseWindowSum_eq_zero h0
  have hdiv := phaseExp_sub_div_add_eq_I_tan hcos
  rw [htan0, mul_zero] at hdiv
  have hadd := phaseExp_add_one_ne_zero_of_phaseWindowSum_eq_zero h0
  have hsub : phaseExp θ - 1 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hadd
  exact ((phaseWindowSum_eq_zero_iff θ N).mp h0).1 (sub_eq_zero.mp hsub)

/-! ### Part 3: Universal Limit `1` of the Derivative Ratio `A_N` -/

/-- Explicit leading and subleading `O(1/x)` asymptotic hypotheses for derivative-type
sector weights `d : ℤ → ℝ → ℂ` with constant shift `c : ℂ`
(e.g. `I'_n(x) / I_0(x) = 1 - (n^2 + 1) / (2x) + o(1/x)` has `c = 1`). -/
structure DerivativeSectorAsymptotic (d : ℤ → ℝ → ℂ) (c : ℂ) : Prop where
  tendsto_one : ∀ n : ℤ, Tendsto (fun x => d n x) atTop (𝓝 (1 : ℂ))
  subleading_quad_shift : ∀ n : ℤ,
    Tendsto (fun x : ℝ => (x : ℂ) * (d n x - 1)) atTop (𝓝 (-((n : ℂ) ^ 2 + c) / 2))

/-- Modified-Bessel derivative weight `(b(n - 1, x) + b(n + 1, x)) / 2`, abstracting
`I'_n(x) / I_0(x) = (I_{n-1}(x) + I_{n+1}(x)) / (2 I_0(x))`. -/
def besselDerivWeight (b : ℤ → ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  (b (n - 1) x + b (n + 1) x) / 2

/-- Whenever `b` satisfies `SubleadingSectorAsymptotic`, `besselDerivWeight b` satisfies
`DerivativeSectorAsymptotic` with `c = 1`. -/
lemma besselDerivWeight_asymptotic {b : ℤ → ℝ → ℂ} (hb : SubleadingSectorAsymptotic b) :
    DerivativeSectorAsymptotic (besselDerivWeight b) 1 where
  tendsto_one n := by
    unfold besselDerivWeight
    have h := (hb.tendsto_one (n - 1)).add (hb.tendsto_one (n + 1))
    simpa [add_halves] using h.div_const (2 : ℂ)
  subleading_quad_shift n := by
    have heq : ∀ x : ℝ, (x : ℂ) * (besselDerivWeight b n x - 1) =
        ((x : ℂ) * (b (n - 1) x - 1) + (x : ℂ) * (b (n + 1) x - 1)) / 2 := by
      intro x
      unfold besselDerivWeight
      ring
    simp_rw [heq]
    have h := ((hb.subleading_quad (n - 1)).add (hb.subleading_quad (n + 1))).div_const (2 : ℂ)
    have hval : (-(((n - 1 : ℤ) : ℂ) ^ 2) / 2 + -(((n + 1 : ℤ) : ℂ) ^ 2) / 2) / 2 =
        -((n : ℂ) ^ 2 + 1) / 2 := by
      push_cast
      ring
    rwa [hval] at h

/-- Phase-weighted denominator `∑_{|n| ≤ N} e^{i n θ} b(n, x)`. -/
def phaseWeightedDen (b : ℤ → ℝ → ℂ) (θ : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, phaseExp θ ^ n * b n x

/-- Phase-weighted derivative numerator `∑_{|n| ≤ N} e^{i n θ} d(n, x)`. -/
def derivativeNum (d : ℤ → ℝ → ℂ) (θ : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, phaseExp θ ^ n * d n x

/-- Derivative ratio `A_N(θ, x) = (∑_{|n| ≤ N} e^{i n θ} d(n, x)) / (∑_{|n| ≤ N} e^{i n θ} b(n, x))`. -/
def derivativeRatio (d b : ℤ → ℝ → ℂ) (θ : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  derivativeNum d θ N x / phaseWeightedDen b θ N x

lemma phaseWeightedDen_tendsto_phaseWindowSum {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) (θ : ℝ) (N : ℕ) :
    Tendsto (fun x => phaseWeightedDen b θ N x) atTop
      (𝓝 (PhaseFactorizedSectorModel.phaseWindowSum θ N)) := by
  rw [phaseWindowSum_eq_zpow]
  unfold phaseWeightedDen
  refine tendsto_finsetSum _ fun n _ => ?_
  simpa only [mul_one] using (hb.tendsto_one n).const_mul (phaseExp θ ^ n)

lemma derivativeNum_tendsto_phaseWindowSum {d : ℤ → ℝ → ℂ} {c : ℂ}
    (hd : DerivativeSectorAsymptotic d c) (θ : ℝ) (N : ℕ) :
    Tendsto (fun x => derivativeNum d θ N x) atTop
      (𝓝 (PhaseFactorizedSectorModel.phaseWindowSum θ N)) := by
  rw [phaseWindowSum_eq_zpow]
  unfold derivativeNum
  refine tendsto_finsetSum _ fun n _ => ?_
  simpa only [mul_one] using (hd.tendsto_one n).const_mul (phaseExp θ ^ n)

lemma mul_phaseWeightedDen_tendsto_subDen {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    Tendsto (fun x : ℝ => (x : ℂ) * phaseWeightedDen b θ N x) atTop
      (𝓝 (-(1 / 2 : ℂ) * moment2 θ N)) := by
  have hphase : ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, phaseExp θ ^ n = 0 := by
    rwa [← phaseWindowSum_eq_zpow]
  have heq : ∀ x : ℝ, (x : ℂ) * phaseWeightedDen b θ N x =
      ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N,
        phaseExp θ ^ n * ((x : ℂ) * (b n x - 1)) := by
    intro x
    unfold phaseWeightedDen
    have hsub : ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, phaseExp θ ^ n * (b n x - 1) =
        ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, phaseExp θ ^ n * b n x := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hphase, sub_zero]
    rw [← hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  simp_rw [heq]
  have hlim : -(1 / 2 : ℂ) * moment2 θ N =
      ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N,
        phaseExp θ ^ n * (-((n : ℂ) ^ 2) / 2) := by
    unfold moment2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hlim]
  refine tendsto_finsetSum _ fun n _ => ?_
  exact (hb.subleading_quad n).const_mul (phaseExp θ ^ n)

lemma mul_derivativeNum_tendsto_subDen {d : ℤ → ℝ → ℂ} {c : ℂ}
    (hd : DerivativeSectorAsymptotic d c) {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    Tendsto (fun x : ℝ => (x : ℂ) * derivativeNum d θ N x) atTop
      (𝓝 (-(1 / 2 : ℂ) * moment2 θ N)) := by
  have hphase : ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, phaseExp θ ^ n = 0 := by
    rwa [← phaseWindowSum_eq_zpow]
  have heq : ∀ x : ℝ, (x : ℂ) * derivativeNum d θ N x =
      ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N,
        phaseExp θ ^ n * ((x : ℂ) * (d n x - 1)) := by
    intro x
    unfold derivativeNum
    have hsub : ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, phaseExp θ ^ n * (d n x - 1) =
        ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, phaseExp θ ^ n * d n x := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hphase, sub_zero]
    rw [← hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  simp_rw [heq]
  have hlim : -(1 / 2 : ℂ) * moment2 θ N =
      ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N,
        phaseExp θ ^ n * (-((n : ℂ) ^ 2 + c) / 2) := by
    have hsplit : ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N,
        phaseExp θ ^ n * (-((n : ℂ) ^ 2 + c) / 2) =
        -(1 / 2 : ℂ) * moment2 θ N - (c / 2) *
          ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, phaseExp θ ^ n := by
      unfold moment2
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hsplit, hphase, mul_zero, sub_zero]
  rw [hlim]
  refine tendsto_finsetSum _ fun n _ => ?_
  exact (hd.subleading_quad_shift n).const_mul (phaseExp θ ^ n)

/-- The denominator `phaseWeightedDen b θ N x` is eventually nonzero for EVERY `(θ, N) ∈ ℝ × ℕ`:
by the leading sum when `phaseWindowSum θ N ≠ 0`, and by `-(1/2) M_2(θ, N) ≠ 0` on the failure locus. -/
theorem phaseWeightedDen_eventually_ne_zero {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) (θ : ℝ) (N : ℕ) :
    ∀ᶠ x in atTop, phaseWeightedDen b θ N x ≠ 0 := by
  by_cases h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0
  · have hx := mul_phaseWeightedDen_tendsto_subDen hb h0
    have hne : -(1 / 2 : ℂ) * moment2 θ N ≠ 0 :=
      mul_ne_zero (by norm_num) (moment2_ne_zero_of_phaseWindowSum_eq_zero h0)
    filter_upwards [hx.eventually_ne hne] with x hxne
    exact right_ne_zero_of_mul hxne
  · exact (phaseWeightedDen_tendsto_phaseWindowSum hb θ N).eventually_ne h0

/-- **Universal Derivative-Ratio Limit:** For EVERY angle `θ : ℝ` and EVERY cutoff `N : ℕ`
(including on the entire failure locus `phaseWindowSum θ N = 0`), `A_N(θ, x) → 1` as `x → +∞`. -/
theorem derivativeRatio_tendsto_one {d b : ℤ → ℝ → ℂ} {c : ℂ}
    (hd : DerivativeSectorAsymptotic d c) (hb : SubleadingSectorAsymptotic b)
    (θ : ℝ) (N : ℕ) :
    Tendsto (fun x => derivativeRatio d b θ N x) atTop (𝓝 (1 : ℂ)) := by
  by_cases h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0
  · have hxNum := mul_derivativeNum_tendsto_subDen hd h0
    have hxDen := mul_phaseWeightedDen_tendsto_subDen hb h0
    have hne : -(1 / 2 : ℂ) * moment2 θ N ≠ 0 :=
      mul_ne_zero (by norm_num) (moment2_ne_zero_of_phaseWindowSum_eq_zero h0)
    have hdiv := hxNum.div hxDen hne
    rw [div_self hne] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_div_mul_left (derivativeNum d θ N x) (phaseWeightedDen b θ N x)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))
  · have hNum := derivativeNum_tendsto_phaseWindowSum hd θ N
    have hDen := phaseWeightedDen_tendsto_phaseWindowSum hb θ N
    have hdiv := hNum.div hDen h0
    rw [div_self h0] at hdiv
    exact hdiv

/-- **Universal Iterated Limit for `A_N`:** For every `θ : ℝ`,
`lim_{N → ∞} lim_{x → ∞} derivativeRatio d b θ N x = 1`. -/
theorem derivativeRatio_iteratedLimit_one {d b : ℤ → ℝ → ℂ} {c : ℂ}
    (hd : DerivativeSectorAsymptotic d c) (hb : SubleadingSectorAsymptotic b) (θ : ℝ) :
    IteratedLimit (derivativeRatio d b θ) atTop atTop (1 : ℂ) :=
  ⟨fun _ => 1, Eventually.of_forall fun N => derivativeRatio_tendsto_one hd hb θ N,
    tendsto_const_nhds⟩

/-- Specialization to the modified-Bessel derivative ratio `(b(n-1, x) + b(n+1, x)) / 2`. -/
theorem besselDerivRatio_iteratedLimit_one {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) (θ : ℝ) :
    IteratedLimit (derivativeRatio (besselDerivWeight b) b θ) atTop atTop (1 : ℂ) :=
  derivativeRatio_iteratedLimit_one (besselDerivWeight_asymptotic hb) hb θ

/-! ### Part 4: Exact Limit `1 - 2i tan(θ/2)` and Dense Non-Convergence of the Shifted Ratio `B_N` -/

/-- Shifted sector ratio `B_N(θ, x) = (∑_{|n| ≤ N} e^{i n θ} b(n+1, x)) / (∑_{|n| ≤ N} e^{i n θ} b(n, x))`,
coinciding with `SubleadingRootOfUnity.shiftedRatio b (phaseExp θ) N x`. -/
def shiftedPhaseRatio (b : ℤ → ℝ → ℂ) (θ : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  shiftedRatio b (phaseExp θ) N x

lemma mul_shiftedNum_tendsto_subNum_general {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    Tendsto (fun x : ℝ => (x : ℂ) * shiftedNum b (phaseExp θ) N x) atTop
      (𝓝 (-(1 / 2 : ℂ) * moment2 θ N - moment1 θ N)) := by
  have hphase : ∑ n ∈ symWindow N, phaseExp θ ^ n = 0 := by
    rwa [← sectorWindow_eq_symWindow, ← phaseWindowSum_eq_zpow]
  have heq : ∀ x : ℝ, (x : ℂ) * shiftedNum b (phaseExp θ) N x =
      ∑ n ∈ symWindow N, phaseExp θ ^ n * ((x : ℂ) * (b (n + 1) x - 1)) := by
    intro x
    unfold shiftedNum
    have hsub : ∑ n ∈ symWindow N, phaseExp θ ^ n * (b (n + 1) x - 1) =
        ∑ n ∈ symWindow N, phaseExp θ ^ n * b (n + 1) x := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hphase, sub_zero]
    rw [← hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  simp_rw [heq]
  have hlim : -(1 / 2 : ℂ) * moment2 θ N - moment1 θ N =
      ∑ n ∈ symWindow N, phaseExp θ ^ n * (-(((n + 1 : ℤ) : ℂ) ^ 2) / 2) := by
    have hsplit : ∑ n ∈ symWindow N, phaseExp θ ^ n * (-(((n + 1 : ℤ) : ℂ) ^ 2) / 2) =
        -(1 / 2 : ℂ) * moment2 θ N - moment1 θ N -
          (1 / 2 : ℂ) * ∑ n ∈ symWindow N, phaseExp θ ^ n := by
      unfold moment1 moment2
      rw [sectorWindow_eq_symWindow, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast
      ring
    rw [hsplit, hphase, mul_zero, sub_zero]
  rw [hlim]
  refine tendsto_finsetSum _ fun n _ => ?_
  exact (hb.subleading_quad (n + 1)).const_mul (phaseExp θ ^ n)

/-- Off the failure locus (`phaseWindowSum θ N ≠ 0`), `B_N(θ, x) → 1` as `x → +∞`. -/
theorem shiftedPhaseRatio_tendsto_one_of_ne_zero {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) {θ : ℝ} {N : ℕ}
    (hne : PhaseFactorizedSectorModel.phaseWindowSum θ N ≠ 0) :
    Tendsto (fun x => shiftedPhaseRatio b θ N x) atTop (𝓝 (1 : ℂ)) := by
  have hNum : Tendsto (fun x => shiftedNum b (phaseExp θ) N x) atTop
      (𝓝 (PhaseFactorizedSectorModel.phaseWindowSum θ N)) := by
    rw [phaseWindowSum_eq_zpow]
    unfold shiftedNum
    refine tendsto_finsetSum _ fun n _ => ?_
    simpa only [mul_one] using (hb.tendsto_one (n + 1)).const_mul (phaseExp θ ^ n)
  have hDen : Tendsto (fun x => shiftedDen b (phaseExp θ) N x) atTop
      (𝓝 (PhaseFactorizedSectorModel.phaseWindowSum θ N)) :=
    phaseWeightedDen_tendsto_phaseWindowSum hb θ N
  have hdiv := hNum.div hDen hne
  rw [div_self hne] at hdiv
  exact hdiv

/-- On the failure locus (`phaseWindowSum θ N = 0`), `B_N(θ, x) → 1 - 2i tan(θ / 2) ≠ 1`. -/
theorem shiftedPhaseRatio_tendsto_of_eq_zero {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) {θ : ℝ} {N : ℕ}
    (h0 : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0) :
    Tendsto (fun x => shiftedPhaseRatio b θ N x) atTop
      (𝓝 ((1 : ℂ) - 2 * Complex.I * (Real.tan (θ / 2) : ℂ))) := by
  have hxNum := mul_shiftedNum_tendsto_subNum_general hb h0
  have hxDen : Tendsto (fun x : ℝ => (x : ℂ) * shiftedDen b (phaseExp θ) N x) atTop
      (𝓝 (-(1 / 2 : ℂ) * moment2 θ N)) :=
    mul_phaseWeightedDen_tendsto_subDen hb h0
  have hm2 : moment2 θ N ≠ 0 := moment2_ne_zero_of_phaseWindowSum_eq_zero h0
  have hden_ne : -(1 / 2 : ℂ) * moment2 θ N ≠ 0 := mul_ne_zero (by norm_num) hm2
  have hdiv := hxNum.div hxDen hden_ne
  have hval : (-(1 / 2 : ℂ) * moment2 θ N - moment1 θ N) / (-(1 / 2 : ℂ) * moment2 θ N) =
      (1 : ℂ) - 2 * Complex.I * (Real.tan (θ / 2) : ℂ) := by
    have hrat := moment1_div_moment2_eq_neg_I_tan h0
    have h1 : (-(1 / 2 : ℂ) * moment2 θ N - moment1 θ N) / (-(1 / 2 : ℂ) * moment2 θ N) =
        1 + 2 * (moment1 θ N / moment2 θ N) := by
      field_simp [hm2]
      ring
    rw [h1, hrat]
    ring
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact mul_div_mul_left (shiftedNum b (phaseExp θ) N x) (shiftedDen b (phaseExp θ) N x)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))

/-- If `θ` is outside the failure locus (`∀ N, phaseWindowSum θ N ≠ 0`), then
`lim_{N → ∞} lim_{x → ∞} B_N(θ, x) = 1`. -/
theorem shiftedPhaseRatio_iteratedLimit_of_not_failure {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) {θ : ℝ}
    (hnever : ∀ N : ℕ, PhaseFactorizedSectorModel.phaseWindowSum θ N ≠ 0) :
    IteratedLimit (shiftedPhaseRatio b θ) atTop atTop (1 : ℂ) :=
  ⟨fun _ => 1,
    Eventually.of_forall fun N => shiftedPhaseRatio_tendsto_one_of_ne_zero hb (hnever N),
    tendsto_const_nhds⟩

/-- **General Odd-Root-of-Unity Non-Convergence Theorem (generalizing `T001-14` from `q = 3`
to all odd `q ≥ 3`):** For every `θ = 2π p / q` in lowest terms with `q ≥ 3` odd, the
fixed-cutoff limit sequence oscillates between `1` (along `N = q * k`) and
`1 - 2i tan(θ / 2) ≠ 1` (along `N = q * k + (q - 1) / 2`), so no outer limit `N → ∞` exists. -/
theorem shiftedPhaseRatio_no_iteratedLimit_of_odd_rat {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) (p : ℤ) {q : ℕ} (hodd : Odd q) (hq3 : 3 ≤ q)
    (hcop : Int.gcd p q = 1) :
    ¬ ∃ L : ℂ, IteratedLimit (shiftedPhaseRatio b (2 * Real.pi * (p : ℝ) / (q : ℝ)))
      atTop atTop L := by
  let θ : ℝ := 2 * Real.pi * (p : ℝ) / (q : ℝ)
  rintro ⟨L, g, hg, hlim⟩
  have hq_pos : 0 < q := by omega
  have hsub0_tendsto : Tendsto (fun k : ℕ => q * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => ⟨m, fun k hk => by
      have := Nat.le_mul_of_pos_left k hq_pos
      omega⟩
  have hsub1_tendsto : Tendsto (fun k : ℕ => q * k + (q - 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => ⟨m, fun k hk => by
      have := Nat.le_mul_of_pos_left k hq_pos
      omega⟩
  have hfail : ∀ k : ℕ,
      PhaseFactorizedSectorModel.phaseWindowSum θ (q * k + (q - 1) / 2) = 0 := fun k =>
    (phaseWindowSum_odd_rat_eq_zero_iff p hodd hq3 hcop _).mpr ⟨k, rfl⟩
  have hgood : ∀ k : ℕ,
      PhaseFactorizedSectorModel.phaseWindowSum θ (q * k) ≠ 0 := by
    intro k h0
    rw [phaseWindowSum_rat_eq_zero_iff p hq_pos hcop] at h0
    obtain ⟨_, hdvd⟩ := h0
    have hq1 : q ∣ 1 := by
      have hmul : q ∣ 2 * (q * k) := ⟨2 * k, by ring⟩
      have := (Nat.dvd_add_right hmul).mp hdvd
      exact this
    have := Nat.le_of_dvd (by omega) hq1
    omega
  have hg0 : ∀ᶠ k in atTop, g (q * k) = 1 := by
    filter_upwards [hsub0_tendsto.eventually hg] with k hk
    exact tendsto_nhds_unique hk (shiftedPhaseRatio_tendsto_one_of_ne_zero hb (hgood k))
  have hg1 : ∀ᶠ k in atTop,
      g (q * k + (q - 1) / 2) = (1 : ℂ) - 2 * Complex.I * (Real.tan (θ / 2) : ℂ) := by
    filter_upwards [hsub1_tendsto.eventually hg] with k hk
    exact tendsto_nhds_unique hk (shiftedPhaseRatio_tendsto_of_eq_zero hb (hfail k))
  have hL0 : L = 1 := by
    have hcomp := hlim.comp hsub0_tendsto
    have hconst : Tendsto (fun k : ℕ => g (q * k)) atTop (𝓝 (1 : ℂ)) :=
      tendsto_const_nhds.congr' (hg0.mono fun _ h => h.symm)
    exact tendsto_nhds_unique hcomp hconst
  have hL1 : L = (1 : ℂ) - 2 * Complex.I * (Real.tan (θ / 2) : ℂ) := by
    have hcomp := hlim.comp hsub1_tendsto
    have hconst : Tendsto (fun k : ℕ => g (q * k + (q - 1) / 2)) atTop
        (𝓝 ((1 : ℂ) - 2 * Complex.I * (Real.tan (θ / 2) : ℂ))) :=
      tendsto_const_nhds.congr' (hg1.mono fun _ h => h.symm)
    exact tendsto_nhds_unique hcomp hconst
  exact one_sub_two_I_tan_ne_one (hfail 0) (hL1.symm.trans hL0)

/-- **Dense Non-Convergence of `B_N`:** Under `SubleadingSectorAsymptotic b`, the set of angles
`θ : ℝ` at which the iterated limit `lim_{N → ∞} lim_{x → ∞} B_N(θ, x)` fails to exist is dense
in `ℝ`. -/
theorem dense_shiftedPhaseRatio_nonconvergence {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) :
    Dense {θ : ℝ | ¬ ∃ L : ℂ, IteratedLimit (shiftedPhaseRatio b θ) atTop atTop L} := by
  refine dense_phaseWindowSum_zero_locus.mono ?_
  rintro θ ⟨N, h0⟩
  have hreal := (phaseWindowSum_eq_zero_iff_real θ N).mp h0
  obtain ⟨hne2pi, ⟨m, hm⟩⟩ := hreal
  -- Reduce m / (2N + 1) to lowest terms p / q
  let d : ℕ := Int.gcd m ((2 * N + 1 : ℕ) : ℤ)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h => by
    have h0' : ((2 * N + 1 : ℕ) : ℤ) = 0 := (Int.gcd_eq_zero_iff.mp h).2
    have : 2 * N + 1 = 0 := Int.ofNat_eq_zero.mp h0'
    omega
  let p : ℤ := m / (d : ℤ)
  let q : ℕ := (2 * N + 1) / d
  have hd_dvd_m : (d : ℤ) ∣ m := Int.gcd_dvd_left m ((2 * N + 1 : ℕ) : ℤ)
  have hd_dvd_den : d ∣ (2 * N + 1) :=
    Int.ofNat_dvd.mp (Int.gcd_dvd_right m ((2 * N + 1 : ℕ) : ℤ))
  have hq_odd : Odd q := by
    have h2N1 : 2 * N + 1 = d * q := (Nat.mul_div_cancel' hd_dvd_den).symm
    have hodd_prod : Odd (d * q) := h2N1 ▸ ⟨N, by ring⟩
    exact (Nat.odd_mul.mp hodd_prod).2
  have hcop : Int.gcd p q = 1 := by
    have h1 : m = p * (d : ℤ) := (Int.ediv_mul_cancel hd_dvd_m).symm
    have h2 : ((2 * N + 1 : ℕ) : ℤ) = (q : ℤ) * (d : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hd_dvd_den).symm
    have hgcd : Int.gcd (p * (d : ℤ)) ((q : ℤ) * (d : ℤ)) = Int.gcd p q * d := by
      simp [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_right]
    have hd_eq : Int.gcd p q * d = d := by
      rw [← hgcd, ← h1, ← h2]
    exact Nat.eq_of_mul_eq_mul_right hd_pos (by simpa using hd_eq)
  have hθ_eq : θ = 2 * Real.pi * (p : ℝ) / (q : ℝ) := by
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_den) hd_pos
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos)
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    have h1R : (m : ℝ) = (p : ℝ) * (d : ℝ) := by
      exact_mod_cast (Int.ediv_mul_cancel hd_dvd_m).symm
    have h2R : ((2 * N + 1 : ℕ) : ℝ) = (q : ℝ) * (d : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hd_dvd_den).symm
    rw [eq_div_iff hqR]
    have hm' : (q : ℝ) * (d : ℝ) * θ = 2 * Real.pi * ((p : ℝ) * (d : ℝ)) := by
      rw [← h2R, ← h1R]
      exact hm
    have hm'' : (θ * (q : ℝ)) * (d : ℝ) = (2 * Real.pi * (p : ℝ)) * (d : ℝ) := by linarith
    exact mul_right_cancel₀ hdR hm''
  have hq3 : 3 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by
      obtain ⟨r, hr⟩ := hq_odd
      omega
    rw [hq1] at hθ_eq
    simp only [Nat.cast_one, div_one] at hθ_eq
    exact hne2pi ⟨p, hθ_eq⟩
  rw [hθ_eq]
  exact shiftedPhaseRatio_no_iteratedLimit_of_odd_rat hb p hq_odd hq3 hcop

/-! ### Part 5: Sign-Flipped Regime (`x → -∞`, `I_n(x) / I_0(x) → (-1)^n`) -/

/-- Sign-flipped phase sum `∑_{|n| ≤ N} e^{i n θ} (-1)^n`, arising when
`I_n(x) / I_0(x) → (-1)^n` as `x → -∞`. -/
def signFlippedPhaseWindowSum (θ : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N,
    Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (-1 : ℂ) ^ n

/-- Exact shift identity: flipping the sign of `b(n, x) → (-1)^n` shifts `θ ↦ θ + π`. -/
theorem signFlippedPhaseWindowSum_eq_shift (θ : ℝ) (N : ℕ) :
    signFlippedPhaseWindowSum θ N =
      PhaseFactorizedSectorModel.phaseWindowSum (θ + Real.pi) N := by
  unfold signFlippedPhaseWindowSum PhaseFactorizedSectorModel.phaseWindowSum
  refine Finset.sum_congr rfl fun n _ => ?_
  have hneg1 : (-1 : ℂ) ^ n = Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ)) := by
    have hpi : (-1 : ℂ) = Complex.exp (Complex.I * (Real.pi : ℂ)) := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    rw [hpi, ← Complex.exp_intCast_mul]
    congr 1
    ring
  rw [hneg1, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Characterization of the sign-flipped failure locus via `θ + π`. -/
theorem signFlippedPhaseWindowSum_eq_zero_iff (θ : ℝ) (N : ℕ) :
    signFlippedPhaseWindowSum θ N = 0 ↔
      phaseExp (θ + Real.pi) ≠ 1 ∧ phaseExp (θ + Real.pi) ^ (2 * N + 1) = 1 := by
  rw [signFlippedPhaseWindowSum_eq_shift, phaseWindowSum_eq_zero_iff]

/-! ### Part 6: Non-Vacuity Witness on `toyBesselModel` & Provenance -/

/-- Non-vacuity corollary: on `toyBesselModel`, the derivative ratio converges to `1` for all `θ`. -/
theorem toyBesselModel_derivativeRatio_iteratedLimit_one (θ : ℝ) :
    IteratedLimit (derivativeRatio (besselDerivWeight toyBesselModel) toyBesselModel θ)
      atTop atTop (1 : ℂ) :=
  besselDerivRatio_iteratedLimit_one toyBesselModel_asymptotic θ

/-- Non-vacuity corollary: on `toyBesselModel`, the shifted ratio fails to converge on a dense
set of angles `θ : ℝ`. -/
theorem toyBesselModel_dense_shifted_nonconvergence :
    Dense {θ : ℝ | ¬ ∃ L : ℂ, IteratedLimit (shiftedPhaseRatio toyBesselModel θ) atTop atTop L} :=
  dense_shiftedPhaseRatio_nonconvergence toyBesselModel_asymptotic

def t001_15_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.OddRootOfUnityClassification.dense_shiftedPhaseRatio_nonconvergence"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 151
    lineEnd := 159
    latexLabel := some "eq:finalcorrelators"
  }
  assumptions := ["Ai:2022htq#ASSUMP-01", "Ai:2022htq#ASSUMP-02"]
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .medium
  }

end

end LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
