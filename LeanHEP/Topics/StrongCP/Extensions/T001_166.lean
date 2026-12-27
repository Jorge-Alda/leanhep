/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compact-rotor large-T transfer model: boundary data, winding sectors, and effective vertex phase

Formalizes the three checks of `T001-166` in a self-contained compact-rotor Villain transfer-operator
and instanton-weight model on `S¹ = ℝ / (2 π ℤ)` (matching to QCD stays outside), linked to
`Ai:2022htq#CLAIM-01` (`CP_proceedings_arxiv.tex:L113`), `Ai:2022htq#EQ-07`
(`CP_proceedings_arxiv.tex:L168-L171`), and `Ai:2022htq#CLAIM-02`
(`CP_proceedings_arxiv.tex:L172`):

1. **Large-`T` amplitudes for periodic, open, and fixed boundary data (including vanishing overlaps):**
   - For coupling `β > 0` and angle `γ : ℝ`, defines the Villain transfer eigenvalues
     `rotorEig β γ n = (1 / √(2 π β)) exp(-(1 / (2 β)) (n - γ / (2 π))²)`, the periodic trace
     `ZPer β γ T`, the open-boundary amplitude `ZOpen β γ c T = ∑' n, c n * (rotorEig β γ n)^T`
     (with summable overlap products `c : ℤ → ℂ`), and the fixed-boundary kernel
     `ZFix β γ Δ T = ∑' n, (rotorEig β γ n)^T * exp(i n Δ)` (`Δ = φ' - φ`).
   - **Non-degenerate regime (`γ ∈ (-π, π)`, `β > 0`):** proves `ZPer β γ T / (rotorEig β γ 0)^T → 1`
     (`tendsto_ZPer_div_eig0`), `ZFix β γ Δ T / (rotorEig β γ 0)^T → 1` for every `Δ : ℝ`
     (`tendsto_ZFix_div_eig0`), and `ZOpen β γ c T / (rotorEig β γ 0)^T → c 0` for summable `c`
     (`tendsto_ZOpen_div_eig0`). When the ground overlap vanishes (`c 0 = 0`) and `0 < γ < π`,
     the limit at the next scale is `ZOpen β γ c T / (rotorEig β γ 1)^T → c 1`
     (`tendsto_ZOpen_subleading_of_vanishing_ground`). Mode `1` gives the leading term when
     `c 1 ≠ 0`. Its eigenvalue satisfies `rotorEig β γ 1 < rotorEig β γ 0`
     (`rotorEig_one_lt_zero_of_lt_pi`). At `γ = 0`, any
     antisymmetric overlap (`c (-n) = -c n`) gives `ZOpen β 0 c T = 0` identically for `β > 0, T ≥ 1`
     (`ZOpen_eq_zero_of_antisym_at_zero`; the Lean signature omits `β > 0, T ≥ 1` because degenerate
     inputs also evaluate to `0` by pairwise cancellation / Lean's totalized `tsum` defaults).
   - **Degenerate half-integer regime (`γ = π`, `β > 0`):** the ground pair `{0, 1}` is doubly
     degenerate (`rotorEig β π 1 = rotorEig β π 0`). Proves `ZPer β π T / (rotorEig β π 0)^T → 2`
     (`tendsto_ZPer_div_eig0_pi`), `ZOpen β π c T / (rotorEig β π 0)^T → c 0 + c 1` for summable `c`
     (`tendsto_ZOpen_div_eig0_pi`), and `ZFix β π Δ T / (rotorEig β π 0)^T → 1 + exp(i Δ)`
     (`tendsto_ZFix_div_eig0_pi`). When `c 0 + c 1 = 0` in open BC,
     `ZOpen β π c T / (rotorEig β π (-1))^T → c (-1) + c 2` (`tendsto_ZOpen_subleading_pi`).
     The pair `{-1, 2}` gives the leading term when its combined overlap `c (-1) + c 2` is nonzero.
     When `Δ = π` in fixed BC at `γ = π`, EVERY level pair
     cancels and `ZFix β π π T = 0` identically for `β > 0, T ≥ 1` (`ZFix_eq_zero_at_pi_pi`; the
     Lean signature holds for all `β : ℝ, T : ℕ` by pairwise cancellation / totalized `tsum` defaults).

2. **Winding number, integrality, finite-`T` sector decomposition, and `2π`-periodicity in `γ`:**
   - Defines discrete path winding `pathWinding φ k = (∑ t, (φ (t+1) - φ t + 2 π k t)) / (2 π)`,
     proves exact telescoping `pathWinding φ k = (φ (Fin.last T) - φ 0) / (2 π) + ∑ t, k t`
     (`pathWinding_eq_endpoint_diff`), and characterizes integrality:
     `(∃ q : ℤ, pathWinding φ k = q) ↔ ∃ m : ℤ, φ (Fin.last T) - φ 0 = 2 π m`
     (`pathWinding_isInt_iff`).
   - **Periodic (`φ (Fin.last T) = φ 0`):** winding is always an integer
     (`pathWinding_periodic_isInt`); for `β > 0, T ≥ 1`, Poisson summation yields the exact
     finite-`T` integer sector decomposition `ZPer β γ T = ∑' q : ℤ, rotorWeight β T q * exp(i γ q)`
     (`ZPer_eq_tsum_sectors`) and strict `2π`-periodicity `ZPer β (γ + 2 π) T = ZPer β γ T`
     (`ZPer_periodic_gamma`).
   - **Fixed (`Δ = φ' - φ`):** winding is an integer iff `Δ ∈ 2 π ℤ`; for `β > 0, T ≥ 1`, Poisson
     summation yields the shifted-integer decomposition
     `ZFix β γ Δ T = ∑' q : ℤ, rotorWeight β T (q + Δ/(2π)) * exp(i γ (q + Δ/(2π)))`
     (`ZFix_eq_tsum_shifted_sectors`) and Floquet quasi-periodicity
     `ZFix β (γ + 2 π) Δ T = exp(i Δ) * ZFix β γ Δ T` (`ZFix_shift_gamma`), so `ZFix` is
     `2π`-periodic in `γ` iff `Δ ∈ 2 π ℤ` (`ZFix_periodic_gamma_iff`).
   - **Open (summable overlaps `c : ℤ → ℂ`):** for `β > 0, T ≥ 1`, proves the continuous winding
     integral `ZOpen β γ c T = ∫ Q : ℝ, rotorWeight β T Q * exp(i γ Q) * (∑' n, c n * exp(-i 2 π n Q))`
     (`ZOpen_eq_continuous_integral`), shift law `ZOpen β (γ + 2 π) c T = ZOpen β γ (fun n => c (n + 1)) T`
     (`ZOpen_shift_gamma`), decay `ZOpen β γ c T → 0` as `γ → +∞` (`tendsto_ZOpen_atTop_gamma`),
     and that `ZOpen β · c T` is `2π`-periodic in `γ` iff it vanishes identically
     (`ZOpen_periodic_gamma_iff_zero`, with non-periodic constant-state witness `ZOpen_const_not_periodic`).

3. **Effective vertex phase `ξ` from 2-point (`m = 1`) and 4-point (`m = 2` for `LL`, `m = 0` for `LR`)
   insertions across boundary choices and both limit orders (`θ, α : ℝ`, `β > 0`):**
   - **Order 1 (`N → ∞` first, then `T → ∞`) & untruncated transfer amplitudes:**
     - Periodic (`β > 0, T ≥ 1`): `APerFull β θ α T m = exp(i m θ)` (`APerFull_eq_cexp_theta`)
       and `APerTrunc β θ α T N m → exp(i m θ)` as `N → ∞` (`tendsto_APerTrunc_atTop_N`), giving
       `ξ = θ` with exact 4-point cluster factorization `m = 2` = `(m = 1)^2` and `m = 0` = `1`.
     - Fixed (`β > 0, T ≥ 1`): `AFixFull β θ α Δ T m = exp(i m θ)` whenever `ZFix β (θ + α) Δ T ≠ 0`
       (`AFixFull_eq_cexp_theta`), whereas at `θ + α = π, Δ = π` both numerator and denominator
       vanish (`AFixFull_zero_over_zero_at_pi_pi`; pointwise Lean totalized `0 / 0 = 0`, mathematically
       a removable singularity with punctured limit `exp(i m θ)` along `ZFix ≠ 0`).
     - Open (`β > 0, T ≥ 1`, summable `c`): `AOpenFull β θ α c T m = exp(i m θ)` whenever
       `ZOpen β (θ + α) c T ≠ 0` (`AOpenFull_eq_cexp_theta`), whereas at `ZOpen = 0` both numerator
       and denominator vanish (`AOpenFull_zero_over_zero_of_ZOpen_zero`; pointwise Lean totalized
       `0 / 0 = 0`, removable along `ZOpen ≠ 0` at isolated zeros and `0 / 0` everywhere if `ZOpen ≡ 0`).
   - **Order 2 (`T → ∞` first at fixed symmetric cutoff `|q| ≤ N`, then `N → ∞`, `β > 0`):**
     - Away from Dirichlet zeros (`dirichletKernel N (θ + α) ≠ 0`): both periodic and fixed
       truncated ratios converge to `exp(-i m α)` (`tendsto_APerTrunc_atTop_T_of_dirichlet_ne_zero`,
       `tendsto_AFixTrunc_atTop_T_of_dirichlet_ne_zero`), giving `ξ = -α` with cluster factorization.
       Witnesses non-commutativity of limits for `m = 1` at `θ = π / 2, α = 0`
       (`order_of_limits_phase_noncommute`: Order 1 gives `I` for every `T ≥ 1`, Order 2 gives `1`
       for every `N : ℕ`, `I ≠ 1`).
     - At every Dirichlet zero in `(0, 2 π)`, `θ + α = 2 π k / (2 N + 1)` (`N ≥ 1, 1 ≤ k ≤ 2 N`):
       - Periodic: `APerTrunc β θ α T N m → exp(-i m α) * (1 + 2 i m tan((θ + α) / 2))`
         (`tendsto_APerTrunc_at_root`). For 2-point (`m = 1`), the limit has modulus strictly `> 1`,
         equaling NEITHER `exp(-i α)` NOR `exp(i θ)`, and 4-point (`m = 2`) violates cluster
         factorization by `4 exp(-2 i α) tan((θ + α) / 2)^2 ≠ 0`
         (`APerTrunc_root_neither_phase_and_cluster_fails`). At `θ + α = 2 π / 3`, the periodic
         2-point (`m = 1`) inner `T → ∞` limit oscillates between `exp(-i α)` (`N = 3 l`) and
         `exp(-i α) * (1 + 2 i √3)` (`N = 3 l + 1`), so the outer `N → ∞` limit fails to converge
         (`outer_phase_limit_oscillates_at_two_pi_div_three`).
       - Fixed (`δ = Δ / (2 π)`): `AFixTrunc β θ α Δ T N m → exp(-i m α) * (1 + 2 i (m - δ) tan((θ + α) / 2)) / (1 - 2 i δ tan((θ + α) / 2))`
         (`tendsto_AFixTrunc_at_root`). At `Δ = π` (`δ = 1/2`), the 2-point (`m = 1`) limit equals
         `exp(i θ)`, yet the 4-point (`m = 2`) limit has modulus strictly `> 1` and fails to equal
         `exp(2 i θ)` (`AFixTrunc_root_half_matches_two_pt_breaks_four_pt`).
       - Open constant boundary (`ψ_L = ψ_R = 1`): whenever `dirichletKernel N (θ + α) ≠ 0` and
         `∫ δ in (-1/2)..(1/2), exp(i (θ + α) δ) ≠ 0`, `AOpen1Trunc β θ α T N m → exp(-i m α)`
         (`tendsto_AOpen1Trunc_atTop_T_of_ne_zero`), while at every Dirichlet zero in `(0, 2 π)`,
         `θ + α = 2 π k / (2 N + 1)` (`N ≥ 1, 1 ≤ k ≤ 2 N`),
         `AOpen1Trunc β θ α T N m → exp(-i m α) * (1 + i m (θ + α))` (`tendsto_AOpen1Trunc_at_root`),
         which for `m ≠ 0` has modulus strictly `> 1` and equals neither `exp(-i m α)` nor
         `exp(i m θ)` (`AOpen1Trunc_root_neither_phase`).

Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_166

noncomputable section

open Complex Real MeasureTheory Filter Topology Set Finset

/-! ## Helper Lemmas -/

lemma tendsto_finset_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {a : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) + (∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ))) := by
  have hdecomp : ∀ n : ℤ, f n = (if n = 0 then f n else 0) +
      (if 0 < n then f n else 0) + (if n < 0 then f n else 0) := by
    intro n
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · have h1 : ¬ (n = 0) := ne_of_lt hlt
      have h2 : ¬ (0 < n) := not_lt.mpr hlt.le
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2),
        ite_eq_left_iff.mpr (fun h => absurd hlt h)]; ring
    · simp
    · have h1 : ¬ (n = 0) := ne_of_gt hgt
      have h2 : ¬ (n < 0) := not_lt.mpr hgt.le
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_left_iff.mpr (fun h => absurd hgt h),
        ite_eq_right_iff.mpr (fun h => absurd h h2)]; ring
  have hf0 : Summable (fun n : ℤ => if n = 0 then f n else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp [Finset.mem_singleton.not.mp hn])
  have hfpos : Summable (fun n : ℤ => if 0 < n then f n else 0) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hf.norm
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hfneg : Summable (fun n : ℤ => if n < 0 then f n else 0) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hf.norm
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hsum : (∑' n : ℤ, f n) = (∑' n : ℤ, if n = 0 then f n else 0) +
      (∑' n : ℤ, if 0 < n then f n else 0) + (∑' n : ℤ, if n < 0 then f n else 0) := by
    rw [← hf0.tsum_add hfpos, ← (hf0.add hfpos).tsum_add hfneg]
    congr 1; ext n; exact hdecomp n
  have h0_eq : (∑' n : ℤ, if n = 0 then f n else 0) = f 0 := by
    have : (fun n : ℤ => if n = 0 then f n else 0) = fun n => if n = 0 then f 0 else 0 := by
      ext n; split_ifs with h <;> simp [h]
    rw [this, tsum_ite_eq]
  have hpos_eq : (∑' n : ℤ, if 0 < n then f n else 0) = ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℤ | 0 < n}) (by
      intro n hn; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn; exact hn.1)]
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
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℤ | n < 0}) (by
      intro n hn; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn; exact hn.1)]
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

lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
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

lemma tendsto_sum_Icc_of_summable {f : ℤ → ℂ} (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f q) atTop (𝓝 (∑' q : ℤ, f q)) := by
  have hco : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun N hN q hq => ?_⟩
    rw [Finset.mem_Icc]
    have hle : q.natAbs ≤ N := le_trans (Finset.le_sup (f := Int.natAbs) hq) hN
    rcases Int.natAbs_eq q with hq1 | hq2 <;> omega
  exact hf.hasSum.comp hco

lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have hfun : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
  rw [hfun]
  exact IntervalIntegrable.sum s hf

lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b :=
      intervalIntegrable_finset_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j s)) hsum_int,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma tendsto_mul_exp_sub_one_atTop (c : ℝ) :
    Tendsto (fun T : ℕ => (T : ℝ) * (Real.exp (-c / (T : ℝ)) - 1)) atTop (𝓝 (-c)) := by
  have hd : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (-c) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-c)
    simpa using h1.exp
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have hinv : Tendsto (fun T : ℕ => (T : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact inv_ne_zero (by exact_mod_cast (by omega : T ≠ 0))
  refine (hd.comp hinv).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  simp only [Function.comp_def, smul_eq_mul, inv_inv, zero_add, mul_zero, Real.exp_zero, div_eq_mul_inv]

/-! ## Part 1: Compact-Rotor Transfer Operator and Large-`T` Boundary Amplitudes -/

/-- Eigenvalue `λ_n(β, γ) = (1 / √(2 π β)) exp(-(1 / (2 β)) (n - γ / (2 π))²)` of the
compact-rotor Villain transfer operator on `S¹` (`β > 0`, `γ : ℝ`, `n : ℤ`). -/
def rotorEig (β γ : ℝ) (n : ℤ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * β)) *
    Real.exp (-(1 / (2 * β)) * ((n : ℝ) - γ / (2 * Real.pi)) ^ 2)

/-- Continuous-argument `T`-step Villain winding weight (`β > 0, T ≥ 1, x : ℝ`):
`g_x(T) = (1 / √(2 π β))^T * √(2 π β / T) * exp(-(2 π² β / T) x²)`. -/
def rotorWeight (β : ℝ) (T : ℕ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * β)) ^ T * Real.sqrt (2 * Real.pi * β / (T : ℝ)) *
    Real.exp (-(2 * Real.pi ^ 2 * β / (T : ℝ)) * x ^ 2)

/-- Periodic-boundary transfer trace `Z_per(T) = ∑' n : ℤ, λ_n(β, γ)^T`. -/
def ZPer (β γ : ℝ) (T : ℕ) : ℝ :=
  ∑' n : ℤ, (rotorEig β γ n) ^ T

/-- Open-boundary transfer amplitude `Z_open(T; c) = ∑' n : ℤ, c n * λ_n(β, γ)^T` for boundary
overlap products `c n = ⟨ψ_R, e_n⟩ ⟨e_n, ψ_L⟩`. -/
def ZOpen (β γ : ℝ) (c : ℤ → ℂ) (T : ℕ) : ℂ :=
  ∑' n : ℤ, c n * ((rotorEig β γ n) ^ T : ℂ)

/-- Fixed-boundary transfer kernel `Z_fix(T; Δ) = ∑' n : ℤ, λ_n(β, γ)^T exp(i n Δ)` (`Δ = φ' - φ`). -/
def ZFix (β γ Δ : ℝ) (T : ℕ) : ℂ :=
  ∑' n : ℤ, ((rotorEig β γ n) ^ T : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (Δ : ℂ))

theorem rotorEig_pos {β : ℝ} (hβ : 0 < β) (γ : ℝ) (n : ℤ) : 0 < rotorEig β γ n :=
  mul_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

theorem rotorWeight_pos {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (x : ℝ) :
    0 < rotorWeight β T x := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  unfold rotorWeight
  exact mul_pos (mul_pos (pow_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) T)
    (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

theorem rotorWeight_even (β : ℝ) (T : ℕ) (x : ℝ) : rotorWeight β T (-x) = rotorWeight β T x := by
  unfold rotorWeight; congr 1; ring_nf

lemma continuous_rotorWeight (β : ℝ) (T : ℕ) : Continuous (rotorWeight β T) := by
  unfold rotorWeight
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))

theorem rotorWeight_ratio {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (x : ℝ) :
    rotorWeight β T x / rotorWeight β T 0 = Real.exp (-(2 * Real.pi ^ 2 * β * x ^ 2) / (T : ℝ)) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hpre : (1 / Real.sqrt (2 * Real.pi * β)) ^ T * Real.sqrt (2 * Real.pi * β / (T : ℝ)) ≠ 0 :=
    (mul_pos (pow_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) T)
      (Real.sqrt_pos.mpr (by positivity))).ne'
  unfold rotorWeight
  simp only [sq, mul_zero, Real.exp_zero, mul_one]
  rw [mul_div_cancel_left₀ _ hpre]
  congr 1; ring

theorem rotorEig_shift_two_pi (β γ : ℝ) (n : ℤ) :
    rotorEig β (γ + 2 * Real.pi) n = rotorEig β γ (n - 1) := by
  unfold rotorEig
  congr 3
  have hdiv : (γ + 2 * Real.pi) / (2 * Real.pi) = γ / (2 * Real.pi) + 1 := by
    field_simp [Real.pi_ne_zero]
  rw [hdiv]; push_cast; ring

theorem rotorEig_pi_symm (β : ℝ) (n : ℤ) :
    rotorEig β Real.pi (1 - n) = rotorEig β Real.pi n := by
  unfold rotorEig
  congr 2
  have hdiv : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  rw [hdiv]; push_cast; ring

theorem rotorEig_zero_symm (β : ℝ) (n : ℤ) :
    rotorEig β 0 (-n) = rotorEig β 0 n := by
  unfold rotorEig; congr 2; push_cast; ring

theorem rotorEig_one_lt_zero_of_lt_pi {β : ℝ} (hβ : 0 < β) {γ : ℝ} (hhi : γ < Real.pi) :
    rotorEig β γ 1 < rotorEig β γ 0 := by
  unfold rotorEig
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
    (div_pos one_pos (Real.sqrt_pos.mpr (by positivity)))
  have hlt : γ / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith
  have hsq : ((0 : ℤ) : ℝ) - γ / (2 * Real.pi) < 1 - γ / (2 * Real.pi) := by push_cast; linarith
  have hsq2 : (((0 : ℤ) : ℝ) - γ / (2 * Real.pi)) ^ 2 < (((1 : ℤ) : ℝ) - γ / (2 * Real.pi)) ^ 2 := by
    push_cast; nlinarith
  have hpos : 0 < 1 / (2 * β) := by positivity
  nlinarith

theorem summable_rotorEig_pow {β : ℝ} (hβ : 0 < β) (γ : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    Summable (fun n : ℤ => (rotorEig β γ n) ^ T) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  let a : ℝ := γ / (2 * Real.pi)
  have hdom := (summable_exp_neg_mul_int_sq (by positivity : 0 < (T : ℝ) / (4 * β))).mul_left
    ((1 / Real.sqrt (2 * Real.pi * β)) ^ T * Real.exp ((T : ℝ) / (2 * β) * a ^ 2))
  refine Summable.of_nonneg_of_le (fun n => pow_nonneg (rotorEig_pos hβ γ n).le T) (fun n => ?_) hdom
  unfold rotorEig
  rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc ((1 / Real.sqrt (2 * Real.pi * β)) ^ T)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) T)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hkey : ((n : ℝ) - a) ^ 2 ≥ (n : ℝ) ^ 2 / 2 - a ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 2 * a)]
  have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ (T : ℝ) / (2 * β))
  have h1 : (T : ℝ) / (2 * β) * ((n : ℝ) ^ 2 / 2) = (T : ℝ) / (4 * β) * (n : ℝ) ^ 2 := by ring
  have h2 : (T : ℝ) * (-(1 / (2 * β)) * ((n : ℝ) - a) ^ 2) =
      -((T : ℝ) / (2 * β) * ((n : ℝ) - a) ^ 2) := by ring
  linarith

theorem summable_rotorWeight {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (δ : ℝ) :
    Summable (fun q : ℤ => rotorWeight β T ((q : ℝ) + δ)) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  let c : ℝ := 2 * Real.pi ^ 2 * β / (T : ℝ)
  have hc : 0 < c := by positivity
  have hdom := (summable_exp_neg_mul_int_sq (by positivity : 0 < c / 2)).mul_left
    ((1 / Real.sqrt (2 * Real.pi * β)) ^ T * Real.sqrt (2 * Real.pi * β / (T : ℝ)) *
      Real.exp (c * δ ^ 2))
  refine Summable.of_nonneg_of_le (fun q => (rotorWeight_pos hβ hT ((q : ℝ) + δ)).le) (fun q => ?_) hdom
  unfold rotorWeight
  rw [mul_assoc ((1 / Real.sqrt (2 * Real.pi * β)) ^ T * Real.sqrt (2 * Real.pi * β / (T : ℝ)))]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (pow_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) T) (Real.sqrt_nonneg _))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hkey : ((q : ℝ) + δ) ^ 2 ≥ (q : ℝ) ^ 2 / 2 - δ ^ 2 := by nlinarith [sq_nonneg ((q : ℝ) + 2 * δ)]
  have hmul := mul_le_mul_of_nonneg_left hkey hc.le
  have h1 : c * ((q : ℝ) ^ 2 / 2) = c / 2 * (q : ℝ) ^ 2 := by ring
  dsimp only [c] at hmul h1 ⊢
  linarith

theorem ZPer_pos {β : ℝ} (hβ : 0 < β) (γ : ℝ) {T : ℕ} (hT : 1 ≤ T) : 0 < ZPer β γ T :=
  lt_of_lt_of_le (pow_pos (rotorEig_pos hβ γ 0) T)
    ((summable_rotorEig_pow hβ γ hT).le_tsum 0 (fun _ _ => pow_nonneg (rotorEig_pos hβ γ _).le T))

/-- Generic geometric tail decay for `∑'_{n ∉ s} (rotorEig β γ n / rotorEig β γ n0)^T` (`β > 0`):
if every `n ∉ s` satisfies `(((n : ℝ) - γ/(2π))² - ((n0 : ℝ) - γ/(2π))²) / (2 β) ≥ gap * |n - n0|`
with `gap > 0` and `|n - n0| ≥ 1`, then the normalized tail sum tends to `0` as `T → ∞`. -/
lemma tendsto_rotorEig_ratio_tail_zero {β : ℝ} (hβ : 0 < β) (γ : ℝ) (n0 : ℤ)
    (s : Finset ℤ) {gap : ℝ} (hgap : 0 < gap)
    (hbound : ∀ n : ℤ, n ∉ s →
      1 ≤ (n - n0).natAbs ∧
      ((n - n0).natAbs : ℝ) * gap ≤
        (((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2) / (2 * β)) :
    Tendsto (fun T : ℕ => ∑' n : ℤ, if n ∈ s then (0 : ℝ) else
      (rotorEig β γ n / rotorEig β γ n0) ^ T) atTop (𝓝 0) := by
  have hratio_eq : ∀ T : ℕ, ∀ n : ℤ,
      (rotorEig β γ n / rotorEig β γ n0) ^ T =
        Real.exp (-((T : ℝ) / (2 * β)) *
          (((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2)) := by
    intro T n
    unfold rotorEig
    have hpre : (1 / Real.sqrt (2 * Real.pi * β)) ≠ 0 :=
      (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).ne'
    rw [mul_div_mul_left _ _ hpre, ← Real.exp_sub, ← Real.exp_natCast_mul]
    congr 1; ring
  have hgeom_lt : Real.exp (-gap) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdom : ∀ T : ℕ, 1 ≤ T →
      0 ≤ (∑' n : ℤ, if n ∈ s then (0 : ℝ) else (rotorEig β γ n / rotorEig β γ n0) ^ T) ∧
      (∑' n : ℤ, if n ∈ s then (0 : ℝ) else (rotorEig β γ n / rotorEig β γ n0) ^ T) ≤
        2 * (Real.exp (-((T : ℝ) * gap)) / (1 - Real.exp (-gap))) := by
    intro T hT
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    let g : ℤ → ℝ := fun n =>
      if n = n0 then 0 else Real.exp (-((T : ℝ) * gap)) * (Real.exp (-gap)) ^ ((n - n0).natAbs - 1)
    have hle : ∀ n : ℤ,
        (if n ∈ s then (0 : ℝ) else (rotorEig β γ n / rotorEig β γ n0) ^ T) ≤ g n := by
      intro n
      dsimp only [g]
      by_cases hns : n ∈ s
      · rw [ite_eq_left_iff.mpr (fun h => absurd hns h)]
        split_ifs <;> positivity
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hns)]
        obtain ⟨hn1, hbd⟩ := hbound n hns
        have hne : n ≠ n0 := by intro heq; subst heq; simp at hn1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hratio_eq,
          ← Real.exp_natCast_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : (T : ℝ) * (((n - n0).natAbs : ℝ) * gap) ≤
            (T : ℝ) * ((((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2) / (2 * β)) :=
          mul_le_mul_of_nonneg_left hbd hTpos.le
        have h2 : (T : ℝ) * gap + (((n - n0).natAbs - 1 : ℕ) : ℝ) * gap ≤
            (T : ℝ) * (((n - n0).natAbs : ℝ) * gap) := by
          rw [Nat.cast_sub hn1, Nat.cast_one]
          have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
          have hna1 : (1 : ℝ) ≤ ((n - n0).natAbs : ℝ) := by exact_mod_cast hn1
          have hmul : 0 ≤ ((T : ℝ) - 1) * (((n - n0).natAbs : ℝ) - 1) * gap :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) hgap.le
          nlinarith
        have h3 : -((T : ℝ) / (2 * β)) *
            (((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2) =
            -((T : ℝ) * ((((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - ((n0 : ℝ) - γ / (2 * Real.pi)) ^ 2) / (2 * β))) := by
          ring
        linarith
    -- Shift `g` by `n0` to sum via `tsum_int_split`
    let g0 : ℤ → ℝ := fun k =>
      if k = 0 then 0 else Real.exp (-((T : ℝ) * gap)) * (Real.exp (-gap)) ^ (k.natAbs - 1)
    have hsum_g0 : Summable g0 := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hpos : Summable (fun k : ℕ => g0 (k : ℤ)) := by
        rw [← summable_nat_add_iff 1]
        refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt).mul_left
          (Real.exp (-((T : ℝ) * gap)))).congr fun k => ?_
        dsimp only [g0]
        have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
        rfl
      refine ⟨hpos, hpos.congr fun k => ?_⟩
      dsimp only [g0]; simp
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
    have htsum_g : (∑' n : ℤ, g n) = 2 * (Real.exp (-((T : ℝ) * gap)) / (1 - Real.exp (-gap))) := by
      have hshift : (∑' n : ℤ, g n) = ∑' k : ℤ, g0 k := by
        rw [← Equiv.tsum_eq (Equiv.addRight n0)]
        congr 1; ext k; dsimp only [g, g0, Equiv.coe_addRight]
        have h1 : k + n0 - n0 = k := by ring
        rw [h1]
        by_cases hk : k = 0
        · subst hk; simp
        · have hk' : k + n0 ≠ n0 := by omega
          rw [ite_eq_right_iff.mpr (fun x => absurd x hk'), ite_eq_right_iff.mpr (fun x => absurd x hk)]
      rw [hshift, tsum_int_split hsum_g0]
      have h0 : g0 0 = 0 := by dsimp only [g0]; simp
      have h1 : (∑' k : ℕ, g0 ((k + 1 : ℕ) : ℤ)) =
          Real.exp (-((T : ℝ) * gap)) / (1 - Real.exp (-gap)) := by
        have hrew : ∀ k : ℕ, g0 ((k + 1 : ℕ) : ℤ) =
            Real.exp (-((T : ℝ) * gap)) * (Real.exp (-gap)) ^ k := by
          intro k; dsimp only [g0]
          have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]; rfl
        simp_rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt]
        ring
      have h2 : (∑' k : ℕ, g0 (-((k + 1 : ℕ) : ℤ))) =
          Real.exp (-((T : ℝ) * gap)) / (1 - Real.exp (-gap)) := by
        have hrew : ∀ k : ℕ, g0 (-((k + 1 : ℕ) : ℤ)) =
            Real.exp (-((T : ℝ) * gap)) * (Real.exp (-gap)) ^ k := by
          intro k; dsimp only [g0]
          have hk : -((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]; rfl
        simp_rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt]
        ring
      rw [h0, h1, h2]; ring
    have hsum_lhs : Summable (fun n : ℤ =>
        if n ∈ s then (0 : ℝ) else (rotorEig β γ n / rotorEig β γ n0) ^ T) :=
      Summable.of_nonneg_of_le (fun n => by
        split_ifs
        · exact le_rfl
        · exact pow_nonneg (div_nonneg (rotorEig_pos hβ γ n).le (rotorEig_pos hβ γ n0).le) T) hle hsum_g
    refine ⟨tsum_nonneg (fun n => by
      split_ifs
      · exact le_rfl
      · exact pow_nonneg (div_nonneg (rotorEig_pos hβ γ n).le (rotorEig_pos hβ γ n0).le) T), ?_⟩
    rw [← htsum_g]
    exact hsum_lhs.tsum_le_tsum hle hsum_g
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun T hT => (hdom T hT).1⟩)
    (eventually_atTop.mpr ⟨1, fun T hT => (hdom T hT).2⟩) ?_
  have hexp : Tendsto (fun T : ℕ => Real.exp (-((T : ℝ) * gap))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℕ => (T : ℝ) * gap) atTop atTop :=
      Tendsto.atTop_mul_const hgap tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  simpa using (hexp.div_const (1 - Real.exp (-gap))).const_mul 2

/-- For `β > 0` and any bounded coefficient sequence `w : ℤ → ℂ` with `‖w n‖ ≤ M` (`0 ≤ M`),
if `∑'_{n ∉ s} (λ_n / λ_{n0})^T → 0`,
then `(∑' n, w n * λ_n^T) / λ_{n0}^T - ∑_{n ∈ s} w n * (λ_n / λ_{n0})^T → 0`. -/
lemma tendsto_weighted_sum_div_eig {β : ℝ} (hβ : 0 < β) (γ : ℝ) (n0 : ℤ)
    (s : Finset ℤ) {w : ℤ → ℂ} {M : ℝ} (_hM : 0 ≤ M) (hw : ∀ n : ℤ, ‖w n‖ ≤ M)
    (htail : Tendsto (fun T : ℕ => ∑' n : ℤ, if n ∈ s then (0 : ℝ) else
      (rotorEig β γ n / rotorEig β γ n0) ^ T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ =>
      (∑' n : ℤ, w n * ((rotorEig β γ n) ^ T : ℂ)) / ((rotorEig β γ n0) ^ T : ℂ) -
        ∑ n ∈ s, w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hnorm : ∀ᶠ T : ℕ in atTop,
      ‖(∑' n : ℤ, w n * ((rotorEig β γ n) ^ T : ℂ)) / ((rotorEig β γ n0) ^ T : ℂ) -
        ∑ n ∈ s, w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ)‖ ≤
      M * (∑' n : ℤ, if n ∈ s then (0 : ℝ) else (rotorEig β γ n / rotorEig β γ n0) ^ T) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hsum_all : Summable (fun n : ℤ => w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ)) := by
      refine Summable.of_norm ?_
      have hdom := ((summable_rotorEig_pow hβ γ hT).mul_right (((rotorEig β γ n0) ^ T)⁻¹)).mul_left M
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (div_nonneg (rotorEig_pos hβ γ n).le (rotorEig_pos hβ γ n0).le) T),
        div_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hw n) (mul_nonneg (pow_nonneg (rotorEig_pos hβ γ n).le T)
        (inv_nonneg.mpr (pow_nonneg (rotorEig_pos hβ γ n0).le T)))
    have hdiv : (∑' n : ℤ, w n * ((rotorEig β γ n) ^ T : ℂ)) / ((rotorEig β γ n0) ^ T : ℂ) =
        ∑' n : ℤ, w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, ← tsum_mul_right]
      congr 1; ext n; rw [div_pow]; push_cast; ring
    rw [hdiv]
    have hsum_in : Summable (fun n : ℤ => if n ∈ s then w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ) else 0) :=
      summable_of_ne_finset_zero (s := s) (fun n hn => by rw [ite_eq_right_iff.mpr (fun h => absurd h hn)])
    have hsum_out : Summable (fun n : ℤ => if n ∈ s then (0 : ℂ) else w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_all.norm
      split_ifs
      · rw [norm_zero]; exact norm_nonneg _
      · exact le_rfl
    have hsplit : (∑' n : ℤ, w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ)) =
        (∑ n ∈ s, w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ)) +
          ∑' n : ℤ, if n ∈ s then (0 : ℂ) else w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ) := by
      have h1 : (∑' n : ℤ, if n ∈ s then w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ) else 0) =
          ∑ n ∈ s, w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ) := by
        rw [tsum_eq_sum (s := s) (fun n hn => ite_eq_right_iff.mpr (fun h => absurd h hn))]
        exact Finset.sum_congr rfl (fun n hn => ite_eq_left_iff.mpr (fun h => absurd hn h))
      rw [← h1, ← hsum_in.tsum_add hsum_out]
      congr 1; ext n; split_ifs <;> simp
    rw [hsplit, add_sub_cancel_left]
    have hsum_tail_R : Summable (fun n : ℤ =>
        if n ∈ s then (0 : ℝ) else (rotorEig β γ n / rotorEig β γ n0) ^ T) := by
      have hdom := (summable_rotorEig_pow hβ γ hT).mul_right (((rotorEig β γ n0) ^ T)⁻¹)
      refine Summable.of_nonneg_of_le (fun n => by
        split_ifs
        · exact le_rfl
        · exact pow_nonneg (div_nonneg (rotorEig_pos hβ γ n).le (rotorEig_pos hβ γ n0).le) T) (fun n => ?_) hdom
      split_ifs
      · exact mul_nonneg (pow_nonneg (rotorEig_pos hβ γ n).le T) (inv_nonneg.mpr (pow_nonneg (rotorEig_pos hβ γ n0).le T))
      · rw [div_pow, div_eq_mul_inv]
    calc ‖∑' n : ℤ, if n ∈ s then (0 : ℂ) else w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ)‖
        ≤ ∑' n : ℤ, ‖if n ∈ s then (0 : ℂ) else w n * (((rotorEig β γ n / rotorEig β γ n0) ^ T : ℝ) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hsum_out.norm
      _ ≤ ∑' n : ℤ, M * (if n ∈ s then (0 : ℝ) else (rotorEig β γ n / rotorEig β γ n0) ^ T) := by
          refine hsum_out.norm.tsum_le_tsum (fun n => ?_) (hsum_tail_R.mul_left M)
          split_ifs
          · simp
          · rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (pow_nonneg (div_nonneg (rotorEig_pos hβ γ n).le (rotorEig_pos hβ γ n0).le) T)]
            exact mul_le_mul_of_nonneg_right (hw n)
              (pow_nonneg (div_nonneg (rotorEig_pos hβ γ n).le (rotorEig_pos hβ γ n0).le) T)
      _ = M * (∑' n : ℤ, if n ∈ s then (0 : ℝ) else (rotorEig β γ n / rotorEig β γ n0) ^ T) :=
          tsum_mul_left
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hnorm ?_
  simpa using htail.const_mul M

lemma tail_zero_ground_nondeg {β : ℝ} (hβ : 0 < β) {γ : ℝ} (hlo : -Real.pi < γ) (hhi : γ < Real.pi) :
    Tendsto (fun T : ℕ => ∑' n : ℤ, if n ∈ ({0} : Finset ℤ) then (0 : ℝ) else
      (rotorEig β γ n / rotorEig β γ 0) ^ T) atTop (𝓝 0) := by
  let a : ℝ := γ / (2 * Real.pi)
  have ha : |a| < 1 / 2 := by
    dsimp only [a]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_lt_iff₀ (by positivity), abs_lt]
    constructor <;> linarith
  refine tendsto_rotorEig_ratio_tail_zero hβ γ 0 {0} (gap := (1 - 2 * |a|) / (2 * β))
    (div_pos (by linarith) (by positivity)) ?_
  intro n hn
  have hne : n ≠ 0 := by simpa using hn
  refine ⟨by rw [sub_zero]; exact Int.natAbs_pos.mpr hne, ?_⟩
  rw [sub_zero]
  have habs : ((n.natAbs : ℝ)) = |(n : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have h1 : (n : ℝ) ^ 2 - 2 * (n : ℝ) * a ≥ |(n : ℝ)| ^ 2 - 2 * |(n : ℝ)| * |a| := by
    have := le_abs_self ((n : ℝ) * a)
    rw [abs_mul] at this
    nlinarith [sq_abs (n : ℝ)]
  have h2 : |(n : ℝ)| ^ 2 ≥ |(n : ℝ)| := by nlinarith
  have h3 : (((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - (((0 : ℤ) : ℝ) - γ / (2 * Real.pi)) ^ 2) =
      (n : ℝ) ^ 2 - 2 * (n : ℝ) * a := by dsimp only [a]; push_cast; ring
  nlinarith

/-- **Periodic BC, non-degenerate regime (`β > 0`, `γ ∈ (-π, π)`):**
`ZPer β γ T / (rotorEig β γ 0)^T → 1` as `T → ∞`. -/
theorem tendsto_ZPer_div_eig0 {β : ℝ} (hβ : 0 < β) {γ : ℝ} (hlo : -Real.pi < γ) (hhi : γ < Real.pi) :
    Tendsto (fun T : ℕ => ZPer β γ T / (rotorEig β γ 0) ^ T) atTop (𝓝 1) := by
  have hC := tendsto_weighted_sum_div_eig hβ γ 0 {0} (w := fun _ => (1 : ℂ)) (M := 1)
    (by norm_num) (fun _ => by simp) (tail_zero_ground_nondeg hβ hlo hhi)
  have hrew : ∀ T : ℕ,
      (((ZPer β γ T / (rotorEig β γ 0) ^ T : ℝ) : ℂ) - 1) =
        (∑' n : ℤ, (1 : ℂ) * ((rotorEig β γ n) ^ T : ℂ)) / ((rotorEig β γ 0) ^ T : ℂ) -
          ∑ n ∈ ({0} : Finset ℤ), (1 : ℂ) * (((rotorEig β γ n / rotorEig β γ 0) ^ T : ℝ) : ℂ) := by
    intro T
    unfold ZPer
    rw [Finset.sum_singleton, div_self (rotorEig_pos hβ γ 0).ne', one_pow, Complex.ofReal_one, mul_one,
      Complex.ofReal_div, Complex.ofReal_tsum]
    have hnum : (∑' n : ℤ, (((rotorEig β γ n) ^ T : ℝ) : ℂ)) =
        ∑' n : ℤ, (1 : ℂ) * ((rotorEig β γ n) ^ T : ℂ) := by
      congr 1; ext n; push_cast; ring
    rw [hnum, Complex.ofReal_pow]
  have hC0 : Tendsto (fun T : ℕ => (((ZPer β γ T / (rotorEig β γ 0) ^ T - 1 : ℝ) : ℂ))) atTop (𝓝 0) := by
    refine hC.congr fun T => ?_
    rw [Complex.ofReal_sub, Complex.ofReal_one, hrew T]
  have hR0 : Tendsto (fun T : ℕ => ZPer β γ T / (rotorEig β γ 0) ^ T - 1) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hC0
  simpa using hR0.add_const 1

/-- **Fixed BC, non-degenerate regime (`β > 0`, `γ ∈ (-π, π)`, any `Δ : ℝ`):**
`ZFix β γ Δ T / (rotorEig β γ 0)^T → 1` as `T → ∞` (the leading coefficient `1` never vanishes). -/
theorem tendsto_ZFix_div_eig0 {β : ℝ} (hβ : 0 < β) {γ : ℝ} (hlo : -Real.pi < γ) (hhi : γ < Real.pi)
    (Δ : ℝ) :
    Tendsto (fun T : ℕ => ZFix β γ Δ T / ((rotorEig β γ 0) ^ T : ℂ)) atTop (𝓝 1) := by
  have hC := tendsto_weighted_sum_div_eig hβ γ 0 {0}
    (w := fun n => Complex.exp (Complex.I * (n : ℂ) * (Δ : ℂ))) (M := 1)
    (by norm_num)
    (fun n => by
      rw [show Complex.I * (n : ℂ) * (Δ : ℂ) = (((n : ℝ) * Δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
    (tail_zero_ground_nondeg hβ hlo hhi)
  have hrew : ∀ T : ℕ,
      ZFix β γ Δ T / ((rotorEig β γ 0) ^ T : ℂ) - 1 =
        (∑' n : ℤ, Complex.exp (Complex.I * (n : ℂ) * (Δ : ℂ)) * ((rotorEig β γ n) ^ T : ℂ)) /
          ((rotorEig β γ 0) ^ T : ℂ) -
        ∑ n ∈ ({0} : Finset ℤ), Complex.exp (Complex.I * (n : ℂ) * (Δ : ℂ)) *
          (((rotorEig β γ n / rotorEig β γ 0) ^ T : ℝ) : ℂ) := by
    intro T
    unfold ZFix
    rw [Finset.sum_singleton, div_self (rotorEig_pos hβ γ 0).ne', one_pow, Complex.ofReal_one,
      mul_one, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
    have hnum : (∑' n : ℤ, ((rotorEig β γ n) ^ T : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (Δ : ℂ))) =
        ∑' n : ℤ, Complex.exp (Complex.I * (n : ℂ) * (Δ : ℂ)) * ((rotorEig β γ n) ^ T : ℂ) := by
      congr 1; ext n; ring
    rw [hnum]
  have h0 : Tendsto (fun T : ℕ => ZFix β γ Δ T / ((rotorEig β γ 0) ^ T : ℂ) - 1) atTop (𝓝 0) :=
    hC.congr fun T => (hrew T).symm
  simpa using h0.add_const 1

/-- **Open BC, non-degenerate regime (`β > 0`, `γ ∈ (-π, π)`, summable overlaps `c`):**
`ZOpen β γ c T / (rotorEig β γ 0)^T → c 0` as `T → ∞`. -/
theorem tendsto_ZOpen_div_eig0 {β : ℝ} (hβ : 0 < β) {γ : ℝ} (hlo : -Real.pi < γ) (hhi : γ < Real.pi)
    {c : ℤ → ℂ} (hc : Summable (fun n : ℤ => ‖c n‖)) :
    Tendsto (fun T : ℕ => ZOpen β γ c T / ((rotorEig β γ 0) ^ T : ℂ)) atTop (𝓝 (c 0)) := by
  have hC := tendsto_weighted_sum_div_eig hβ γ 0 {0} (w := c) (M := ∑' n : ℤ, ‖c n‖)
    (tsum_nonneg fun _ => norm_nonneg _)
    (fun n => hc.le_tsum n (fun _ _ => norm_nonneg _))
    (tail_zero_ground_nondeg hβ hlo hhi)
  have hrew : ∀ T : ℕ,
      ZOpen β γ c T / ((rotorEig β γ 0) ^ T : ℂ) - c 0 =
        (∑' n : ℤ, c n * ((rotorEig β γ n) ^ T : ℂ)) / ((rotorEig β γ 0) ^ T : ℂ) -
          ∑ n ∈ ({0} : Finset ℤ), c n * (((rotorEig β γ n / rotorEig β γ 0) ^ T : ℝ) : ℂ) := by
    intro T
    unfold ZOpen
    rw [Finset.sum_singleton, div_self (rotorEig_pos hβ γ 0).ne', one_pow, Complex.ofReal_one, mul_one]
  have h0 : Tendsto (fun T : ℕ => ZOpen β γ c T / ((rotorEig β γ 0) ^ T : ℂ) - c 0) atTop (𝓝 0) :=
    hC.congr fun T => (hrew T).symm
  simpa using h0.add_const (c 0)

/-- **Open BC with vanishing ground overlap (`c 0 = 0`, `β > 0`, `0 < γ < π`, summable `c`):**
normalizing by `(rotorEig β γ 1)^T` gives the limit `c 1`. If `c 1 ≠ 0`, mode `1` gives the
leading term of the open amplitude. -/
theorem tendsto_ZOpen_subleading_of_vanishing_ground {β : ℝ} (hβ : 0 < β) {γ : ℝ}
    (hlo : 0 < γ) (hhi : γ < Real.pi) {c : ℤ → ℂ} (hc : Summable (fun n : ℤ => ‖c n‖))
    (hc0 : c 0 = 0) :
    Tendsto (fun T : ℕ => ZOpen β γ c T / ((rotorEig β γ 1) ^ T : ℂ)) atTop (𝓝 (c 1)) := by
  let a : ℝ := γ / (2 * Real.pi)
  have ha0 : 0 < a := div_pos hlo (by positivity)
  have ha1 : a < 1 / 2 := by
    dsimp only [a]; rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith
  have htail : Tendsto (fun T : ℕ => ∑' n : ℤ, if n ∈ ({0, 1} : Finset ℤ) then (0 : ℝ) else
      (rotorEig β γ n / rotorEig β γ 1) ^ T) atTop (𝓝 0) := by
    refine tendsto_rotorEig_ratio_tail_zero hβ γ 1 {0, 1} (gap := a / β) (by positivity) ?_
    intro n hn
    have hne0 : n ≠ 0 := by intro h; exact hn (by simp [h])
    have hne1 : n ≠ 1 := by intro h; exact hn (by simp [h])
    refine ⟨Int.natAbs_pos.mpr (sub_ne_zero.mpr hne1), ?_⟩
    have hdiff : (((n : ℝ) - a) ^ 2 - ((1 : ℝ) - a) ^ 2) =
        ((n - 1 : ℤ) : ℝ) * (((n - 1 : ℤ) : ℝ) + 2 * (1 - a)) := by push_cast; ring
    have hrew : (((n : ℝ) - γ / (2 * Real.pi)) ^ 2 - (((1 : ℤ) : ℝ) - γ / (2 * Real.pi)) ^ 2) / (2 * β) =
        (((n : ℝ) - a) ^ 2 - ((1 : ℝ) - a) ^ 2) / (2 * β) := by dsimp only [a]; push_cast; rfl
    rw [hrew, hdiff]
    have hmul_rhs : (((n - 1).natAbs : ℝ) * (a / β)) = (2 * a * ((n - 1).natAbs : ℝ)) / (2 * β) := by
      field_simp [hβ.ne']
    rw [hmul_rhs]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · -- `n ≤ -1` (since `n ≠ 0` and `n < 1`), so `n - 1 ≤ -2`
      have hn_le : n ≤ -1 := by omega
      have hm_ge : (2 : ℝ) ≤ -((n - 1 : ℤ) : ℝ) := by
        have : (2 : ℤ) ≤ -(n - 1) := by omega
        exact_mod_cast this
      have habs : ((n - 1).natAbs : ℝ) = -((n - 1 : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, show ((n - 1).natAbs : ℤ) = -(n - 1) by omega]
        push_cast; ring
      rw [habs]
      nlinarith
    · -- `n ≥ 2`, so `n - 1 ≥ 1`
      have hm_ge : (1 : ℝ) ≤ ((n - 1 : ℤ) : ℝ) := by
        have : (1 : ℤ) ≤ n - 1 := by omega
        exact_mod_cast this
      have habs : ((n - 1).natAbs : ℝ) = ((n - 1 : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, show ((n - 1).natAbs : ℤ) = n - 1 by omega]
      rw [habs]
      nlinarith
  have hC := tendsto_weighted_sum_div_eig hβ γ 1 {0, 1} (w := c) (M := ∑' n : ℤ, ‖c n‖)
    (tsum_nonneg fun _ => norm_nonneg _)
    (fun n => hc.le_tsum n (fun _ _ => norm_nonneg _))
    htail
  have hrew : ∀ T : ℕ,
      ZOpen β γ c T / ((rotorEig β γ 1) ^ T : ℂ) - c 1 =
        (∑' n : ℤ, c n * ((rotorEig β γ n) ^ T : ℂ)) / ((rotorEig β γ 1) ^ T : ℂ) -
          ∑ n ∈ ({0, 1} : Finset ℤ), c n * (((rotorEig β γ n / rotorEig β γ 1) ^ T : ℝ) : ℂ) := by
    intro T
    unfold ZOpen
    rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), hc0, zero_mul, zero_add,
      div_self (rotorEig_pos hβ γ 1).ne', one_pow, Complex.ofReal_one, mul_one]
  have h0 : Tendsto (fun T : ℕ => ZOpen β γ c T / ((rotorEig β γ 1) ^ T : ℂ) - c 1) atTop (𝓝 0) :=
    hC.congr fun T => (hrew T).symm
  simpa using h0.add_const (c 1)

/-- **Identical vanishing in open BC at `γ = 0` (Regime O-0):** if `c : ℤ → ℂ` is antisymmetric
(`c (-n) = -c n` for all `n : ℤ`), then `ZOpen β 0 c T = 0` identically for `β > 0, T ≥ 1`
(the Lean signature omits `β > 0, T ≥ 1` because degenerate inputs also evaluate to `0` via
pairwise cancellation / Lean's totalized `tsum` defaults). -/
theorem ZOpen_eq_zero_of_antisym_at_zero (β : ℝ) {c : ℤ → ℂ} (hanti : ∀ n : ℤ, c (-n) = -c n)
    (T : ℕ) : ZOpen β 0 c T = 0 := by
  unfold ZOpen
  have hsym := Equiv.tsum_eq (Equiv.neg ℤ) (fun n : ℤ => c n * ((rotorEig β 0 n) ^ T : ℂ))
  have hneg : (∑' n : ℤ, c (-n) * ((rotorEig β 0 (-n)) ^ T : ℂ)) =
      -(∑' n : ℤ, c n * ((rotorEig β 0 n) ^ T : ℂ)) := by
    rw [← tsum_neg]
    congr 1; ext n
    rw [hanti n, rotorEig_zero_symm β n, neg_mul]
  have heq : -(∑' n : ℤ, c n * ((rotorEig β 0 n) ^ T : ℂ)) =
      ∑' n : ℤ, c n * ((rotorEig β 0 n) ^ T : ℂ) := by
    rw [← hneg]; exact hsym
  linear_combination (1 / 2 : ℂ) * heq.symm

lemma tail_zero_pi_ground {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun T : ℕ => ∑' n : ℤ, if n ∈ ({0, 1} : Finset ℤ) then (0 : ℝ) else
      (rotorEig β Real.pi n / rotorEig β Real.pi 0) ^ T) atTop (𝓝 0) := by
  refine tendsto_rotorEig_ratio_tail_zero hβ Real.pi 0 {0, 1} (gap := 1 / (2 * β)) (by positivity) ?_
  intro n hn
  have hne0 : n ≠ 0 := by intro h; exact hn (by simp [h])
  have hne1 : n ≠ 1 := by intro h; exact hn (by simp [h])
  refine ⟨by rw [sub_zero]; exact Int.natAbs_pos.mpr hne0, ?_⟩
  rw [sub_zero]
  have hdiv : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  rw [hdiv, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hrew : ((n : ℝ) - 1 / 2) ^ 2 - (((0 : ℤ) : ℝ) - 1 / 2) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    push_cast; ring
  rw [hrew]
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    have habs : (n.natAbs : ℝ) = -(n : ℝ) := by
      rw [← Int.cast_natCast, show (n.natAbs : ℤ) = -n by omega]; push_cast; ring
    rw [habs]; nlinarith
  · have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have habs : (n.natAbs : ℝ) = (n : ℝ) := by
      rw [← Int.cast_natCast, show (n.natAbs : ℤ) = n by omega]
    rw [habs]; nlinarith

/-- **Periodic BC at degenerate `γ = π` (`β > 0`):**
`ZPer β π T / (rotorEig β π 0)^T → 2` as `T → ∞` (doubly degenerate ground pair `{0, 1}`). -/
theorem tendsto_ZPer_div_eig0_pi {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun T : ℕ => ZPer β Real.pi T / (rotorEig β Real.pi 0) ^ T) atTop (𝓝 2) := by
  have hC := tendsto_weighted_sum_div_eig hβ Real.pi 0 {0, 1} (w := fun _ => (1 : ℂ)) (M := 1)
    (by norm_num) (fun _ => by simp) (tail_zero_pi_ground hβ)
  have h10 : rotorEig β Real.pi 1 = rotorEig β Real.pi 0 := by
    simpa using rotorEig_pi_symm β 0
  have hrew : ∀ T : ℕ,
      (((ZPer β Real.pi T / (rotorEig β Real.pi 0) ^ T - 2 : ℝ) : ℂ)) =
        (∑' n : ℤ, (1 : ℂ) * ((rotorEig β Real.pi n) ^ T : ℂ)) / ((rotorEig β Real.pi 0) ^ T : ℂ) -
          ∑ n ∈ ({0, 1} : Finset ℤ), (1 : ℂ) * (((rotorEig β Real.pi n / rotorEig β Real.pi 0) ^ T : ℝ) : ℂ) := by
    intro T
    unfold ZPer
    rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), h10, div_self (rotorEig_pos hβ Real.pi 0).ne',
      one_pow, Complex.ofReal_one, mul_one, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_tsum]
    have hsum1 : (∑' n : ℤ, (1 : ℂ) * ((rotorEig β Real.pi n) ^ T : ℂ)) =
        ∑' n : ℤ, (((rotorEig β Real.pi n) ^ T : ℝ) : ℂ) := by
      congr 1; ext n; push_cast; ring
    rw [hsum1]; push_cast; ring
  have hC0 : Tendsto (fun T : ℕ => (((ZPer β Real.pi T / (rotorEig β Real.pi 0) ^ T - 2 : ℝ) : ℂ)))
      atTop (𝓝 0) := hC.congr fun T => (hrew T).symm
  have hR0 : Tendsto (fun T : ℕ => ZPer β Real.pi T / (rotorEig β Real.pi 0) ^ T - 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hC0
  simpa using hR0.add_const 2

/-- **Open BC at degenerate `γ = π` (`β > 0`, summable `c`):**
`ZOpen β π c T / (rotorEig β π 0)^T → c 0 + c 1` as `T → ∞`. -/
theorem tendsto_ZOpen_div_eig0_pi {β : ℝ} (hβ : 0 < β) {c : ℤ → ℂ}
    (hc : Summable (fun n : ℤ => ‖c n‖)) :
    Tendsto (fun T : ℕ => ZOpen β Real.pi c T / ((rotorEig β Real.pi 0) ^ T : ℂ)) atTop (𝓝 (c 0 + c 1)) := by
  have hC := tendsto_weighted_sum_div_eig hβ Real.pi 0 {0, 1} (w := c) (M := ∑' n : ℤ, ‖c n‖)
    (tsum_nonneg fun _ => norm_nonneg _)
    (fun n => hc.le_tsum n (fun _ _ => norm_nonneg _))
    (tail_zero_pi_ground hβ)
  have h10 : rotorEig β Real.pi 1 = rotorEig β Real.pi 0 := by simpa using rotorEig_pi_symm β 0
  have hrew : ∀ T : ℕ,
      ZOpen β Real.pi c T / ((rotorEig β Real.pi 0) ^ T : ℂ) - (c 0 + c 1) =
        (∑' n : ℤ, c n * ((rotorEig β Real.pi n) ^ T : ℂ)) / ((rotorEig β Real.pi 0) ^ T : ℂ) -
          ∑ n ∈ ({0, 1} : Finset ℤ), c n * (((rotorEig β Real.pi n / rotorEig β Real.pi 0) ^ T : ℝ) : ℂ) := by
    intro T
    unfold ZOpen
    rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), h10, div_self (rotorEig_pos hβ Real.pi 0).ne',
      one_pow, Complex.ofReal_one, mul_one, mul_one]
  have h0 : Tendsto (fun T : ℕ => ZOpen β Real.pi c T / ((rotorEig β Real.pi 0) ^ T : ℂ) - (c 0 + c 1))
      atTop (𝓝 0) := hC.congr fun T => (hrew T).symm
  simpa using h0.add_const (c 0 + c 1)

/-- **Open BC at degenerate `γ = π` with vanishing ground-pair overlap (`c 0 + c 1 = 0`, `β > 0`,
summable `c`):** normalizing by `(rotorEig β π (-1))^T` gives the limit `c (-1) + c 2`.
The pair `{-1, 2}` gives the leading term if `c (-1) + c 2 ≠ 0`. -/
theorem tendsto_ZOpen_subleading_pi {β : ℝ} (hβ : 0 < β) {c : ℤ → ℂ}
    (hc : Summable (fun n : ℤ => ‖c n‖)) (hc01 : c 0 + c 1 = 0) :
    Tendsto (fun T : ℕ => ZOpen β Real.pi c T / ((rotorEig β Real.pi (-1)) ^ T : ℂ))
      atTop (𝓝 (c (-1) + c 2)) := by
  have htail : Tendsto (fun T : ℕ => ∑' n : ℤ, if n ∈ ({-1, 0, 1, 2} : Finset ℤ) then (0 : ℝ) else
      (rotorEig β Real.pi n / rotorEig β Real.pi (-1)) ^ T) atTop (𝓝 0) := by
    refine tendsto_rotorEig_ratio_tail_zero hβ Real.pi (-1) {-1, 0, 1, 2} (gap := 1 / (2 * β))
      (by positivity) ?_
    intro n hn
    have hne : n ≠ -1 ∧ n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> exact hn (by simp [h])
    refine ⟨Int.natAbs_pos.mpr (by omega : n - (-1) ≠ 0), ?_⟩
    have hdiv : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    rw [hdiv, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hrew : ((n : ℝ) - 1 / 2) ^ 2 - (((-1 : ℤ) : ℝ) - 1 / 2) ^ 2 = ((n : ℝ) + 1) * ((n : ℝ) - 2) := by
      push_cast; ring
    rw [hrew]
    rcases lt_or_gt_of_ne hne.1 with hlt | hgt
    · have hn_le : (n : ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ -2)
      have habs : ((n - -1).natAbs : ℝ) = -((n : ℝ) + 1) := by
        rw [← Int.cast_natCast, show ((n - -1).natAbs : ℤ) = -(n + 1) by omega]; push_cast; ring
      rw [habs]; nlinarith
    · have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      have habs : ((n - -1).natAbs : ℝ) = (n : ℝ) + 1 := by
        rw [← Int.cast_natCast, show ((n - -1).natAbs : ℤ) = n + 1 by omega]; push_cast; ring
      rw [habs]; nlinarith
  have hC := tendsto_weighted_sum_div_eig hβ Real.pi (-1) {-1, 0, 1, 2} (w := c) (M := ∑' n : ℤ, ‖c n‖)
    (tsum_nonneg fun _ => norm_nonneg _)
    (fun n => hc.le_tsum n (fun _ _ => norm_nonneg _))
    htail
  have h10 : rotorEig β Real.pi 1 = rotorEig β Real.pi 0 := by simpa using rotorEig_pi_symm β 0
  have h2m1 : rotorEig β Real.pi 2 = rotorEig β Real.pi (-1) := by
    have := rotorEig_pi_symm β (-1)
    simpa using this
  have hrew : ∀ T : ℕ,
      ZOpen β Real.pi c T / ((rotorEig β Real.pi (-1)) ^ T : ℂ) - (c (-1) + c 2) =
        (∑' n : ℤ, c n * ((rotorEig β Real.pi n) ^ T : ℂ)) / ((rotorEig β Real.pi (-1)) ^ T : ℂ) -
          ∑ n ∈ ({-1, 0, 1, 2} : Finset ℤ), c n * (((rotorEig β Real.pi n / rotorEig β Real.pi (-1)) ^ T : ℝ) : ℂ) := by
    intro T
    unfold ZOpen
    have hsum4 : (∑ n ∈ ({-1, 0, 1, 2} : Finset ℤ), c n * (((rotorEig β Real.pi n / rotorEig β Real.pi (-1)) ^ T : ℝ) : ℂ)) =
        c (-1) + c 2 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide : (1 : ℤ) ≠ 2)]
      rw [h10, h2m1, div_self (rotorEig_pos hβ Real.pi (-1)).ne', one_pow, Complex.ofReal_one, mul_one, mul_one]
      linear_combination hc01 * (((rotorEig β Real.pi 0 / rotorEig β Real.pi (-1)) ^ T : ℝ) : ℂ)
    rw [hsum4]
  have h0 : Tendsto (fun T : ℕ => ZOpen β Real.pi c T / ((rotorEig β Real.pi (-1)) ^ T : ℂ) - (c (-1) + c 2))
      atTop (𝓝 0) := hC.congr fun T => (hrew T).symm
  simpa using h0.add_const (c (-1) + c 2)

/-- **Fixed BC at degenerate `γ = π` (`β > 0`, any `Δ : ℝ`):**
`ZFix β π Δ T / (rotorEig β π 0)^T → 1 + exp(i Δ)` as `T → ∞` (which vanishes iff `Δ ≡ π (mod 2π)`). -/
theorem tendsto_ZFix_div_eig0_pi {β : ℝ} (hβ : 0 < β) (Δ : ℝ) :
    Tendsto (fun T : ℕ => ZFix β Real.pi Δ T / ((rotorEig β Real.pi 0) ^ T : ℂ))
      atTop (𝓝 (1 + Complex.exp (Complex.I * (Δ : ℂ)))) := by
  have hC := tendsto_weighted_sum_div_eig hβ Real.pi 0 {0, 1}
    (w := fun n => Complex.exp (Complex.I * (n : ℂ) * (Δ : ℂ))) (M := 1)
    (by norm_num)
    (fun n => by
      rw [show Complex.I * (n : ℂ) * (Δ : ℂ) = (((n : ℝ) * Δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
    (tail_zero_pi_ground hβ)
  have h10 : rotorEig β Real.pi 1 = rotorEig β Real.pi 0 := by simpa using rotorEig_pi_symm β 0
  have hrew : ∀ T : ℕ,
      ZFix β Real.pi Δ T / ((rotorEig β Real.pi 0) ^ T : ℂ) - (1 + Complex.exp (Complex.I * (Δ : ℂ))) =
        (∑' n : ℤ, Complex.exp (Complex.I * (n : ℂ) * (Δ : ℂ)) * ((rotorEig β Real.pi n) ^ T : ℂ)) /
          ((rotorEig β Real.pi 0) ^ T : ℂ) -
        ∑ n ∈ ({0, 1} : Finset ℤ), Complex.exp (Complex.I * (n : ℂ) * (Δ : ℂ)) *
          (((rotorEig β Real.pi n / rotorEig β Real.pi 0) ^ T : ℝ) : ℂ) := by
    intro T
    unfold ZFix
    rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), h10, div_self (rotorEig_pos hβ Real.pi 0).ne',
      one_pow, Complex.ofReal_one, mul_one, mul_one, Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, Int.cast_one, mul_one]
    have hnum : (∑' n : ℤ, ((rotorEig β Real.pi n) ^ T : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (Δ : ℂ))) =
        ∑' n : ℤ, Complex.exp (Complex.I * (n : ℂ) * (Δ : ℂ)) * ((rotorEig β Real.pi n) ^ T : ℂ) := by
      congr 1; ext n; ring
    rw [hnum]
  have h0 : Tendsto (fun T : ℕ => ZFix β Real.pi Δ T / ((rotorEig β Real.pi 0) ^ T : ℂ) -
      (1 + Complex.exp (Complex.I * (Δ : ℂ)))) atTop (𝓝 0) := hC.congr fun T => (hrew T).symm
  simpa using h0.add_const (1 + Complex.exp (Complex.I * (Δ : ℂ)))

/-- **Exact identical vanishing of fixed BC at `γ = π, Δ = π`:** EVERY degenerate level pair
`{n, 1 - n}` cancels pairwise, so `ZFix β π π T = 0` identically for `β > 0, T ≥ 1`
(there is no nonzero subleading term; the Lean signature omits `β > 0, T ≥ 1` because degenerate
inputs also evaluate to `0` via pairwise cancellation / Lean's totalized `tsum` defaults). -/
theorem ZFix_eq_zero_at_pi_pi (β : ℝ) (T : ℕ) : ZFix β Real.pi Real.pi T = 0 := by
  unfold ZFix
  let e : ℤ ≃ ℤ :=
    { toFun := fun n => 1 - n
      invFun := fun n => 1 - n
      left_inv := fun n => by ring
      right_inv := fun n => by ring }
  have hsym := Equiv.tsum_eq e (fun n : ℤ =>
    ((rotorEig β Real.pi n) ^ T : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ)))
  have hneg : (∑' n : ℤ, ((rotorEig β Real.pi (1 - n)) ^ T : ℂ) *
        Complex.exp (Complex.I * ((1 - n : ℤ) : ℂ) * (Real.pi : ℂ))) =
      -(∑' n : ℤ, ((rotorEig β Real.pi n) ^ T : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ))) := by
    rw [← tsum_neg]
    congr 1; ext n
    rw [rotorEig_pi_symm β n]
    have hexp : Complex.exp (Complex.I * ((1 - n : ℤ) : ℂ) * (Real.pi : ℂ)) =
        -Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ)) := by
      have harg : Complex.I * ((1 - n : ℤ) : ℂ) * (Real.pi : ℂ) =
          Complex.I * (n : ℂ) * (Real.pi : ℂ) + (Real.pi : ℂ) * Complex.I +
            (-n : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_pi_mul_I, mul_neg_one]
    rw [hexp, mul_neg]
  have heq : -(∑' n : ℤ, ((rotorEig β Real.pi n) ^ T : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ))) =
      ∑' n : ℤ, ((rotorEig β Real.pi n) ^ T : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ)) := by
    rw [← hneg]; exact hsym
  linear_combination (1 / 2 : ℂ) * heq.symm

/-! ## Part 2: Winding Number, Finite-`T` Sector Decomposition, and `2π`-Periodicity in `γ` -/

/-- Total winding number of a discrete-time rotor path `φ : Fin (T + 1) → ℝ` with unwrapped
step shifts `k : Fin T → ℤ`: `Q = (∑ t, (φ (t+1) - φ t + 2 π k t)) / (2 π)`. -/
def pathWinding {T : ℕ} (φ : Fin (T + 1) → ℝ) (k : Fin T → ℤ) : ℝ :=
  (∑ t : Fin T, (φ t.succ - φ t.castSucc + 2 * Real.pi * (k t : ℝ))) / (2 * Real.pi)

/-- Telescoping formula: `pathWinding φ k = (φ (Fin.last T) - φ 0) / (2 π) + ∑ t, k t`. -/
theorem pathWinding_eq_endpoint_diff {T : ℕ} (φ : Fin (T + 1) → ℝ) (k : Fin T → ℤ) :
    pathWinding φ k = (φ (Fin.last T) - φ 0) / (2 * Real.pi) + ∑ t : Fin T, (k t : ℝ) := by
  unfold pathWinding
  rw [Finset.sum_add_distrib, sum_fin_succ_sub_castSucc, ← Finset.mul_sum, add_div,
    mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]

/-- Exact integrality characterization: `pathWinding φ k` is an integer iff the endpoint
difference `φ (Fin.last T) - φ 0` is an integer multiple of `2 π`. -/
theorem pathWinding_isInt_iff {T : ℕ} (φ : Fin (T + 1) → ℝ) (k : Fin T → ℤ) :
    (∃ q : ℤ, pathWinding φ k = (q : ℝ)) ↔
      ∃ m : ℤ, φ (Fin.last T) - φ 0 = 2 * Real.pi * (m : ℝ) := by
  rw [pathWinding_eq_endpoint_diff]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q - ∑ t : Fin T, k t, ?_⟩
    have h1 : (φ (Fin.last T) - φ 0) / (2 * Real.pi) = ((q - ∑ t : Fin T, k t : ℤ) : ℝ) := by
      push_cast; linarith
    rwa [div_eq_iff h2pi, mul_comm] at h1
  · rintro ⟨m, hm⟩
    refine ⟨m + ∑ t : Fin T, k t, ?_⟩
    rw [hm, mul_div_cancel_left₀ _ h2pi]; push_cast; ring

/-- Periodic paths (`φ (Fin.last T) = φ 0`) always have integer winding number. -/
theorem pathWinding_periodic_isInt {T : ℕ} {φ : Fin (T + 1) → ℝ} (hper : φ (Fin.last T) = φ 0)
    (k : Fin T → ℤ) : ∃ q : ℤ, pathWinding φ k = (q : ℝ) :=
  (pathWinding_isInt_iff φ k).mpr ⟨0, by simp [hper]⟩

/-- **Exact Poisson-summation shifted-integer sector decomposition for fixed BC**
(`β > 0, T ≥ 1, γ Δ : ℝ`):
`ZFix β γ Δ T = ∑' q : ℤ, rotorWeight β T (q + Δ / (2 π)) * exp(i γ (q + Δ / (2 π)))`. -/
theorem ZFix_eq_tsum_shifted_sectors {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (γ Δ : ℝ) :
    ZFix β γ Δ T =
      ∑' q : ℤ, (rotorWeight β T ((q : ℝ) + Δ / (2 * Real.pi)) : ℂ) *
        Complex.exp (Complex.I * (γ : ℂ) * ((((q : ℝ) + Δ / (2 * Real.pi) : ℝ) : ℂ))) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  let ν : ℝ := γ / (2 * Real.pi)
  let δ : ℝ := Δ / (2 * Real.pi)
  let aR : ℝ := (T : ℝ) / (2 * Real.pi * β)
  have haR : 0 < aR := by positivity
  have ha : 0 < (aR : ℂ).re := by rw [Complex.ofReal_re]; exact haR
  let b : ℂ := ((aR * ν : ℝ) : ℂ) + Complex.I * (δ : ℂ)
  have hpois := Complex.tsum_exp_neg_quadratic ha b
  -- Multiply both sides by `(1 / √(2 π β))^T * exp(-(T / (2 β)) ν²)`
  let C0 : ℂ := (((1 / Real.sqrt (2 * Real.pi * β)) ^ T * Real.exp (-((T : ℝ) / (2 * β)) * ν ^ 2) : ℝ) : ℂ)
  have hmul := congrArg (C0 * ·) hpois
  rw [← tsum_mul_left, ← mul_assoc, ← tsum_mul_left] at hmul
  -- Simplify LHS to `ZFix β γ Δ T`
  have hL : (∑' n : ℤ, C0 * Complex.exp (-(Real.pi : ℂ) * (aR : ℂ) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * b * (n : ℂ))) = ZFix β γ Δ T := by
    unfold ZFix
    congr 1; ext n
    unfold rotorEig
    rw [← Complex.ofReal_pow, mul_pow, ← Real.exp_natCast_mul]
    dsimp only [C0]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
    have hEqL : ∀ (A x1 x2 y1 y2 : ℂ), x1 + x2 = y1 + y2 →
        A * Complex.exp x1 * Complex.exp x2 = A * Complex.exp y1 * Complex.exp y2 := by
      intro A x1 x2 y1 y2 h
      rw [mul_assoc A, mul_assoc A, ← Complex.exp_add, ← Complex.exp_add, h]
    refine hEqL _ _ _ _ _ ?_
    dsimp only [aR, b, ν, δ]
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp [hβC, hpiC]
    ring
  -- Simplify RHS to `∑' q, rotorWeight β T (q + δ) * exp(i γ (q + δ))` using `q ↦ -q`
  have hpow : (1 : ℂ) / (aR : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi * β / (T : ℝ)) : ℝ) : ℂ) := by
    have h1 : (aR : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt ((T : ℝ) / (2 * Real.pi * β)) := by
      rw [← Real.sqrt_eq_rpow]
    have h2 : (aR : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt ((T : ℝ) / (2 * Real.pi * β)) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow haR.le, h1]
    rw [h2, ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [Real.sqrt_div hTpos.le, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi * β)]
    field_simp [(Real.sqrt_pos.mpr hTpos).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * β)).ne']
  have hR : (∑' q : ℤ, C0 * (1 / (aR : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) / (aR : ℂ) * ((q : ℂ) + Complex.I * b) ^ 2)) =
      ∑' q : ℤ, (rotorWeight β T ((q : ℝ) + Δ / (2 * Real.pi)) : ℂ) *
        Complex.exp (Complex.I * (γ : ℂ) * ((((q : ℝ) + Δ / (2 * Real.pi) : ℝ) : ℂ))) := by
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun q => ?_
    rw [hpow]
    unfold rotorWeight
    dsimp only [C0, Equiv.neg_apply]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
    have hEqR : ∀ (A B x1 x2 y1 y2 : ℂ), x1 + x2 = y1 + y2 →
        A * Complex.exp x1 * B * Complex.exp x2 = A * B * Complex.exp y1 * Complex.exp y2 := by
      intro A B x1 x2 y1 y2 h
      calc A * Complex.exp x1 * B * Complex.exp x2
          = (A * B) * (Complex.exp x1 * Complex.exp x2) := by ring
        _ = (A * B) * Complex.exp (x1 + x2) := by rw [← Complex.exp_add]
        _ = (A * B) * Complex.exp (y1 + y2) := by rw [h]
        _ = (A * B) * (Complex.exp y1 * Complex.exp y2) := by rw [Complex.exp_add]
        _ = A * B * Complex.exp y1 * Complex.exp y2 := by ring
    refine hEqR _ _ _ _ _ _ ?_
    dsimp only [aR, b, ν, δ]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [Equiv.neg_apply]
    push_cast
    field_simp [hTC, hβC, hpiC]
    ring_nf
    rw [hI4, hI3, Complex.I_sq]
    ring
  rw [hL, hR] at hmul
  exact hmul

/-- **Exact finite-`T` integer sector decomposition for periodic BC** (`β > 0, T ≥ 1, γ : ℝ`):
`(ZPer β γ T : ℂ) = ∑' q : ℤ, rotorWeight β T q * exp(i γ q)`. -/
theorem ZPer_eq_tsum_sectors {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (γ : ℝ) :
    (ZPer β γ T : ℂ) =
      ∑' q : ℤ, (rotorWeight β T (q : ℝ) : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) := by
  have h := ZFix_eq_tsum_shifted_sectors hβ hT γ 0
  have hL : ZFix β γ 0 T = (ZPer β γ T : ℂ) := by
    unfold ZFix ZPer
    rw [Complex.ofReal_tsum]
    congr 1; ext n; simp
  rw [hL] at h
  simpa using h

/-- Periodic BC is strictly `2π`-periodic in `γ`: `ZPer β (γ + 2 π) T = ZPer β γ T`. -/
theorem ZPer_periodic_gamma (β γ : ℝ) (T : ℕ) :
    ZPer β (γ + 2 * Real.pi) T = ZPer β γ T := by
  unfold ZPer
  simp_rw [rotorEig_shift_two_pi]
  exact Equiv.tsum_eq (Equiv.addRight (-1 : ℤ)) (fun n : ℤ => (rotorEig β γ n) ^ T)

/-- Fixed BC obeys exact Floquet quasi-periodicity in `γ`:
`ZFix β (γ + 2 π) Δ T = exp(i Δ) * ZFix β γ Δ T`. -/
theorem ZFix_shift_gamma (β γ Δ : ℝ) (T : ℕ) :
    ZFix β (γ + 2 * Real.pi) Δ T = Complex.exp (Complex.I * (Δ : ℂ)) * ZFix β γ Δ T := by
  unfold ZFix
  rw [← tsum_mul_left]
  rw [← Equiv.tsum_eq (Equiv.addRight (1 : ℤ))]
  congr 1; ext n
  dsimp only [Equiv.coe_addRight]
  rw [rotorEig_shift_two_pi, add_sub_cancel_right]
  have hexp : Complex.exp (Complex.I * ((n + 1 : ℤ) : ℂ) * (Δ : ℂ)) =
      Complex.exp (Complex.I * (Δ : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * (Δ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Fixed BC is `2π`-periodic in `γ` (for `β > 0, T ≥ 1`) **if and only if** `Δ ∈ 2 π ℤ`. -/
theorem ZFix_periodic_gamma_iff {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (Δ : ℝ) :
    (∀ γ : ℝ, ZFix β (γ + 2 * Real.pi) Δ T = ZFix β γ Δ T) ↔
      ∃ m : ℤ, Δ = 2 * Real.pi * (m : ℝ) := by
  constructor
  · intro hper
    have h0 := hper 0
    rw [ZFix_shift_gamma] at h0
    -- At `γ = 0`, Poisson summation shows `ZFix β 0 Δ T = ∑' q, rotorWeight β T (q + Δ/(2π)) > 0`!
    have hZ0_pos : 0 < (ZFix β 0 Δ T).re := by
      rw [ZFix_eq_tsum_shifted_sectors hβ hT 0 Δ]
      have hreal : (∑' q : ℤ, (rotorWeight β T ((q : ℝ) + Δ / (2 * Real.pi)) : ℂ) *
            Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (((q : ℝ) + Δ / (2 * Real.pi) : ℝ) : ℂ))) =
          ((∑' q : ℤ, rotorWeight β T ((q : ℝ) + Δ / (2 * Real.pi)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        congr 1; ext q; simp
      rw [hreal, Complex.ofReal_re]
      exact lt_of_lt_of_le (rotorWeight_pos hβ hT ((0 : ℤ) + Δ / (2 * Real.pi)))
        ((summable_rotorWeight hβ hT (Δ / (2 * Real.pi))).le_tsum 0
          (fun _ _ => (rotorWeight_pos hβ hT _).le))
    have hZ0_ne : ZFix β 0 Δ T ≠ 0 := fun h => by rw [h, Complex.zero_re] at hZ0_pos; exact lt_irrefl 0 hZ0_pos
    have hexp1 : Complex.exp (Complex.I * (Δ : ℂ)) = 1 := by
      have : (Complex.exp (Complex.I * (Δ : ℂ)) - 1) * ZFix β 0 Δ T = 0 := by linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hZ0_ne)
    rw [Complex.exp_eq_one_iff] at hexp1
    obtain ⟨m, hm⟩ := hexp1
    refine ⟨m, ?_⟩
    have hm' : Complex.I * (Δ : ℂ) = Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := by
      rw [hm]; push_cast; ring
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hm')
  · rintro ⟨m, rfl⟩ γ
    rw [ZFix_shift_gamma]
    have hexp1 : Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp1, one_mul]

/-- Shift law for open BC under `γ ↦ γ + 2 π`: shifts the Fourier overlap sequence by `+1`. -/
theorem ZOpen_shift_gamma (β γ : ℝ) (c : ℤ → ℂ) (T : ℕ) :
    ZOpen β (γ + 2 * Real.pi) c T = ZOpen β γ (fun n => c (n + 1)) T := by
  unfold ZOpen
  simp_rw [rotorEig_shift_two_pi]
  rw [← Equiv.tsum_eq (Equiv.addRight (1 : ℤ))]
  congr 1; ext n; dsimp only [Equiv.coe_addRight]; rw [add_sub_cancel_right]

/-- Exact Gaussian Fourier transform of `rotorWeight β T Q`:
`∫ Q : ℝ, rotorWeight β T Q * exp(i (γ - 2 π n) Q) = (rotorEig β γ n)^T` (`β > 0, T ≥ 1`). -/
theorem integral_rotorWeight_cexp {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (γ : ℝ) (n : ℤ) :
    ∫ Q : ℝ, (rotorWeight β T Q : ℂ) *
        Complex.exp (Complex.I * ((γ - 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (Q : ℂ)) =
      ((rotorEig β γ n) ^ T : ℂ) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  let bR : ℝ := 2 * Real.pi ^ 2 * β / (T : ℝ)
  have hbR : 0 < bR := by positivity
  have hb : 0 < (bR : ℂ).re := by rw [Complex.ofReal_re]; exact hbR
  let t : ℝ := γ - 2 * Real.pi * (n : ℝ)
  have hrew : ∫ Q : ℝ, (rotorWeight β T Q : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (Q : ℂ)) =
      (((1 / Real.sqrt (2 * Real.pi * β)) ^ T * Real.sqrt (2 * Real.pi * β / (T : ℝ)) : ℝ) : ℂ) *
        ∫ Q : ℝ, Complex.exp (Complex.I * (t : ℂ) * (Q : ℂ)) *
          Complex.exp (-(bR : ℂ) * (Q : ℂ) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Q => ?_)
    dsimp only [rotorWeight, bR]
    push_cast
    ring
  rw [hrew, fourierIntegral_gaussian hb (t : ℂ)]
  have hpow : ((Real.pi : ℂ) / (bR : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt ((T : ℝ) / (2 * Real.pi * β)) : ℝ) : ℂ) := by
    have hpos : 0 ≤ (T : ℝ) / (2 * Real.pi * β) := by positivity
    rw [show ((Real.pi : ℂ) / (bR : ℂ)) = (((T : ℝ) / (2 * Real.pi * β) : ℝ) : ℂ) by
          dsimp only [bR]; push_cast
          have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
          have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
          have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          field_simp [hTC, hβC, hpiC],
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hpos, ← Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-(t : ℂ) ^ 2 / (4 * (bR : ℂ))) =
      ((Real.exp (-((T : ℝ) / (2 * β)) * ((n : ℝ) - γ / (2 * Real.pi)) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1; dsimp only [bR, t]
    have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp [hTC, hβC, hpiC]; ring
  rw [hpow, hexp]
  unfold rotorEig
  rw [← Complex.ofReal_pow, mul_pow, ← Real.exp_natCast_mul]
  have hsqrt_cancel : Real.sqrt (2 * Real.pi * β / (T : ℝ)) * Real.sqrt ((T : ℝ) / (2 * Real.pi * β)) = 1 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * β / (T : ℝ))]
    have h1 : 2 * Real.pi * β / (T : ℝ) * ((T : ℝ) / (2 * Real.pi * β)) = 1 := by
      field_simp [hTpos.ne', hβ.ne', Real.pi_ne_zero]
    rw [h1, Real.sqrt_one]
  have h1 : (((1 / Real.sqrt (2 * Real.pi * β)) ^ T * Real.sqrt (2 * Real.pi * β / (T : ℝ)) : ℝ) : ℂ) *
      (((Real.sqrt ((T : ℝ) / (2 * Real.pi * β)) : ℝ) : ℂ) *
        ((Real.exp (-((T : ℝ) / (2 * β)) * ((n : ℝ) - γ / (2 * Real.pi)) ^ 2) : ℝ) : ℂ)) =
      (((1 / Real.sqrt (2 * Real.pi * β)) ^ T *
          (Real.sqrt (2 * Real.pi * β / (T : ℝ)) * Real.sqrt ((T : ℝ) / (2 * Real.pi * β))) *
          Real.exp (-((T : ℝ) / (2 * β)) * ((n : ℝ) - γ / (2 * Real.pi)) ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, hsqrt_cancel, mul_one]
  push_cast
  congr 2; ring

/-- **Exact continuous winding-number integral representation of open BC**
(`β > 0, T ≥ 1`, summable overlaps `c : ℤ → ℂ`):
`ZOpen β γ c T = ∫ Q : ℝ, rotorWeight β T Q * exp(i γ Q) * (∑' n, c n * exp(-i 2 π n Q))`. -/
theorem ZOpen_eq_continuous_integral {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (γ : ℝ)
    {c : ℤ → ℂ} (hc : Summable (fun n : ℤ => ‖c n‖)) :
    ZOpen β γ c T =
      ∫ Q : ℝ, (rotorWeight β T Q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (Q : ℂ)) *
        (∑' n : ℤ, c n * Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (Q : ℂ))) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hint_w : Integrable (fun Q : ℝ => rotorWeight β T Q) volume := by
    unfold rotorWeight
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi ^ 2 * β / (T : ℝ))).const_mul _
  let F : ℤ → ℝ → ℂ := fun n Q =>
    c n * ((rotorWeight β T Q : ℂ) *
      Complex.exp (Complex.I * ((γ - 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (Q : ℂ)))
  have hF_meas : ∀ n : ℤ, AEStronglyMeasurable (F n) volume := fun n =>
    (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_rotorWeight β T)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).aestronglyMeasurable
  have hF_norm : ∀ n : ℤ, ∀ Q : ℝ, ‖F n Q‖ = ‖c n‖ * rotorWeight β T Q := by
    intro n Q
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rotorWeight_pos hβ hT Q).le,
      show Complex.I * ((γ - 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (Q : ℂ) =
        (((γ - 2 * Real.pi * (n : ℝ)) * Q : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hswap : ∫ Q : ℝ, (∑' n : ℤ, F n Q) = ∑' n : ℤ, ∫ Q : ℝ, F n Q := by
    refine MeasureTheory.integral_tsum hF_meas ?_
    have heq : ∀ n : ℤ, ∫⁻ Q : ℝ, ‖F n Q‖ₑ ∂volume =
        ENNReal.ofReal (‖c n‖ * ∫ Q : ℝ, rotorWeight β T Q) := by
      intro n
      have h1 : (fun Q : ℝ => ‖F n Q‖ₑ) = fun Q => ENNReal.ofReal (‖c n‖ * rotorWeight β T Q) := by
        ext Q; rw [← ofReal_norm, hF_norm n Q]
      rw [h1, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint_w.const_mul ‖c n‖)
        (Filter.Eventually.of_forall fun Q => mul_nonneg (norm_nonneg _) (rotorWeight_pos hβ hT Q).le),
        MeasureTheory.integral_const_mul]
    simp_rw [heq]
    have hsum : Summable (fun n : ℤ => ‖c n‖ * ∫ Q : ℝ, rotorWeight β T Q) :=
      hc.mul_right _
    have hnn : ∀ n : ℤ, 0 ≤ ‖c n‖ * ∫ Q : ℝ, rotorWeight β T Q := fun n =>
      mul_nonneg (norm_nonneg _) (MeasureTheory.integral_nonneg fun Q => (rotorWeight_pos hβ hT Q).le)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact ENNReal.ofReal_ne_top
  have hRHS_eq : (∑' n : ℤ, ∫ Q : ℝ, F n Q) = ZOpen β γ c T := by
    unfold ZOpen
    congr 1; ext n
    dsimp only [F]
    rw [MeasureTheory.integral_const_mul, integral_rotorWeight_cexp hβ hT γ n]
  rw [← hRHS_eq, ← hswap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Q => ?_)
  dsimp only [F]
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hexp : Complex.exp (Complex.I * ((γ - 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (Q : ℂ)) =
      Complex.exp (Complex.I * (γ : ℂ) * (Q : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (Q : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- For any `β > 0`, `T ≥ 1`, and summable overlaps `c : ℤ → ℂ`, the open-boundary amplitude
decays to `0` as `γ → +∞`. -/
theorem tendsto_ZOpen_atTop_gamma {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T)
    {c : ℤ → ℂ} (hc : Summable (fun n : ℤ => ‖c n‖)) :
    Tendsto (fun γ : ℝ => ZOpen β γ c T) atTop (𝓝 0) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  -- Dominated convergence for `tsum` on `ℤ`: each term `c n * λ_n(β, γ)^T → 0` as `γ → +∞`,
  -- dominated by `‖c n‖ * (1 / √(2 π β))^T`!
  let M : ℝ := (1 / Real.sqrt (2 * Real.pi * β)) ^ T
  have hM : 0 ≤ M := by positivity
  have hdom : ∀ γ : ℝ, ∀ n : ℤ, ‖c n * ((rotorEig β γ n) ^ T : ℂ)‖ ≤ ‖c n‖ * M := by
    intro γ n
    rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (rotorEig_pos hβ γ n).le T)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold rotorEig
    dsimp only [M]
    rw [mul_pow]
    have hexp_le : (Real.exp (-(1 / (2 * β)) * ((n : ℝ) - γ / (2 * Real.pi)) ^ 2)) ^ T ≤ 1 := by
      refine pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [div_pos one_pos (by positivity : 0 < 2 * β)]) (sq_nonneg _)
    nlinarith [pow_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg (2 * Real.pi * β))) T]
  have hpt : ∀ n : ℤ, Tendsto (fun γ : ℝ => c n * ((rotorEig β γ n) ^ T : ℂ)) atTop (𝓝 0) := by
    intro n
    have hlin : Tendsto (fun γ : ℝ => (n : ℝ) - γ / (2 * Real.pi)) atTop atBot := by
      have h1 : Tendsto (fun γ : ℝ => γ / (2 * Real.pi)) atTop atTop :=
        tendsto_id.atTop_div_const (by positivity)
      have h2 := tendsto_neg_atTop_atBot.comp h1
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot h2
    have hsq : Tendsto (fun γ : ℝ => ((n : ℝ) - γ / (2 * Real.pi)) ^ 2) atTop atTop := by
      have hneg : Tendsto (fun γ : ℝ => -((n : ℝ) - γ / (2 * Real.pi))) atTop atTop :=
        tendsto_neg_atBot_atTop.comp hlin
      have h2 := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hneg
      refine h2.congr fun γ => by dsimp only [Function.comp_def]; ring
    have hexp : Tendsto (fun γ : ℝ => Real.exp (-(1 / (2 * β)) * ((n : ℝ) - γ / (2 * Real.pi)) ^ 2))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith [div_pos one_pos (by positivity : 0 < 2 * β)]) hsq)
    have hpow : Tendsto (fun γ : ℝ => (rotorEig β γ n) ^ T) atTop (𝓝 0) := by
      have h1 := (hexp.const_mul (1 / Real.sqrt (2 * Real.pi * β))).pow T
      have hTne : T ≠ 0 := by omega
      simpa [rotorEig, zero_pow hTne] using h1
    have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hpow
    simpa [Function.comp_def] using hC.const_mul (c n)
  have hsum_lim := tendsto_tsum_of_dominated_convergence (hc.mul_right M) hpt
    (Filter.Eventually.of_forall hdom)
  simpa [ZOpen] using hsum_lim

/-- **No nonzero `2π`-periodic open-boundary amplitude exists (`β > 0, T ≥ 1`, summable `c`):**
`ZOpen β · c T` is `2π`-periodic in `γ` if and only if it vanishes identically for all `γ : ℝ`. -/
theorem ZOpen_periodic_gamma_iff_zero {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T)
    {c : ℤ → ℂ} (hc : Summable (fun n : ℤ => ‖c n‖)) :
    (∀ γ : ℝ, ZOpen β (γ + 2 * Real.pi) c T = ZOpen β γ c T) ↔
      ∀ γ : ℝ, ZOpen β γ c T = 0 := by
  constructor
  · intro hper γ
    have hshift : ∀ k : ℕ, ZOpen β (γ + 2 * Real.pi * (k : ℝ)) c T = ZOpen β γ c T := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, hper, ih]
    have hseq : Tendsto (fun k : ℕ => γ + 2 * Real.pi * (k : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ => 2 * Real.pi * (k : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
      exact tendsto_atTop_add_const_left atTop γ h1
    have hlim0 : Tendsto (fun k : ℕ => ZOpen β (γ + 2 * Real.pi * (k : ℝ)) c T) atTop (𝓝 0) :=
      (tendsto_ZOpen_atTop_gamma hβ hT hc).comp hseq
    have hconst : Tendsto (fun k : ℕ => ZOpen β (γ + 2 * Real.pi * (k : ℝ)) c T) atTop (𝓝 (ZOpen β γ c T)) := by
      simp_rw [hshift]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hconst hlim0
  · intro hz γ
    rw [hz, hz]

/-- Explicit non-periodic witness for open BC: constant boundary wave functions `ψ_L = ψ_R = 1`
(`c n = if n = 0 then 1 else 0`) give `ZOpen β (2 π) c T ≠ ZOpen β 0 c T` for all `β > 0, T ≥ 1`. -/
theorem ZOpen_const_not_periodic {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) :
    let c0 : ℤ → ℂ := fun n => if n = 0 then 1 else 0
    ZOpen β (2 * Real.pi) c0 T ≠ ZOpen β 0 c0 T := by
  intro c0
  have hval : ∀ γ : ℝ, ZOpen β γ c0 T = ((rotorEig β γ 0) ^ T : ℂ) := by
    intro γ; unfold ZOpen; dsimp only [c0]
    have hrew : (fun n : ℤ => (if n = 0 then (1 : ℂ) else 0) * ((rotorEig β γ n) ^ T : ℂ)) =
        fun n => if n = 0 then ((rotorEig β γ 0) ^ T : ℂ) else 0 := by
      ext n; split_ifs with h <;> simp [h]
    rw [hrew, tsum_ite_eq]
  rw [hval, hval]
  intro heq
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at heq
  have hR : (rotorEig β (2 * Real.pi) 0) ^ T = (rotorEig β 0 0) ^ T := Complex.ofReal_injective heq
  have hlt : rotorEig β (2 * Real.pi) 0 < rotorEig β 0 0 := by
    unfold rotorEig
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
      (div_pos one_pos (Real.sqrt_pos.mpr (by positivity)))
    rw [div_self (by positivity : (2 * Real.pi : ℝ) ≠ 0), zero_div]
    have hpos : 0 < 1 / (2 * β) := by positivity
    push_cast; nlinarith
  have hpow_lt : (rotorEig β (2 * Real.pi) 0) ^ T < (rotorEig β 0 0) ^ T :=
    pow_lt_pow_left₀ hlt (rotorEig_pos hβ (2 * Real.pi) 0).le (by omega)
  linarith

/-! ## Part 3: Effective Vertex Phase `ξ` from 2-Point (`m = 1`) and 4-Point (`m = 2, 0`) Insertions -/

/-- Symmetric Dirichlet kernel `D_N(x) = ∑_{q = -N}^{N} exp(i x q)`. -/
def dirichletKernel (N : ℕ) (x : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp (Complex.I * (x : ℂ) * (q : ℂ))

/-- First moment `S_1(N, x) = ∑_{q = -N}^{N} q * exp(i x q)`. -/
def dirichletMom1 (N : ℕ) (x : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (q : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (q : ℂ))

/-- Second moment `S_2(N, x) = ∑_{q = -N}^{N} q² * exp(i x q)`. -/
def dirichletMom2 (N : ℕ) (x : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (q : ℂ) ^ 2 * Complex.exp (Complex.I * (x : ℂ) * (q : ℂ))

/-- Periodic truncated partition function with symmetric cutoff `|q| ≤ N` and combined angle `θ + α`. -/
def ZPerTrunc (β θ α : ℝ) (T N : ℕ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (rotorWeight β T (q : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ))

/-- Periodic truncated `m`-winding chiral insertion numerator (`m = 1` for 2-pt, `m = 2` for 4-pt `LL`,
`m = 0` for 4-pt `LR`): `∑_{|q| ≤ N} rotorWeight β T (q - m) * exp(i (θ q + α (q - m)))`. -/
def MPerTrunc (β θ α : ℝ) (T N : ℕ) (m : ℤ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (rotorWeight β T ((q - m : ℤ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((θ : ℂ) * (q : ℂ) + (α : ℂ) * ((q - m : ℤ) : ℂ)))

/-- Periodic truncated `m`-winding normalized expectation ratio `MPerTrunc / ZPerTrunc`. -/
def APerTrunc (β θ α : ℝ) (T N : ℕ) (m : ℤ) : ℂ :=
  MPerTrunc β θ α T N m / ZPerTrunc β θ α T N

/-- Periodic untruncated `m`-winding chiral insertion numerator. -/
def MPerFull (β θ α : ℝ) (T : ℕ) (m : ℤ) : ℂ :=
  ∑' q : ℤ, (rotorWeight β T ((q - m : ℤ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ : ℂ) * (q : ℂ) + (α : ℂ) * ((q - m : ℤ) : ℂ)))

/-- Periodic untruncated `m`-winding normalized expectation ratio `MPerFull / ZPer`. -/
def APerFull (β θ α : ℝ) (T : ℕ) (m : ℤ) : ℂ :=
  MPerFull β θ α T m / (ZPer β (θ + α) T : ℂ)

/-- Fixed-boundary truncated partition function (`Δ = φ' - φ`, `δ = Δ / (2 π)`). -/
def ZFixTrunc (β θ α Δ : ℝ) (T N : ℕ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (rotorWeight β T ((q : ℝ) + Δ / (2 * Real.pi)) : ℂ) *
      Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + Δ / (2 * Real.pi) : ℝ) : ℂ))

/-- Fixed-boundary truncated `m`-winding chiral insertion numerator. -/
def MFixTrunc (β θ α Δ : ℝ) (T N : ℕ) (m : ℤ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (rotorWeight β T (((q - m : ℤ) : ℝ) + Δ / (2 * Real.pi)) : ℂ) *
      Complex.exp (Complex.I * ((θ : ℂ) * (((q : ℝ) + Δ / (2 * Real.pi) : ℝ) : ℂ) +
        (α : ℂ) * ((((q - m : ℤ) : ℝ) + Δ / (2 * Real.pi) : ℝ) : ℂ)))

/-- Fixed-boundary truncated `m`-winding normalized expectation ratio. -/
def AFixTrunc (β θ α Δ : ℝ) (T N : ℕ) (m : ℤ) : ℂ :=
  MFixTrunc β θ α Δ T N m / ZFixTrunc β θ α Δ T N

/-- Fixed-boundary untruncated `m`-winding chiral insertion numerator. -/
def MFixFull (β θ α Δ : ℝ) (T : ℕ) (m : ℤ) : ℂ :=
  ∑' q : ℤ, (rotorWeight β T (((q - m : ℤ) : ℝ) + Δ / (2 * Real.pi)) : ℂ) *
    Complex.exp (Complex.I * ((θ : ℂ) * (((q : ℝ) + Δ / (2 * Real.pi) : ℝ) : ℂ) +
      (α : ℂ) * ((((q - m : ℤ) : ℝ) + Δ / (2 * Real.pi) : ℝ) : ℂ)))

/-- Fixed-boundary untruncated `m`-winding normalized expectation ratio. -/
def AFixFull (β θ α Δ : ℝ) (T : ℕ) (m : ℤ) : ℂ :=
  MFixFull β θ α Δ T m / ZFix β (θ + α) Δ T

/-- Open-boundary untruncated `m`-winding chiral insertion numerator (continuous winding shift
`Q ↦ Q - m` with `1`-periodic overlap kernel `W(2 π Q) = ∑' n, c n * exp(-i 2 π n Q)`). -/
def MOpenFull (β θ α : ℝ) (c : ℤ → ℂ) (T : ℕ) (m : ℤ) : ℂ :=
  ∫ Q : ℝ, (rotorWeight β T (Q - (m : ℝ)) : ℂ) *
    Complex.exp (Complex.I * ((θ : ℂ) * (Q : ℂ) + (α : ℂ) * ((Q - (m : ℝ) : ℝ) : ℂ))) *
    (∑' n : ℤ, c n * Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (Q : ℂ)))

/-- Open-boundary untruncated `m`-winding normalized expectation ratio. -/
def AOpenFull (β θ α : ℝ) (c : ℤ → ℂ) (T : ℕ) (m : ℤ) : ℂ :=
  MOpenFull β θ α c T m / ZOpen β (θ + α) c T

/-- Open-boundary truncated partition function for constant boundary states `ψ_L = ψ_R = 1`
(`W_{R,L} ≡ 1`): integrates `δ ∈ [-1/2, 1/2]` and sums integer shifts `|q| ≤ N`. -/
def ZOpen1Trunc (β θ α : ℝ) (T N : ℕ) : ℂ :=
  ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (rotorWeight β T ((q : ℝ) + δ) : ℂ) *
        Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ))

/-- Open-boundary truncated `m`-winding numerator for constant boundary states `ψ_L = ψ_R = 1`. -/
def MOpen1Trunc (β θ α : ℝ) (T N : ℕ) (m : ℤ) : ℂ :=
  ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (rotorWeight β T (((q - m : ℤ) : ℝ) + δ) : ℂ) *
        Complex.exp (Complex.I * ((θ : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ) +
          (α : ℂ) * ((((q - m : ℤ) : ℝ) + δ : ℝ) : ℂ)))

/-- Open-boundary truncated `m`-winding normalized expectation ratio for constant boundary states. -/
def AOpen1Trunc (β θ α : ℝ) (T N : ℕ) (m : ℤ) : ℂ :=
  MOpen1Trunc β θ α T N m / ZOpen1Trunc β θ α T N

/-! ### 3.1 Order 1 (`N → ∞` first, then `T → ∞`) and Untruncated Amplitudes: `ξ = θ` -/

lemma MPerFull_eq_cexp_mul_ZPer {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (θ α : ℝ) (m : ℤ) :
    MPerFull β θ α T m = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * (ZPer β (θ + α) T : ℂ) := by
  rw [ZPer_eq_tsum_sectors hβ hT (θ + α), ← tsum_mul_left]
  unfold MPerFull
  rw [← Equiv.tsum_eq (Equiv.addRight m)]
  congr 1; ext q
  dsimp only [Equiv.coe_addRight]
  rw [add_sub_cancel_right]
  have hexp : Complex.exp (Complex.I * ((θ : ℂ) * ((q + m : ℤ) : ℂ) + (α : ℂ) * (q : ℂ))) =
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- **Periodic untruncated expectation (`β > 0, T ≥ 1`):** exact `ξ = θ` for all `θ, α : ℝ, m : ℤ`:
`APerFull β θ α T m = exp(i m θ)` (so 2-pt `m = 1` gives `exp(i θ)`, 4-pt `LL` `m = 2` gives
`exp(2 i θ) = (APerFull ... 1)^2`, and 4-pt `LR` `m = 0` gives `1`). -/
theorem APerFull_eq_cexp_theta {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (θ α : ℝ) (m : ℤ) :
    APerFull β θ α T m = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  unfold APerFull
  rw [MPerFull_eq_cexp_mul_ZPer hβ hT θ α m]
  have hZ : (ZPer β (θ + α) T : ℂ) ≠ 0 := by exact_mod_cast (ZPer_pos hβ (θ + α) hT).ne'
  exact mul_div_cancel_right₀ _ hZ

/-- **Order 1 (`N → ∞` first at fixed `T ≥ 1`, `β > 0`) for periodic BC:**
`APerTrunc β θ α T N m → exp(i m θ)` as `N → ∞` (hence the iterated Order-1 limit is `exp(i m θ)`,
i.e. `ξ = θ`). -/
theorem tendsto_APerTrunc_atTop_N {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (θ α : ℝ) (m : ℤ) :
    Tendsto (fun N : ℕ => APerTrunc β θ α T N m) atTop
      (𝓝 (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) := by
  have hsZ : Summable (fun q : ℤ => (rotorWeight β T (q : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ))) := by
    refine Summable.of_norm ?_
    refine (summable_rotorWeight hβ hT 0).congr fun q => ?_
    rw [add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rotorWeight_pos hβ hT _).le,
      show Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ) = (((θ + α) * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsM : Summable (fun q : ℤ => (rotorWeight β T ((q - m : ℤ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((θ : ℂ) * (q : ℂ) + (α : ℂ) * ((q - m : ℤ) : ℂ)))) := by
    refine Summable.of_norm ?_
    refine (summable_rotorWeight hβ hT (-(m : ℝ))).congr fun q => ?_
    have hq : ((q - m : ℤ) : ℝ) = (q : ℝ) + -(m : ℝ) := by push_cast; ring
    rw [hq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rotorWeight_pos hβ hT _).le,
      show Complex.I * ((θ : ℂ) * (q : ℂ) + (α : ℂ) * ((q - m : ℤ) : ℂ)) =
        ((θ * (q : ℝ) + α * ((q - m : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hZ_lim : Tendsto (fun N : ℕ => ZPerTrunc β θ α T N) atTop (𝓝 (ZPer β (θ + α) T : ℂ)) := by
    rw [ZPer_eq_tsum_sectors hβ hT (θ + α)]
    exact tendsto_sum_Icc_of_summable hsZ
  have hM_lim : Tendsto (fun N : ℕ => MPerTrunc β θ α T N m) atTop (𝓝 (MPerFull β θ α T m)) :=
    tendsto_sum_Icc_of_summable hsM
  have hZne : (ZPer β (θ + α) T : ℂ) ≠ 0 := by exact_mod_cast (ZPer_pos hβ (θ + α) hT).ne'
  have hdiv : Tendsto (fun N : ℕ => MPerTrunc β θ α T N m / ZPerTrunc β θ α T N) atTop
      (𝓝 (MPerFull β θ α T m / (ZPer β (θ + α) T : ℂ))) := hM_lim.div hZ_lim hZne
  rw [← APerFull_eq_cexp_theta hβ hT θ α m]
  exact hdiv

lemma MFixFull_eq_cexp_mul_ZFix {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (θ α Δ : ℝ) (m : ℤ) :
    MFixFull β θ α Δ T m = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * ZFix β (θ + α) Δ T := by
  rw [ZFix_eq_tsum_shifted_sectors hβ hT (θ + α) Δ, ← tsum_mul_left]
  unfold MFixFull
  rw [← Equiv.tsum_eq (Equiv.addRight m)]
  congr 1; ext q
  dsimp only [Equiv.coe_addRight]
  rw [add_sub_cancel_right]
  have hexp : Complex.exp (Complex.I * ((θ : ℂ) * ((((q + m : ℤ) : ℝ) + Δ / (2 * Real.pi) : ℝ) : ℂ) +
      (α : ℂ) * (((q : ℝ) + Δ / (2 * Real.pi) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + Δ / (2 * Real.pi) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- **Fixed-boundary untruncated expectation (`β > 0, T ≥ 1`):** whenever `ZFix β (θ + α) Δ T ≠ 0`,
`AFixFull β θ α Δ T m = exp(i m θ)` (`ξ = θ`). -/
theorem AFixFull_eq_cexp_theta {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (θ α Δ : ℝ) (m : ℤ)
    (hZ : ZFix β (θ + α) Δ T ≠ 0) :
    AFixFull β θ α Δ T m = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  unfold AFixFull
  rw [MFixFull_eq_cexp_mul_ZFix hβ hT θ α Δ m]
  exact mul_div_cancel_right₀ _ hZ

/-- **Fixed-boundary degeneracy at `θ + α = π, Δ = π` (`β > 0, T ≥ 1`):** BOTH numerator
`MFixFull` and denominator `ZFix` vanish identically for all `T ≥ 1`. Pointwise, `AFixFull` hits
Lean's totalized `0 / 0 = 0` (not `exp(i m θ)`), whereas mathematically the singularity is removable
with punctured limit `exp(i m θ)` along `ZFix ≠ 0` (since `MFixFull = exp(i m θ) * ZFix`). -/
theorem AFixFull_zero_over_zero_at_pi_pi {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T)
    {θ α : ℝ} (hsum : θ + α = Real.pi) (m : ℤ) :
    MFixFull β θ α Real.pi T m = 0 ∧ ZFix β (θ + α) Real.pi T = 0 := by
  have hZ : ZFix β (θ + α) Real.pi T = 0 := by rw [hsum]; exact ZFix_eq_zero_at_pi_pi β T
  refine ⟨?_, hZ⟩
  rw [MFixFull_eq_cexp_mul_ZFix hβ hT θ α Real.pi m, hZ, mul_zero]

lemma MOpenFull_eq_cexp_mul_ZOpen {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (θ α : ℝ)
    {c : ℤ → ℂ} (hc : Summable (fun n : ℤ => ‖c n‖)) (m : ℤ) :
    MOpenFull β θ α c T m = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * ZOpen β (θ + α) c T := by
  rw [ZOpen_eq_continuous_integral hβ hT (θ + α) hc, ← MeasureTheory.integral_const_mul]
  unfold MOpenFull
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun Q : ℝ => (rotorWeight β T (Q - (m : ℝ)) : ℂ) *
      Complex.exp (Complex.I * ((θ : ℂ) * (Q : ℂ) + (α : ℂ) * ((Q - (m : ℝ) : ℝ) : ℂ))) *
      (∑' n : ℤ, c n * Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (Q : ℂ))))
    (m : ℝ)
  rw [← hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Q => ?_)
  dsimp only
  rw [add_sub_cancel_right]
  have hW : (∑' n : ℤ, c n * Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * ((Q + (m : ℝ) : ℝ) : ℂ))) =
      ∑' n : ℤ, c n * Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (Q : ℂ)) := by
    congr 1; ext n; congr 1
    have harg : -Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * ((Q + (m : ℝ) : ℝ) : ℂ) =
        -Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (Q : ℂ) +
          ((-(n * m) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hW]
  have hexp : Complex.exp (Complex.I * ((θ : ℂ) * ((Q + (m : ℝ) : ℝ) : ℂ) + (α : ℂ) * (Q : ℂ))) =
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (Q : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- **Open-boundary untruncated expectation (`β > 0, T ≥ 1`, summable `c`):** whenever
`ZOpen β (θ + α) c T ≠ 0`, `AOpenFull β θ α c T m = exp(i m θ)` (`ξ = θ`). -/
theorem AOpenFull_eq_cexp_theta {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (θ α : ℝ)
    {c : ℤ → ℂ} (hc : Summable (fun n : ℤ => ‖c n‖)) (m : ℤ)
    (hZ : ZOpen β (θ + α) c T ≠ 0) :
    AOpenFull β θ α c T m = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  unfold AOpenFull
  rw [MOpenFull_eq_cexp_mul_ZOpen hβ hT θ α hc m]
  exact mul_div_cancel_right₀ _ hZ

/-- **Open-boundary degeneracy (`ZOpen = 0`, `β > 0, T ≥ 1`, summable `c`):** both numerator
`MOpenFull` and denominator `ZOpen` vanish at that `(θ, α, c, T)`. Pointwise, `AOpenFull` hits
Lean's totalized `0 / 0 = 0`; mathematically, isolated zeros of `ZOpen` (e.g. nonzero antisymmetric
`c` at `θ + α = 0`) are removable singularities with punctured limit `exp(i m θ)` (since
`MOpenFull = exp(i m θ) * ZOpen`), whereas when `ZOpen ≡ 0` (e.g. `c ≡ 0`) both vanish identically
everywhere (`0 / 0 = 0` with no punctured limit). -/
theorem AOpenFull_zero_over_zero_of_ZOpen_zero {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (θ α : ℝ)
    {c : ℤ → ℂ} (hc : Summable (fun n : ℤ => ‖c n‖)) (m : ℤ)
    (hZ : ZOpen β (θ + α) c T = 0) :
    MOpenFull β θ α c T m = 0 ∧ ZOpen β (θ + α) c T = 0 := by
  refine ⟨?_, hZ⟩
  rw [MOpenFull_eq_cexp_mul_ZOpen hβ hT θ α hc m, hZ, mul_zero]

/-! ### 3.2 Order 2 (`T → ∞` first at fixed `N`) Away from Dirichlet Zeros: `ξ = -α` -/

lemma tendsto_rotorWeight_ratio_one {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    Tendsto (fun T : ℕ => rotorWeight β T x / rotorWeight β T 0) atTop (𝓝 1) := by
  have hrew : ∀ᶠ T : ℕ in atTop,
      rotorWeight β T x / rotorWeight β T 0 = Real.exp (-(2 * Real.pi ^ 2 * β * x ^ 2) / (T : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact rotorWeight_ratio hβ hT x
  rw [tendsto_congr' hrew]
  have hdiv : Tendsto (fun T : ℕ => -(2 * Real.pi ^ 2 * β * x ^ 2) / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hdiv

/-- **Order 2, Periodic BC away from Dirichlet zeros (`β > 0`, `dirichletKernel N (θ + α) ≠ 0`):**
`APerTrunc β θ α T N m → exp(-i m α)` as `T → ∞` (`ξ = -α`, with cluster factorization for `m = 2`). -/
theorem tendsto_APerTrunc_atTop_T_of_dirichlet_ne_zero {β : ℝ} (hβ : 0 < β) (N : ℕ)
    {θ α : ℝ} (hD : dirichletKernel N (θ + α) ≠ 0) (m : ℤ) :
    Tendsto (fun T : ℕ => APerTrunc β θ α T N m) atTop
      (𝓝 (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)))) := by
  have hZ : Tendsto (fun T : ℕ => ZPerTrunc β θ α T N / (rotorWeight β T 0 : ℂ)) atTop
      (𝓝 (dirichletKernel N (θ + α))) := by
    have hrew : ∀ T : ℕ, ZPerTrunc β θ α T N / (rotorWeight β T 0 : ℂ) =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((rotorWeight β T (q : ℝ) / rotorWeight β T 0 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) := by
      intro T; unfold ZPerTrunc; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_; push_cast; ring
    simp_rw [hrew]
    unfold dirichletKernel
    refine tendsto_finset_sum_complex _ fun q _ => ?_
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_rotorWeight_ratio_one hβ (q : ℝ))
    simpa [Function.comp_def] using h1.mul_const (Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)))
  have hM : Tendsto (fun T : ℕ => MPerTrunc β θ α T N m / (rotorWeight β T 0 : ℂ)) atTop
      (𝓝 (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) * dirichletKernel N (θ + α))) := by
    have hrew : ∀ T : ℕ, MPerTrunc β θ α T N m / (rotorWeight β T 0 : ℂ) =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((rotorWeight β T ((q - m : ℤ) : ℝ) / rotorWeight β T 0 : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ))) := by
      intro T; unfold MPerTrunc; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hexp : Complex.exp (Complex.I * ((θ : ℂ) * (q : ℂ) + (α : ℂ) * ((q - m : ℤ) : ℂ))) =
          Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; push_cast; ring
    simp_rw [hrew]
    unfold dirichletKernel
    rw [Finset.mul_sum]
    refine tendsto_finset_sum_complex _ fun q _ => ?_
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_rotorWeight_ratio_one hβ ((q - m : ℤ) : ℝ))
    simpa [Function.comp_def] using h1.mul_const (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
      Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)))
  have hrew : ∀ᶠ T : ℕ in atTop,
      APerTrunc β θ α T N m =
        (MPerTrunc β θ α T N m / (rotorWeight β T 0 : ℂ)) /
          (ZPerTrunc β θ α T N / (rotorWeight β T 0 : ℂ)) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hg0 : (rotorWeight β T 0 : ℂ) ≠ 0 := by exact_mod_cast (rotorWeight_pos hβ hT 0).ne'
    unfold APerTrunc
    rw [div_div_div_cancel_right₀ hg0]
  rw [tendsto_congr' hrew]
  have hdiv : Tendsto (fun T : ℕ => (MPerTrunc β θ α T N m / (rotorWeight β T 0 : ℂ)) /
      (ZPerTrunc β θ α T N / (rotorWeight β T 0 : ℂ))) atTop
      (𝓝 ((Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) * dirichletKernel N (θ + α)) /
        dirichletKernel N (θ + α))) := hM.div hZ hD
  rwa [mul_div_cancel_right₀ _ hD] at hdiv

/-- **Order 2, Fixed BC away from Dirichlet zeros (`β > 0`, `dirichletKernel N (θ + α) ≠ 0`):**
`AFixTrunc β θ α Δ T N m → exp(-i m α)` as `T → ∞` (`ξ = -α`). -/
theorem tendsto_AFixTrunc_atTop_T_of_dirichlet_ne_zero {β : ℝ} (hβ : 0 < β) (N : ℕ)
    {θ α : ℝ} (hD : dirichletKernel N (θ + α) ≠ 0) (Δ : ℝ) (m : ℤ) :
    Tendsto (fun T : ℕ => AFixTrunc β θ α Δ T N m) atTop
      (𝓝 (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)))) := by
  let δ : ℝ := Δ / (2 * Real.pi)
  let ph : ℂ := Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))
  have hph_ne : ph ≠ 0 := Complex.exp_ne_zero _
  have hZ : Tendsto (fun T : ℕ => ZFixTrunc β θ α Δ T N / (rotorWeight β T 0 : ℂ)) atTop
      (𝓝 (ph * dirichletKernel N (θ + α))) := by
    have hrew : ∀ T : ℕ, ZFixTrunc β θ α Δ T N / (rotorWeight β T 0 : ℂ) =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((rotorWeight β T ((q : ℝ) + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
            (ph * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ))) := by
      intro T; unfold ZFixTrunc; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hexp : Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ)) =
          ph * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) := by
        dsimp only [ph]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only [δ] at hexp ⊢
      rw [hexp]; push_cast; ring
    simp_rw [hrew]
    unfold dirichletKernel; rw [Finset.mul_sum]
    refine tendsto_finset_sum_complex _ fun q _ => ?_
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_rotorWeight_ratio_one hβ ((q : ℝ) + δ))
    simpa [Function.comp_def] using h1.mul_const (ph * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)))
  have hM : Tendsto (fun T : ℕ => MFixTrunc β θ α Δ T N m / (rotorWeight β T 0 : ℂ)) atTop
      (𝓝 (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) * (ph * dirichletKernel N (θ + α)))) := by
    have hrew : ∀ T : ℕ, MFixTrunc β θ α Δ T N m / (rotorWeight β T 0 : ℂ) =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((rotorWeight β T (((q - m : ℤ) : ℝ) + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
              (ph * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)))) := by
      intro T; unfold MFixTrunc; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hexp : Complex.exp (Complex.I * ((θ : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ) +
            (α : ℂ) * ((((q - m : ℤ) : ℝ) + δ : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
            (ph * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ))) := by
        dsimp only [ph]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only [δ] at hexp ⊢
      rw [hexp]; push_cast; ring
    simp_rw [hrew]
    unfold dirichletKernel; rw [Finset.mul_sum, Finset.mul_sum]
    refine tendsto_finset_sum_complex _ fun q _ => ?_
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_rotorWeight_ratio_one hβ (((q - m : ℤ) : ℝ) + δ))
    simpa [Function.comp_def] using h1.mul_const (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
      (ph * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ))))
  have hrew : ∀ᶠ T : ℕ in atTop,
      AFixTrunc β θ α Δ T N m =
        (MFixTrunc β θ α Δ T N m / (rotorWeight β T 0 : ℂ)) /
          (ZFixTrunc β θ α Δ T N / (rotorWeight β T 0 : ℂ)) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hg0 : (rotorWeight β T 0 : ℂ) ≠ 0 := by exact_mod_cast (rotorWeight_pos hβ hT 0).ne'
    unfold AFixTrunc
    rw [div_div_div_cancel_right₀ hg0]
  rw [tendsto_congr' hrew]
  have hden_ne : ph * dirichletKernel N (θ + α) ≠ 0 := mul_ne_zero hph_ne hD
  have hdiv : Tendsto (fun T : ℕ => (MFixTrunc β θ α Δ T N m / (rotorWeight β T 0 : ℂ)) /
      (ZFixTrunc β θ α Δ T N / (rotorWeight β T 0 : ℂ))) atTop
      (𝓝 ((Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) * (ph * dirichletKernel N (θ + α))) /
        (ph * dirichletKernel N (θ + α)))) := hM.div hZ hden_ne
  rwa [mul_div_cancel_right₀ _ hden_ne] at hdiv

/-! ### 3.3 Dirichlet Kernel Identities, Non-Commutativity, and Exact Limits at Dirichlet Zeros -/

theorem sin_mul_dirichletKernel (N : ℕ) (x : ℝ) :
    (Real.sin (x / 2) : ℂ) * dirichletKernel N x =
      (Real.sin (((N : ℝ) + 1 / 2) * x) : ℂ) := by
  unfold dirichletKernel
  rw [Finset.mul_sum]
  have hterm : ∀ q : ℤ,
      (Real.sin (x / 2) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) =
        (1 / (2 * Complex.I)) *
          (Complex.exp (Complex.I * (x : ℂ) * ((q : ℂ) + 1 / 2)) -
            Complex.exp (Complex.I * (x : ℂ) * ((q : ℂ) - 1 / 2))) := by
    intro q
    rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_div, Complex.ofReal_ofNat]
    have h1 : Complex.exp (Complex.I * (x : ℂ) * ((q : ℂ) + 1 / 2)) =
        Complex.exp ((x : ℂ) / 2 * Complex.I) * Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (Complex.I * (x : ℂ) * ((q : ℂ) - 1 / 2)) =
        Complex.exp (-((x : ℂ) / 2 * Complex.I)) * Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  let F : ℤ → ℂ := fun q => Complex.exp (Complex.I * (x : ℂ) * ((q : ℂ) - 1 / 2))
  have htele : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (Complex.exp (Complex.I * (x : ℂ) * ((q : ℂ) + 1 / 2)) -
        Complex.exp (Complex.I * (x : ℂ) * ((q : ℂ) - 1 / 2)))) =
      F ((N : ℤ) + 1) - F (-(N : ℤ)) := by
    have hF : ∀ q : ℤ, Complex.exp (Complex.I * (x : ℂ) * ((q : ℂ) + 1 / 2)) -
        Complex.exp (Complex.I * (x : ℂ) * ((q : ℂ) - 1 / 2)) = F (q + 1) - F q := by
      intro q; dsimp only [F]; congr 2; push_cast; ring
    simp_rw [hF]
    induction N with
    | zero => simp
    | succ M ih =>
      have hlo : -((M + 1 : ℕ) : ℤ) = -(M : ℤ) - 1 := by omega
      have hhi : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by omega
      rw [hlo, hhi]
      have h1 : Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1) =
          insert ((M : ℤ) + 1) (insert (-(M : ℤ) - 1) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
      ring
  rw [htele]
  dsimp only [F]
  rw [Complex.ofReal_sin, Complex.sin]
  have hA : Complex.exp (Complex.I * (x : ℂ) * ((((N : ℤ) + 1 : ℤ) : ℂ) - 1 / 2)) =
      Complex.exp ((((N : ℝ) + 1 / 2) * x : ℝ) * Complex.I) := by
    congr 1; push_cast; ring
  have hB : Complex.exp (Complex.I * (x : ℂ) * (((-(N : ℤ) : ℤ) : ℂ) - 1 / 2)) =
      Complex.exp (-((((N : ℝ) + 1 / 2) * x : ℝ) * Complex.I)) := by
    congr 1; push_cast; ring
  rw [hA, hB]
  field_simp [Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Explicit non-commutativity of limit orders for the 2-point (`m = 1`) effective vertex phase (`β > 0`):**
at `θ = π / 2, α = 0`, `dirichletKernel N (π / 2) ≠ 0` for EVERY `N : ℕ`, so:
- Order 1 (`N → ∞` first at fixed `T ≥ 1`) gives `APerTrunc β (π / 2) 0 T N 1 → exp(i π / 2) = I` (`ξ = θ = π / 2`);
- Order 2 (`T → ∞` first at fixed `N`, for every `N : ℕ`) gives `APerTrunc β (π / 2) 0 T N 1 → 1` (`ξ = -α = 0`);
- and `Complex.I ≠ 1`. -/
theorem order_of_limits_phase_noncommute {β : ℝ} (hβ : 0 < β) :
    (∀ T : ℕ, 1 ≤ T → Tendsto (fun N : ℕ => APerTrunc β (Real.pi / 2) 0 T N 1) atTop (𝓝 Complex.I)) ∧
    (∀ N : ℕ, Tendsto (fun T : ℕ => APerTrunc β (Real.pi / 2) 0 T N 1) atTop (𝓝 1)) ∧
    (Complex.I ≠ (1 : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    have h := tendsto_APerTrunc_atTop_N hβ hT (Real.pi / 2) 0 1
    have hI : Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [Int.cast_one, mul_one, mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat]
      exact Complex.exp_pi_div_two_mul_I
    rwa [hI] at h
  · intro N
    have hD : dirichletKernel N (Real.pi / 2 + 0) ≠ 0 := by
      rw [add_zero]
      intro h0
      have h := sin_mul_dirichletKernel N (Real.pi / 2)
      rw [h0, mul_zero] at h
      have hsin : Real.sin (((N : ℝ) + 1 / 2) * (Real.pi / 2)) = 0 :=
        Complex.ofReal_injective h.symm
      rw [Real.sin_eq_zero_iff] at hsin
      obtain ⟨k, hk⟩ := hsin
      have h2 : (2 * (N : ℝ) + 1) * Real.pi = (4 * (k : ℝ)) * Real.pi := by linarith
      have h3 : 2 * (N : ℝ) + 1 = 4 * (k : ℝ) := mul_right_cancel₀ Real.pi_ne_zero h2
      have hZ : 2 * (N : ℤ) + 1 = 4 * k := by exact_mod_cast h3
      omega
    have h := tendsto_APerTrunc_atTop_T_of_dirichlet_ne_zero hβ N hD 1
    simpa using h
  · intro h
    have := congrArg Complex.re h
    norm_num at this

/-- Exact Dirichlet-kernel moments at any zero `x_k = 2 π k / (2 N + 1)` (`N ≥ 1, 1 ≤ k ≤ 2 N`):
`dirichletKernel N x_k = 0`, `dirichletMom2 N x_k ≠ 0`, and
`dirichletMom1 N x_k / dirichletMom2 N x_k = -i tan(x_k / 2)`. -/
theorem dirichlet_at_root {N k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) :
    let xk : ℝ := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    dirichletKernel N xk = 0 ∧
    dirichletMom2 N xk ≠ 0 ∧
    dirichletMom1 N xk / dirichletMom2 N xk = -Complex.I * (Real.tan (xk / 2) : ℂ) := by
  intro xk
  have hden_pos : 0 < 2 * (N : ℝ) + 1 := by positivity
  have harg_lo : 0 < xk / 2 := by dsimp only [xk]; positivity
  have harg_hi : xk / 2 < Real.pi := by
    dsimp only [xk]
    rw [div_div, div_lt_iff₀ (by positivity)]
    have hk_lt : (k : ℝ) < 2 * (N : ℝ) + 1 := by exact_mod_cast (by omega : k < 2 * N + 1)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (xk / 2) := Real.sin_pos_of_pos_of_lt_pi harg_lo harg_hi
  have hsin_ne : (Real.sin (xk / 2) : ℂ) ≠ 0 := by exact_mod_cast hsin_pos.ne'
  have hbig_arg : ((N : ℝ) + 1 / 2) * xk = (k : ℝ) * Real.pi := by
    dsimp only [xk]; field_simp [hden_pos.ne']
  have hD0 : dirichletKernel N xk = 0 := by
    have h := sin_mul_dirichletKernel N xk
    rw [hbig_arg, Real.sin_nat_mul_pi, Complex.ofReal_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hsin_ne
  have hd_D0 : ∀ t : ℝ, HasDerivAt (fun x => dirichletKernel N x) (Complex.I * dirichletMom1 N t) t := by
    intro t; unfold dirichletKernel dirichletMom1; rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun q _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) * (q : ℂ)) (Complex.I * (q : ℂ)) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const (q : ℂ)
    convert h1.cexp using 1; ring
  have hd_D1 : ∀ t : ℝ, HasDerivAt (fun x => dirichletMom1 N x) (Complex.I * dirichletMom2 N t) t := by
    intro t; unfold dirichletMom1 dirichletMom2; rw [Finset.mul_sum]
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
    have hfun : (fun x : ℝ => (Real.sin (x / 2) : ℂ) * dirichletKernel N x) =
        fun x => (Real.sin (((N : ℝ) + 1 / 2) * x) : ℂ) :=
      funext (sin_mul_dirichletKernel N)
    rw [hfun] at hL
    exact hL.unique hR_real.ofReal_comp
  have h2nd :
      ((-(1 / 4 : ℝ) * Real.sin (xk / 2) : ℝ) : ℂ) * dirichletKernel N xk +
        (Real.cos (xk / 2) : ℂ) * (Complex.I * dirichletMom1 N xk) -
        (Real.sin (xk / 2) : ℂ) * dirichletMom2 N xk =
      (-(((N : ℝ) + 1 / 2) ^ 2) * Real.sin (((N : ℝ) + 1 / 2) * xk) : ℂ) := by
    have hL1 := ((hd_cos_half xk).const_mul ((1 / 2 : ℝ) : ℂ)).mul (hd_D0 xk)
    have hL2 := (hd_sin_half xk).mul ((hd_D1 xk).const_mul Complex.I)
    have hL : HasDerivAt (fun x : ℝ => ((1 / 2 : ℝ) : ℂ) * (Real.cos (x / 2) : ℂ) * dirichletKernel N x +
          (Real.sin (x / 2) : ℂ) * (Complex.I * dirichletMom1 N x))
        ((((1 / 2 : ℝ) : ℂ) * ((-(1 / 2 : ℝ) * Real.sin (xk / 2) : ℝ) : ℂ) * dirichletKernel N xk +
            ((1 / 2 : ℝ) : ℂ) * (Real.cos (xk / 2) : ℂ) * (Complex.I * dirichletMom1 N xk)) +
          ((((1 / 2 : ℝ) * Real.cos (xk / 2) : ℝ) : ℂ) * (Complex.I * dirichletMom1 N xk) +
            (Real.sin (xk / 2) : ℂ) * (Complex.I * (Complex.I * dirichletMom2 N xk)))) xk :=
      hL1.add hL2
    have hR_real : HasDerivAt (fun x : ℝ => ((N : ℝ) + 1 / 2) * Real.cos (((N : ℝ) + 1 / 2) * x))
        (((N : ℝ) + 1 / 2) * (-Real.sin (((N : ℝ) + 1 / 2) * xk) * ((N : ℝ) + 1 / 2))) xk := by
      have h1 : HasDerivAt (fun x : ℝ => Real.cos (((N : ℝ) + 1 / 2) * x))
          (-Real.sin (((N : ℝ) + 1 / 2) * xk) * ((N : ℝ) + 1 / 2)) xk := by
        have h0 := ((hasDerivAt_id' xk).const_mul ((N : ℝ) + 1 / 2)).cos
        convert h0 using 1; ring
      exact h1.const_mul ((N : ℝ) + 1 / 2)
    have hfun : (fun x : ℝ => ((1 / 2 : ℝ) : ℂ) * (Real.cos (x / 2) : ℂ) * dirichletKernel N x +
          (Real.sin (x / 2) : ℂ) * (Complex.I * dirichletMom1 N x)) =
        fun x => ((((N : ℝ) + 1 / 2) * Real.cos (((N : ℝ) + 1 / 2) * x) : ℝ) : ℂ) := by
      ext x; simpa [Complex.ofReal_mul] using h1st x
    rw [hfun] at hL
    have heq := hL.unique hR_real.ofReal_comp
    have hI2 : Complex.I * (Complex.I * dirichletMom2 N xk) = -dirichletMom2 N xk := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [hI2] at heq
    push_cast at heq ⊢
    linear_combination heq
  have hM1_ne : dirichletMom1 N xk ≠ 0 := by
    have h1 := h1st xk
    rw [hD0, mul_zero, zero_add, hbig_arg, Real.cos_nat_mul_pi] at h1
    intro h0
    rw [h0, mul_zero, mul_zero] at h1
    have hneR : ((N : ℝ) + 1 / 2) * (-1 : ℝ) ^ k ≠ 0 :=
      mul_ne_zero (by positivity) (pow_ne_zero k (by norm_num))
    exact Complex.ofReal_ne_zero.mpr hneR h1.symm
  have hcos_ne : Real.cos (xk / 2) ≠ 0 := by
    intro hcos0
    rw [Real.cos_eq_zero_iff] at hcos0
    obtain ⟨m, hm⟩ := hcos0
    dsimp only [xk] at hm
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
  have hcos_neC : (Real.cos (xk / 2) : ℂ) ≠ 0 := by exact_mod_cast hcos_ne
  rw [hD0, mul_zero, zero_add, hbig_arg, Real.sin_nat_mul_pi, Complex.ofReal_zero, mul_zero] at h2nd
  have hM2_eq : (Real.sin (xk / 2) : ℂ) * dirichletMom2 N xk =
      (Real.cos (xk / 2) : ℂ) * (Complex.I * dirichletMom1 N xk) :=
    (sub_eq_zero.mp h2nd).symm
  have hM2_ne : dirichletMom2 N xk ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hM2_eq
    exact mul_ne_zero hcos_neC (mul_ne_zero Complex.I_ne_zero hM1_ne) hM2_eq.symm
  refine ⟨hD0, hM2_ne, ?_⟩
  rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, div_eq_iff hM2_ne]
  field_simp [hcos_neC]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination Complex.I * hM2_eq + (Real.cos (xk / 2) : ℂ) * dirichletMom1 N xk * hI2

/-- General `O(1/T)` expansion at a Dirichlet zero `D_N(x) = 0` (`β > 0`): for any real offset `a : ℝ`,
`T * ∑_{|q| ≤ N} (rotorWeight β T (q + a) / rotorWeight β T 0) * exp(i x q) → -(2 π² β) (S_2 + 2 a S_1)`. -/
lemma tendsto_T_mul_shifted_sum_at_root {β : ℝ} (hβ : 0 < β) {N : ℕ} {x : ℝ}
    (hD : dirichletKernel N x = 0) (a : ℝ) :
    Tendsto (fun T : ℕ => (T : ℂ) * ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((rotorWeight β T ((q : ℝ) + a) / rotorWeight β T 0 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)))
      atTop (𝓝 (-(2 * Real.pi ^ 2 * β : ℂ) * (dirichletMom2 N x + 2 * (a : ℂ) * dirichletMom1 N x))) := by
  have hrew : ∀ᶠ T : ℕ in atTop,
      (T : ℂ) * ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((rotorWeight β T ((q : ℝ) + a) / rotorWeight β T 0 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (((T : ℝ) * (Real.exp (-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a) ^ 2) / (T : ℝ)) - 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hsub : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((rotorWeight β T ((q : ℝ) + a) / rotorWeight β T 0 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (x : ℂ) * (q : ℂ))) =
        (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((rotorWeight β T ((q : ℝ) + a) / rotorWeight β T 0 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (x : ℂ) * (q : ℂ))) - dirichletKernel N x := by
      rw [hD, sub_zero]
    rw [hsub]
    unfold dirichletKernel
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [rotorWeight_ratio hβ hT ((q : ℝ) + a)]
    push_cast; ring
  rw [tendsto_congr' hrew]
  have hlim_sum : -(2 * Real.pi ^ 2 * β : ℂ) * (dirichletMom2 N x + 2 * (a : ℂ) * dirichletMom1 N x) =
      ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) := by
    have hsplit : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x : ℂ) * (q : ℂ))) =
        -(2 * Real.pi ^ 2 * β : ℂ) * (dirichletMom2 N x + 2 * (a : ℂ) * dirichletMom1 N x +
          (a : ℂ) ^ 2 * dirichletKernel N x) := by
      unfold dirichletMom2 dirichletMom1 dirichletKernel
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_; push_cast; ring
    rw [hsplit, hD, mul_zero, add_zero]
  rw [hlim_sum]
  refine tendsto_finset_sum_complex _ fun q _ => ?_
  have h1 : Tendsto (fun T : ℕ =>
      (((T : ℝ) * (Real.exp (-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a) ^ 2) / (T : ℝ)) - 1) : ℝ) : ℂ))
      atTop (𝓝 ((-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a) ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_mul_exp_sub_one_atTop (2 * Real.pi ^ 2 * β * ((q : ℝ) + a) ^ 2))
  exact h1.mul_const (Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)))

/-- **Order 2, Fixed BC at every Dirichlet zero in `(0, 2 π)` (`θ + α = 2 π k / (2 N + 1)`, `N ≥ 1, 1 ≤ k ≤ 2 N`,
`β > 0`, any `Δ : ℝ`, `m : ℤ`):**
`AFixTrunc β θ α Δ T N m → exp(-i m α) * (1 + 2 i (m - δ) tan((θ + α) / 2)) / (1 - 2 i δ tan((θ + α) / 2))`
where `δ = Δ / (2 π)` (denominator never vanishes because `Re = 1 ≠ 0`). -/
theorem tendsto_AFixTrunc_at_root {β : ℝ} (hβ : 0 < β) {N k : ℕ} (hN : 1 ≤ N)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {θ α : ℝ}
    (hsum : θ + α = 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)) (Δ : ℝ) (m : ℤ) :
    let δ : ℝ := Δ / (2 * Real.pi)
    Tendsto (fun T : ℕ => AFixTrunc β θ α Δ T N m) atTop
      (𝓝 (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
        ((1 + 2 * Complex.I * (((m : ℝ) - δ : ℝ) : ℂ) * (Real.tan ((θ + α) / 2) : ℂ)) /
          (1 - 2 * Complex.I * (δ : ℂ) * (Real.tan ((θ + α) / 2) : ℂ))))) := by
  intro δ
  obtain ⟨hD0, hM2_ne, hratio⟩ := dirichlet_at_root hN hk1 hk2
  rw [← hsum] at hD0 hM2_ne hratio
  let ph : ℂ := Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))
  have hph_ne : ph ≠ 0 := Complex.exp_ne_zero _
  have hZ : Tendsto (fun T : ℕ => (T : ℂ) * (ZFixTrunc β θ α Δ T N / (rotorWeight β T 0 : ℂ))) atTop
      (𝓝 (ph * (-(2 * Real.pi ^ 2 * β : ℂ) * (dirichletMom2 N (θ + α) + 2 * (δ : ℂ) * dirichletMom1 N (θ + α))))) := by
    have hrew : ∀ T : ℕ, (T : ℂ) * (ZFixTrunc β θ α Δ T N / (rotorWeight β T 0 : ℂ)) =
        ph * ((T : ℂ) * ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((rotorWeight β T ((q : ℝ) + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ))) := by
      intro T; unfold ZFixTrunc
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hexp : Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ)) =
          ph * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) := by
        dsimp only [ph]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only [δ] at hexp ⊢; rw [hexp]; push_cast; ring
    simp_rw [hrew]
    exact (tendsto_T_mul_shifted_sum_at_root hβ hD0 δ).const_mul ph
  have hM : Tendsto (fun T : ℕ => (T : ℂ) * (MFixTrunc β θ α Δ T N m / (rotorWeight β T 0 : ℂ))) atTop
      (𝓝 (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) * ph *
        (-(2 * Real.pi ^ 2 * β : ℂ) * (dirichletMom2 N (θ + α) +
          2 * (((δ - (m : ℝ) : ℝ) : ℂ)) * dirichletMom1 N (θ + α))))) := by
    have hrew : ∀ T : ℕ, (T : ℂ) * (MFixTrunc β θ α Δ T N m / (rotorWeight β T 0 : ℂ)) =
        (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) * ph) *
          ((T : ℂ) * ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((rotorWeight β T ((q : ℝ) + (δ - (m : ℝ))) / rotorWeight β T 0 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ))) := by
      intro T; unfold MFixTrunc
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have harg : (((q - m : ℤ) : ℝ) + δ) = (q : ℝ) + (δ - (m : ℝ)) := by push_cast; ring
      have hexp : Complex.exp (Complex.I * ((θ : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ) +
            (α : ℂ) * ((((q - m : ℤ) : ℝ) + δ : ℝ) : ℂ))) =
          (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) * ph) *
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) := by
        dsimp only [ph]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only [δ] at harg hexp ⊢; rw [hexp, harg]; push_cast; ring
    simp_rw [hrew]
    exact (tendsto_T_mul_shifted_sum_at_root hβ hD0 (δ - (m : ℝ))).const_mul _
  -- Check denominator non-vanishing: `1 - 2 i δ tan((θ+α)/2)` has `Re = 1 ≠ 0`
  have hden_fac_ne : (1 - 2 * Complex.I * (δ : ℂ) * (Real.tan ((θ + α) / 2) : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re,
      Complex.ofReal_re, Complex.im_ofNat, Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hre
    norm_num at hre
  have hM1_eq : dirichletMom1 N (θ + α) = -Complex.I * (Real.tan ((θ + α) / 2) : ℂ) * dirichletMom2 N (θ + α) :=
    (div_eq_iff hM2_ne).mp hratio
  have hS_den_eq : dirichletMom2 N (θ + α) + 2 * (δ : ℂ) * dirichletMom1 N (θ + α) =
      dirichletMom2 N (θ + α) * (1 - 2 * Complex.I * (δ : ℂ) * (Real.tan ((θ + α) / 2) : ℂ)) := by
    rw [hM1_eq]; ring
  have hS_num_eq : dirichletMom2 N (θ + α) + 2 * (((δ - (m : ℝ) : ℝ) : ℂ)) * dirichletMom1 N (θ + α) =
      dirichletMom2 N (θ + α) * (1 + 2 * Complex.I * (((m : ℝ) - δ : ℝ) : ℂ) * (Real.tan ((θ + α) / 2) : ℂ)) := by
    rw [hM1_eq]; push_cast; ring
  have h2piβ : (2 * Real.pi ^ 2 * β : ℂ) ≠ 0 := by
    have : (2 * Real.pi ^ 2 * β : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hZ_lim_ne : ph * (-(2 * Real.pi ^ 2 * β : ℂ) *
      (dirichletMom2 N (θ + α) + 2 * (δ : ℂ) * dirichletMom1 N (θ + α))) ≠ 0 := by
    rw [hS_den_eq]
    exact mul_ne_zero hph_ne (mul_ne_zero (neg_ne_zero.mpr h2piβ) (mul_ne_zero hM2_ne hden_fac_ne))
  have hrew_A : ∀ᶠ T : ℕ in atTop,
      AFixTrunc β θ α Δ T N m =
        ((T : ℂ) * (MFixTrunc β θ α Δ T N m / (rotorWeight β T 0 : ℂ))) /
          ((T : ℂ) * (ZFixTrunc β θ α Δ T N / (rotorWeight β T 0 : ℂ))) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
    have hg0 : (rotorWeight β T 0 : ℂ) ≠ 0 := by exact_mod_cast (rotorWeight_pos hβ hT 0).ne'
    unfold AFixTrunc
    rw [mul_div_mul_left _ _ hTC, div_div_div_cancel_right₀ hg0]
  rw [tendsto_congr' hrew_A]
  have hdiv : Tendsto (fun T : ℕ => ((T : ℂ) * (MFixTrunc β θ α Δ T N m / (rotorWeight β T 0 : ℂ))) /
      ((T : ℂ) * (ZFixTrunc β θ α Δ T N / (rotorWeight β T 0 : ℂ)))) atTop
      (𝓝 ((Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) * ph *
          (-(2 * Real.pi ^ 2 * β : ℂ) * (dirichletMom2 N (θ + α) +
            2 * (((δ - (m : ℝ) : ℝ) : ℂ)) * dirichletMom1 N (θ + α)))) /
        (ph * (-(2 * Real.pi ^ 2 * β : ℂ) *
          (dirichletMom2 N (θ + α) + 2 * (δ : ℂ) * dirichletMom1 N (θ + α)))))) :=
    hM.div hZ hZ_lim_ne
  convert hdiv using 1
  congr 1
  rw [hS_den_eq, hS_num_eq]
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hph_ne, hβC, hpiC, hM2_ne, hden_fac_ne]

/-- **Order 2, Periodic BC at every Dirichlet zero in `(0, 2 π)` (`θ + α = 2 π k / (2 N + 1)`, `N ≥ 1, 1 ≤ k ≤ 2 N`,
`β > 0`, `m : ℤ`):**
`APerTrunc β θ α T N m → exp(-i m α) * (1 + 2 i m tan((θ + α) / 2))` as `T → ∞`. -/
theorem tendsto_APerTrunc_at_root {β : ℝ} (hβ : 0 < β) {N k : ℕ} (hN : 1 ≤ N)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {θ α : ℝ}
    (hsum : θ + α = 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)) (m : ℤ) :
    Tendsto (fun T : ℕ => APerTrunc β θ α T N m) atTop
      (𝓝 (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
        (1 + 2 * Complex.I * (m : ℂ) * (Real.tan ((θ + α) / 2) : ℂ)))) := by
  have h := tendsto_AFixTrunc_at_root hβ hN hk1 hk2 hsum 0 m
  have hA_eq : ∀ T : ℕ, AFixTrunc β θ α 0 T N m = APerTrunc β θ α T N m := by
    intro T; unfold AFixTrunc APerTrunc MFixTrunc MPerTrunc ZFixTrunc ZPerTrunc
    simp [zero_div, add_zero]
  simp_rw [hA_eq] at h
  simpa using h

/-- **At every Dirichlet zero in `(0, 2 π)` (`N ≥ 1, 1 ≤ k ≤ 2 N`, `θ + α = 2 π k / (2 N + 1)`), the periodic
Order-2 limit gives NEITHER `ξ = -α` NOR `ξ = θ`, AND 4-point cluster factorization fails:**
- `1 < ‖L_2‖` (strictly non-unit modulus), so `L_2 ≠ exp(-i α)` and `L_2 ≠ exp(i θ)`;
- `L_4 - L_2^2 = 4 * exp(-2 i α) * (tan((θ + α) / 2))^2 ≠ 0`. -/
theorem APerTrunc_root_neither_phase_and_cluster_fails {N k : ℕ} (hN : 1 ≤ N)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {θ α : ℝ}
    (hsum : θ + α = 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)) :
    let L2 : ℂ := Complex.exp (-Complex.I * (α : ℂ)) * (1 + 2 * Complex.I * (Real.tan ((θ + α) / 2) : ℂ))
    let L4 : ℂ := Complex.exp (-Complex.I * (2 : ℂ) * (α : ℂ)) * (1 + 4 * Complex.I * (Real.tan ((θ + α) / 2) : ℂ))
    1 < ‖L2‖ ∧
    L2 ≠ Complex.exp (-Complex.I * (α : ℂ)) ∧
    L2 ≠ Complex.exp (Complex.I * (θ : ℂ)) ∧
    L4 - L2 ^ 2 = 4 * Complex.exp (-Complex.I * (2 : ℂ) * (α : ℂ)) * ((Real.tan ((θ + α) / 2) : ℝ) : ℂ) ^ 2 ∧
    L4 - L2 ^ 2 ≠ 0 := by
  intro L2 L4
  have hden_pos : 0 < 2 * (N : ℝ) + 1 := by positivity
  have harg_lo : 0 < (θ + α) / 2 := by rw [hsum]; positivity
  have harg_hi : (θ + α) / 2 < Real.pi := by
    rw [hsum, div_div, div_lt_iff₀ (by positivity)]
    have hk_lt : (k : ℝ) < 2 * (N : ℝ) + 1 := by exact_mod_cast (by omega : k < 2 * N + 1)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin ((θ + α) / 2) := Real.sin_pos_of_pos_of_lt_pi harg_lo harg_hi
  have hcos_ne : Real.cos ((θ + α) / 2) ≠ 0 := by
    intro hcos0
    rw [Real.cos_eq_zero_iff] at hcos0
    obtain ⟨m, hm⟩ := hcos0
    rw [hsum] at hm
    have hmul : (2 * k : ℝ) = (2 * (m : ℝ) + 1) * (2 * (N : ℝ) + 1) := by
      have h1 : Real.pi * (2 * (k : ℝ)) = Real.pi * ((2 * (m : ℝ) + 1) * (2 * (N : ℝ) + 1)) := by
        have := congrArg (· * (2 * (2 * (N : ℝ) + 1))) hm
        field_simp [hden_pos.ne'] at this; nlinarith
      exact mul_left_cancel₀ Real.pi_ne_zero h1
    have hZ : (2 * (k : ℤ)) = (2 * m + 1) * (2 * (N : ℤ) + 1) := by exact_mod_cast hmul
    have hodd : ((2 * m + 1) * (2 * (N : ℤ) + 1)) % 2 = 1 := by
      rw [Int.mul_emod]; norm_num [Int.add_emod, Int.mul_emod]
    have heven : (2 * (k : ℤ)) % 2 = 0 := by omega
    rw [← hZ] at hodd; omega
  have htan_ne : Real.tan ((θ + α) / 2) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin_pos.ne' hcos_ne
  have hnorm_L2 : 1 < ‖L2‖ := by
    dsimp only [L2]
    rw [norm_mul,
      show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsq : 1 < ‖(1 + 2 * Complex.I * (Real.tan ((θ + α) / 2) : ℂ))‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re,
        Complex.ofReal_re, Complex.im_ofNat, Complex.I_im, Complex.ofReal_im,
        Complex.add_im, Complex.one_im, Complex.mul_im]
      nlinarith [sq_pos_of_ne_zero htan_ne]
    nlinarith [norm_nonneg (1 + 2 * Complex.I * (Real.tan ((θ + α) / 2) : ℂ))]
  have hne_alpha : L2 ≠ Complex.exp (-Complex.I * (α : ℂ)) := by
    intro h
    have hn := congrArg norm h
    rw [show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I] at hn
    linarith
  have hne_theta : L2 ≠ Complex.exp (Complex.I * (θ : ℂ)) := by
    intro h
    have hn := congrArg norm h
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I] at hn
    linarith
  have hdiff : L4 - L2 ^ 2 =
      4 * Complex.exp (-Complex.I * (2 : ℂ) * (α : ℂ)) * ((Real.tan ((θ + α) / 2) : ℝ) : ℂ) ^ 2 := by
    dsimp only [L2, L4]
    rw [mul_pow, ← Complex.exp_natCast_mul]
    have h2a : (2 : ℕ) * (-Complex.I * (α : ℂ)) = -Complex.I * (2 : ℂ) * (α : ℂ) := by push_cast; ring
    rw [h2a]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf; rw [hI2]; ring
  have hdiff_ne : L4 - L2 ^ 2 ≠ 0 := by
    rw [hdiff]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) (pow_ne_zero 2 ?_)
    exact_mod_cast htan_ne
  exact ⟨hnorm_L2, hne_alpha, hne_theta, hdiff, hdiff_ne⟩

/-- **Outer `N → ∞` limit of the Order-2 effective vertex phase oscillates and fails to converge
at `θ + α = 2 π / 3` (`β > 0`):**
- along `N = 3 l`: `APerTrunc β θ α T (3 l) 1 → exp(-i α)`;
- along `N = 3 l + 1`: `APerTrunc β θ α T (3 l + 1) 1 → exp(-i α) * (1 + 2 i √3)`;
- and `exp(-i α) * (1 + 2 i √3) ≠ exp(-i α)`. -/
theorem outer_phase_limit_oscillates_at_two_pi_div_three {β : ℝ} (hβ : 0 < β) {θ α : ℝ}
    (hsum : θ + α = 2 * Real.pi / 3) :
    (∀ l : ℕ, Tendsto (fun T : ℕ => APerTrunc β θ α T (3 * l) 1) atTop
      (𝓝 (Complex.exp (-Complex.I * (α : ℂ))))) ∧
    (∀ l : ℕ, Tendsto (fun T : ℕ => APerTrunc β θ α T (3 * l + 1) 1) atTop
      (𝓝 (Complex.exp (-Complex.I * (α : ℂ)) * (1 + 2 * Complex.I * (Real.sqrt 3 : ℂ))))) ∧
    (Complex.exp (-Complex.I * (α : ℂ)) * (1 + 2 * Complex.I * (Real.sqrt 3 : ℂ)) ≠
      Complex.exp (-Complex.I * (α : ℂ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l
    have hD : dirichletKernel (3 * l) (θ + α) ≠ 0 := by
      rw [hsum]
      intro h0
      have h := sin_mul_dirichletKernel (3 * l) (2 * Real.pi / 3)
      have harg : (((3 * l : ℕ) : ℝ) + 1 / 2) * (2 * Real.pi / 3) = Real.pi / 3 + (l : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h0, mul_zero, harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_three] at h
      have hne : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).ne'
      exact hne h.symm
    simpa using tendsto_APerTrunc_atTop_T_of_dirichlet_ne_zero hβ (3 * l) hD 1
  · intro l
    have hsum' : θ + α = 2 * Real.pi * ((2 * l + 1 : ℕ) : ℝ) / (2 * ((3 * l + 1 : ℕ) : ℝ) + 1) := by
      rw [hsum]; push_cast
      have hne : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; ring
    have h := tendsto_APerTrunc_at_root hβ (N := 3 * l + 1) (k := 2 * l + 1)
      (by omega) (by omega) (by omega) hsum' 1
    have htan : Real.tan ((θ + α) / 2) = Real.sqrt 3 := by
      rw [hsum, show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.tan_pi_div_three]
    simpa [htan] using h
  · intro heq
    have heq' : Complex.exp (-Complex.I * (α : ℂ)) * (1 + 2 * Complex.I * (Real.sqrt 3 : ℂ)) =
        Complex.exp (-Complex.I * (α : ℂ)) * 1 := by rwa [mul_one]
    have h1 : 1 + 2 * Complex.I * (Real.sqrt 3 : ℂ) = 1 :=
      mul_left_cancel₀ (Complex.exp_ne_zero _) heq'
    have him := congrArg Complex.im h1
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.re_ofNat, Complex.I_im,
      Complex.im_ofNat, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im] at him
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith

/-- **Fixed BC at `Δ = π` (`δ = 1/2`) and any Dirichlet zero (`N ≥ 1, 1 ≤ k ≤ 2 N`,
`θ + α = 2 π k / (2 N + 1)`):** the 2-point (`m = 1`) Order-2 limit equals `exp(i θ)` (`ξ = θ`),
YET the 4-point (`m = 2`) Order-2 limit has modulus strictly `> 1` and fails to equal `exp(2 i θ)`
(breaking 2-point/4-point consistency). -/
theorem AFixTrunc_root_half_matches_two_pt_breaks_four_pt {N k : ℕ} (hN : 1 ≤ N)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {θ α : ℝ}
    (hsum : θ + α = 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)) :
    let t : ℝ := Real.tan ((θ + α) / 2)
    let L2 : ℂ := Complex.exp (-Complex.I * (α : ℂ)) *
      ((1 + 2 * Complex.I * (((1 : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ)) /
        (1 - 2 * Complex.I * ((1 / 2 : ℝ) : ℂ) * (t : ℂ)))
    let L4 : ℂ := Complex.exp (-Complex.I * (2 : ℂ) * (α : ℂ)) *
      ((1 + 2 * Complex.I * (((2 : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ)) /
        (1 - 2 * Complex.I * ((1 / 2 : ℝ) : ℂ) * (t : ℂ)))
    L2 = Complex.exp (Complex.I * (θ : ℂ)) ∧
    1 < ‖L4‖ ∧
    L4 ≠ Complex.exp (Complex.I * (2 : ℂ) * (θ : ℂ)) := by
  intro t L2 L4
  have hden_pos : 0 < 2 * (N : ℝ) + 1 := by positivity
  have harg_lo : 0 < (θ + α) / 2 := by rw [hsum]; positivity
  have harg_hi : (θ + α) / 2 < Real.pi := by
    rw [hsum, div_div, div_lt_iff₀ (by positivity)]
    have hk_lt : (k : ℝ) < 2 * (N : ℝ) + 1 := by exact_mod_cast (by omega : k < 2 * N + 1)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin ((θ + α) / 2) := Real.sin_pos_of_pos_of_lt_pi harg_lo harg_hi
  have hcos_ne : Real.cos ((θ + α) / 2) ≠ 0 := by
    intro hcos0
    rw [Real.cos_eq_zero_iff] at hcos0
    obtain ⟨m, hm⟩ := hcos0
    rw [hsum] at hm
    have hmul : (2 * k : ℝ) = (2 * (m : ℝ) + 1) * (2 * (N : ℝ) + 1) := by
      have h1 : Real.pi * (2 * (k : ℝ)) = Real.pi * ((2 * (m : ℝ) + 1) * (2 * (N : ℝ) + 1)) := by
        have := congrArg (· * (2 * (2 * (N : ℝ) + 1))) hm
        field_simp [hden_pos.ne'] at this; nlinarith
      exact mul_left_cancel₀ Real.pi_ne_zero h1
    have hZ : (2 * (k : ℤ)) = (2 * m + 1) * (2 * (N : ℤ) + 1) := by exact_mod_cast hmul
    have hodd : ((2 * m + 1) * (2 * (N : ℤ) + 1)) % 2 = 1 := by
      rw [Int.mul_emod]; norm_num [Int.add_emod, Int.mul_emod]
    have heven : (2 * (k : ℤ)) % 2 = 0 := by omega
    rw [← hZ] at hodd; omega
  have ht_ne : t ≠ 0 := by
    dsimp only [t]; rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin_pos.ne' hcos_ne
  have hden_ne : (1 - Complex.I * (t : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hre
    norm_num at hre
  have hL2_eq : L2 = Complex.exp (Complex.I * (θ : ℂ)) := by
    dsimp only [L2]
    have hfrac : ((1 + 2 * Complex.I * (((1 : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ)) /
        (1 - 2 * Complex.I * ((1 / 2 : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) := by
      have hsimp : (1 + 2 * Complex.I * (((1 : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ)) /
          (1 - 2 * Complex.I * ((1 / 2 : ℝ) : ℂ) * (t : ℂ)) =
          (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)) := by push_cast; ring_nf
      rw [hsimp, div_eq_iff hden_ne]
      have hcosC : (Real.cos ((θ + α) / 2) : ℂ) ≠ 0 := by exact_mod_cast hcos_ne
      -- Use `exp(i (θ + α)) = exp(i (θ + α)/2) / exp(-i (θ + α)/2) = (cos + i sin) / (cos - i sin)`
      have he1 : Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) =
          Complex.exp (((θ + α) / 2 : ℝ) * Complex.I) * Complex.exp (((θ + α) / 2 : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (((θ + α) / 2 : ℝ) * Complex.I) *
          Complex.exp (-(((θ + α) / 2 : ℝ) * Complex.I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have h1 : Complex.exp (((θ + α) / 2 : ℝ) * Complex.I) =
          (Real.cos ((θ + α) / 2) : ℂ) * (1 + Complex.I * (t : ℂ)) := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        dsimp only [t]; rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
        field_simp [hcosC]
      have h2 : Complex.exp (-(((θ + α) / 2 : ℝ) * Complex.I)) =
          (Real.cos ((θ + α) / 2) : ℂ) * (1 - Complex.I * (t : ℂ)) := by
        rw [show -(((θ + α) / 2 : ℝ) * Complex.I) = ((-(θ + α) / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          show -(θ + α) / 2 = -((θ + α) / 2) by ring, Real.cos_neg, Real.sin_neg]
        dsimp only [t]; rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
        rw [Complex.ofReal_neg]
        field_simp [hcosC]; ring
      have hprod : Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) *
          ((Real.cos ((θ + α) / 2) : ℂ) * (1 - Complex.I * (t : ℂ))) =
          (Real.cos ((θ + α) / 2) : ℂ) * (1 + Complex.I * (t : ℂ)) := by
        rw [he1, ← h2, mul_assoc, he2, mul_one, h1]
      exact mul_left_cancel₀ hcosC (by linear_combination -hprod)
    rw [hfrac, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hnorm_L4 : 1 < ‖L4‖ := by
    dsimp only [L4]
    rw [norm_mul,
      show -Complex.I * (2 : ℂ) * (α : ℂ) = ((-(2 * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsimp : (1 + 2 * Complex.I * (((2 : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ)) /
        (1 - 2 * Complex.I * ((1 / 2 : ℝ) : ℂ) * (t : ℂ)) =
        (1 + 3 * Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)) := by push_cast; ring_nf
    rw [hsimp, norm_div, one_lt_div (norm_pos_iff.mpr hden_ne)]
    have hsq : ‖(1 - Complex.I * (t : ℂ))‖ ^ 2 < ‖(1 + 3 * Complex.I * (t : ℂ))‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
        Complex.I_re, Complex.ofReal_re, Complex.im_ofNat, Complex.I_im, Complex.ofReal_im,
        Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im]
      nlinarith [sq_pos_of_ne_zero ht_ne]
    nlinarith [norm_nonneg (1 - Complex.I * (t : ℂ)), norm_nonneg (1 + 3 * Complex.I * (t : ℂ))]
  have hL4_ne : L4 ≠ Complex.exp (Complex.I * (2 : ℂ) * (θ : ℂ)) := by
    intro h
    have hn := congrArg norm h
    rw [show Complex.I * (2 : ℂ) * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I] at hn
    linarith
  exact ⟨hL2_eq, hnorm_L4, hL4_ne⟩

/-! ### 3.4 Open Constant-Boundary Truncated Ratio (`ψ_L = ψ_R = 1`): Away from and at Dirichlet Zeros -/

lemma integral_I0_cexp {x : ℝ} (hx : x ≠ 0) :
    ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ)) =
      ((2 * Real.sin (x / 2) / x : ℝ) : ℂ) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hIx : Complex.I * (x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hxC
  let F : ℝ → ℂ := fun δ => (1 / (Complex.I * (x : ℂ))) * Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ))
  have hderiv : ∀ δ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      HasDerivAt F (Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ))) δ := by
    intro δ _
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (x : ℂ) * (t : ℂ)) (Complex.I * (x : ℂ)) δ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := δ)).const_mul (Complex.I * (x : ℂ))
    have h2 := (h1.cexp).const_mul (1 / (Complex.I * (x : ℂ)))
    convert h2 using 1
    field_simp [hIx]
  have hint : IntervalIntegrable (fun δ : ℝ => Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ)))
      volume (-1 / 2) (1 / 2) :=
    (by fun_prop : Continuous fun δ : ℝ => Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  push_cast
  rw [Complex.sin]
  have hA : Complex.exp (Complex.I * (x : ℂ) * (1 / 2)) =
      Complex.exp ((x : ℂ) / 2 * Complex.I) := by congr 1; ring
  have hB : Complex.exp (Complex.I * (x : ℂ) * (-(1 / 2))) =
      Complex.exp (-((x : ℂ) / 2 * Complex.I)) := by congr 1; ring
  rw [show (-1 : ℂ) / 2 = -(1 / 2) by ring, hA, hB]
  field_simp [Complex.I_ne_zero, hxC]
  ring_nf; rw [Complex.I_sq]; ring

lemma integral_I1_cexp {x : ℝ} (hx : x ≠ 0) :
    ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (δ : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ)) =
      (1 / (Complex.I * (x : ℂ))) *
        ((Real.cos (x / 2) : ℂ) - ((2 * Real.sin (x / 2) / x : ℝ) : ℂ)) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hIx : Complex.I * (x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hxC
  let F : ℝ → ℂ := fun δ =>
    ((δ : ℂ) / (Complex.I * (x : ℂ)) - 1 / (Complex.I * (x : ℂ)) ^ 2) *
      Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ))
  have hderiv : ∀ δ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      HasDerivAt F ((δ : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ))) δ := by
    intro δ _
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) / (Complex.I * (x : ℂ)) - 1 / (Complex.I * (x : ℂ)) ^ 2)
        (1 / (Complex.I * (x : ℂ))) δ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := δ)).div_const (Complex.I * (x : ℂ))).sub_const
        (1 / (Complex.I * (x : ℂ)) ^ 2)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)))
        (Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ)) * (Complex.I * (x : ℂ))) δ := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (x : ℂ) * (t : ℂ)) (Complex.I * (x : ℂ)) δ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := δ)).const_mul (Complex.I * (x : ℂ))
      exact h1.cexp
    have hprod := hlin.mul hexp
    convert hprod using 1
    field_simp [hIx]
    ring
  have hint : IntervalIntegrable (fun δ : ℝ => (δ : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ)))
      volume (-1 / 2) (1 / 2) :=
    (by fun_prop : Continuous fun δ : ℝ => (δ : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  push_cast
  rw [Complex.cos, Complex.sin]
  have hA : Complex.exp (Complex.I * (x : ℂ) * (1 / 2)) =
      Complex.exp ((x : ℂ) / 2 * Complex.I) := by congr 1; ring
  have hB : Complex.exp (Complex.I * (x : ℂ) * (-(1 / 2))) =
      Complex.exp (-((x : ℂ) / 2 * Complex.I)) := by congr 1; ring
  rw [show (-1 : ℂ) / 2 = -(1 / 2) by ring, hA, hB]
  field_simp [Complex.I_ne_zero, hxC]
  ring_nf; rw [Complex.I_sq]; ring

lemma tendsto_integral_exp_slope_uniform (β : ℝ) (hβ : 0 < β) (q : ℤ) (a : ℝ) (x : ℝ) :
    Tendsto (fun T : ℕ => ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (((T : ℝ) * (Real.exp (-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a + δ) ^ 2) / (T : ℝ)) - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ)))
      atTop
      (𝓝 (∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a + δ) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ)))) := by
  -- Use `|T (exp(-c/T) - 1)| ≤ c` for all `c ≥ 0, T ≥ 1` (`1 - exp(-u) ≤ u` for `u ≥ 0`)
  let B : ℝ := 2 * Real.pi ^ 2 * β * (|(q : ℝ) + a| + 1 / 2) ^ 2
  have hdom : ∀ᶠ T : ℕ in atTop, ∀ δ ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      ‖(((T : ℝ) * (Real.exp (-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a + δ) ^ 2) / (T : ℝ)) - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ))‖ ≤ B := by
    filter_upwards [eventually_ge_atTop 1] with T hT δ hδ
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hδ_abs : |δ| ≤ 1 / 2 := by
      rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), Set.mem_Ioc] at hδ
      rw [abs_le]; constructor <;> linarith
    let c : ℝ := 2 * Real.pi ^ 2 * β * ((q : ℝ) + a + δ) ^ 2
    have hc0 : 0 ≤ c := by dsimp only [c]; positivity
    have hle_B : c ≤ B := by
      dsimp only [c, B]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htri : |(q : ℝ) + a + δ| ≤ |(q : ℝ) + a| + 1 / 2 :=
        (abs_add_le ((q : ℝ) + a) δ).trans (by linarith)
      nlinarith [sq_abs ((q : ℝ) + a + δ), abs_nonneg ((q : ℝ) + a + δ)]
    have hbound : |(T : ℝ) * (Real.exp (-c / (T : ℝ)) - 1)| ≤ c := by
      have hu : 0 ≤ c / (T : ℝ) := div_nonneg hc0 hTpos.le
      have hexp_le1 : Real.exp (-c / (T : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_div]; linarith)
      have hexp_ge : 1 - c / (T : ℝ) ≤ Real.exp (-c / (T : ℝ)) := by
        have := Real.add_one_le_exp (-c / (T : ℝ))
        rw [neg_div] at this ⊢; linarith
      rw [abs_mul, abs_of_pos hTpos, abs_of_nonpos (sub_nonpos.mpr hexp_le1)]
      have h1 : 1 - Real.exp (-c / (T : ℝ)) ≤ c / (T : ℝ) := by linarith
      calc (T : ℝ) * -(Real.exp (-c / (T : ℝ)) - 1) = (T : ℝ) * (1 - Real.exp (-c / (T : ℝ))) := by ring
        _ ≤ (T : ℝ) * (c / (T : ℝ)) := mul_le_mul_of_nonneg_left h1 hTpos.le
        _ = c := mul_div_cancel₀ c hTpos.ne'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * (x : ℂ) * (δ : ℂ) = ((x * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hbound.trans hle_B
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    intervalIntegrable_const ?_
  · exact Filter.Eventually.of_forall fun T => (by fun_prop : Continuous fun δ : ℝ =>
      (((T : ℝ) * (Real.exp (-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a + δ) ^ 2) / (T : ℝ)) - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) * (δ : ℂ))).aestronglyMeasurable
  · exact hdom.mono fun T hT => Filter.Eventually.of_forall hT
  · exact Filter.Eventually.of_forall fun δ _ =>
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_mul_exp_sub_one_atTop (2 * Real.pi ^ 2 * β * ((q : ℝ) + a + δ) ^ 2))).mul_const _

/-- **Order 2, Open constant-boundary (`ψ_L = ψ_R = 1`) with nonzero `dirichletKernel` and `I_0`:**
if `β > 0`, `dirichletKernel N (θ + α) ≠ 0`, and `∫ δ in (-1 / 2)..(1 / 2), exp(i (θ + α) δ) ≠ 0`,
then `AOpen1Trunc β θ α T N m → exp(-i m α)` as `T → ∞` (`ξ = -α`). -/
theorem tendsto_AOpen1Trunc_atTop_T_of_ne_zero {β : ℝ} (hβ : 0 < β) (N : ℕ)
    {θ α : ℝ} (hD : dirichletKernel N (θ + α) ≠ 0)
    (hI0 : (∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))) ≠ 0)
    (m : ℤ) :
    Tendsto (fun T : ℕ => AOpen1Trunc β θ α T N m) atTop
      (𝓝 (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)))) := by
  let I0 : ℂ := ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))
  have hterm : ∀ q : ℤ, ∀ a : ℝ,
      Tendsto (fun T : ℕ => ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((rotorWeight β T ((q : ℝ) + a + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)))
        atTop (𝓝 I0) := by
    intro q a
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Filter.Eventually.of_forall fun T => (by
        unfold rotorWeight
        fun_prop : Continuous fun δ : ℝ =>
          ((rotorWeight β T ((q : ℝ) + a + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))).aestronglyMeasurable)
      ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_ge_atTop 1] with T hT
      refine Filter.Eventually.of_forall fun δ _ => ?_
      rw [rotorWeight_ratio hβ hT, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ) = (((θ + α) * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (by positivity))
    · refine Filter.Eventually.of_forall fun δ _ => ?_
      have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_rotorWeight_ratio_one hβ ((q : ℝ) + a + δ))
      simpa [Function.comp_def] using h1.mul_const (Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)))
  have hZ : Tendsto (fun T : ℕ => ZOpen1Trunc β θ α T N / (rotorWeight β T 0 : ℂ)) atTop
      (𝓝 (dirichletKernel N (θ + α) * I0)) := by
    have hrew : ∀ T : ℕ, ZOpen1Trunc β θ α T N / (rotorWeight β T 0 : ℂ) =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) *
            ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              ((rotorWeight β T ((q : ℝ) + 0 + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)) := by
      intro T; unfold ZOpen1Trunc
      rw [div_eq_mul_inv, mul_comm, ← intervalIntegral.integral_const_mul]
      have h1 : (fun δ : ℝ => (rotorWeight β T 0 : ℂ)⁻¹ *
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (rotorWeight β T ((q : ℝ) + δ) : ℂ) *
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ))) =
          fun δ => ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) *
              (((rotorWeight β T ((q : ℝ) + 0 + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))) := by
        ext δ; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
        have hexp : Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, add_zero]; push_cast; ring
      rw [h1, intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun q _ => intervalIntegral.integral_const_mul _ _
      · intro q _
        exact (continuous_const.mul ((Complex.continuous_ofReal.comp
          (((continuous_rotorWeight β T).comp (continuous_const.add continuous_id)).div_const _)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
    simp_rw [hrew]
    unfold dirichletKernel; rw [Finset.sum_mul]
    refine tendsto_finset_sum_complex _ fun q _ => (hterm q 0).const_mul _
  have hM : Tendsto (fun T : ℕ => MOpen1Trunc β θ α T N m / (rotorWeight β T 0 : ℂ)) atTop
      (𝓝 (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) * (dirichletKernel N (θ + α) * I0))) := by
    have hrew : ∀ T : ℕ, MOpen1Trunc β θ α T N m / (rotorWeight β T 0 : ℂ) =
        Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) *
              ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                ((rotorWeight β T ((q : ℝ) + (-(m : ℝ)) + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)) := by
      intro T; unfold MOpen1Trunc
      rw [div_eq_mul_inv, mul_comm, ← intervalIntegral.integral_const_mul, Finset.mul_sum]
      have h1 : (fun δ : ℝ => (rotorWeight β T 0 : ℂ)⁻¹ *
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (rotorWeight β T (((q - m : ℤ) : ℝ) + δ) : ℂ) *
            Complex.exp (Complex.I * ((θ : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ) +
              (α : ℂ) * ((((q - m : ℤ) : ℝ) + δ : ℝ) : ℂ)))) =
          fun δ => ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ))) *
              (((rotorWeight β T ((q : ℝ) + (-(m : ℝ)) + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))) := by
        ext δ; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
        have hq : (((q - m : ℤ) : ℝ) + δ) = (q : ℝ) + -(m : ℝ) + δ := by push_cast; ring
        have hexp : Complex.exp (Complex.I * ((θ : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ) +
              (α : ℂ) * ((((q - m : ℤ) : ℝ) + δ : ℝ) : ℂ))) =
            (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ))) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, hq]; push_cast; ring
      rw [h1, intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [intervalIntegral.integral_const_mul, mul_assoc]
      · intro q _
        exact (continuous_const.mul ((Complex.continuous_ofReal.comp
          (((continuous_rotorWeight β T).comp (continuous_const.add continuous_id)).div_const _)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
    simp_rw [hrew]
    refine (?_ : Tendsto (fun T : ℕ => ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) *
          ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ((rotorWeight β T ((q : ℝ) + (-(m : ℝ)) + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)))
        atTop (𝓝 (dirichletKernel N (θ + α) * I0))).const_mul _
    unfold dirichletKernel; rw [Finset.sum_mul]
    refine tendsto_finset_sum_complex _ fun q _ => (hterm q (-(m : ℝ))).const_mul _
  have hrew : ∀ᶠ T : ℕ in atTop,
      AOpen1Trunc β θ α T N m =
        (MOpen1Trunc β θ α T N m / (rotorWeight β T 0 : ℂ)) /
          (ZOpen1Trunc β θ α T N / (rotorWeight β T 0 : ℂ)) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hg0 : (rotorWeight β T 0 : ℂ) ≠ 0 := by exact_mod_cast (rotorWeight_pos hβ hT 0).ne'
    unfold AOpen1Trunc
    rw [div_div_div_cancel_right₀ hg0]
  rw [tendsto_congr' hrew]
  have hden_ne : dirichletKernel N (θ + α) * I0 ≠ 0 := mul_ne_zero hD hI0
  have hdiv : Tendsto (fun T : ℕ => (MOpen1Trunc β θ α T N m / (rotorWeight β T 0 : ℂ)) /
      (ZOpen1Trunc β θ α T N / (rotorWeight β T 0 : ℂ))) atTop
      (𝓝 ((Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) * (dirichletKernel N (θ + α) * I0)) /
        (dirichletKernel N (θ + α) * I0))) := hM.div hZ hden_ne
  rwa [mul_div_cancel_right₀ _ hden_ne] at hdiv

/-- **Order 2, Open constant-boundary (`ψ_L = ψ_R = 1`) at every Dirichlet zero in `(0, 2 π)`
(`θ + α = 2 π k / (2 N + 1)`, `N ≥ 1, 1 ≤ k ≤ 2 N`, `β > 0`, `m : ℤ`):**
`AOpen1Trunc β θ α T N m → exp(-i m α) * (1 + i m (θ + α))` as `T → ∞`
(modulus `√(1 + m² (θ + α)²) > 1` for `m ≠ 0`, equaling neither `exp(-i m α)` nor `exp(i m θ)`). -/
theorem tendsto_AOpen1Trunc_at_root {β : ℝ} (hβ : 0 < β) {N k : ℕ} (hN : 1 ≤ N)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) {θ α : ℝ}
    (hsum : θ + α = 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)) (m : ℤ) :
    Tendsto (fun T : ℕ => AOpen1Trunc β θ α T N m) atTop
      (𝓝 (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) * (1 + Complex.I * (m : ℂ) * ((θ + α : ℝ) : ℂ)))) := by
  obtain ⟨hD0, hM2_ne, hratio⟩ := dirichlet_at_root hN hk1 hk2
  rw [← hsum] at hD0 hM2_ne hratio
  have hx_pos : 0 < θ + α := by rw [hsum]; positivity
  have hx_ne : θ + α ≠ 0 := hx_pos.ne'
  have hxC_ne : ((θ + α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx_ne
  have hden_pos : 0 < 2 * (N : ℝ) + 1 := by positivity
  have harg_lo : 0 < (θ + α) / 2 := by linarith
  have harg_hi : (θ + α) / 2 < Real.pi := by
    rw [hsum, div_div, div_lt_iff₀ (by positivity)]
    have hk_lt : (k : ℝ) < 2 * (N : ℝ) + 1 := by exact_mod_cast (by omega : k < 2 * N + 1)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin ((θ + α) / 2) := Real.sin_pos_of_pos_of_lt_pi harg_lo harg_hi
  have hcos_ne : Real.cos ((θ + α) / 2) ≠ 0 := by
    intro hcos0
    rw [Real.cos_eq_zero_iff] at hcos0
    obtain ⟨j, hj⟩ := hcos0
    rw [hsum] at hj
    have hmul : (2 * k : ℝ) = (2 * (j : ℝ) + 1) * (2 * (N : ℝ) + 1) := by
      have h1 : Real.pi * (2 * (k : ℝ)) = Real.pi * ((2 * (j : ℝ) + 1) * (2 * (N : ℝ) + 1)) := by
        have := congrArg (· * (2 * (2 * (N : ℝ) + 1))) hj
        field_simp [hden_pos.ne'] at this; nlinarith
      exact mul_left_cancel₀ Real.pi_ne_zero h1
    have hZ : (2 * (k : ℤ)) = (2 * j + 1) * (2 * (N : ℤ) + 1) := by exact_mod_cast hmul
    have hodd : ((2 * j + 1) * (2 * (N : ℤ) + 1)) % 2 = 1 := by
      rw [Int.mul_emod]; norm_num [Int.add_emod, Int.mul_emod]
    have heven : (2 * (k : ℤ)) % 2 = 0 := by omega
    rw [← hZ] at hodd; omega
  have htan_ne : Real.tan ((θ + α) / 2) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin_pos.ne' hcos_ne
  have htanC_ne : (Real.tan ((θ + α) / 2) : ℂ) ≠ 0 := by exact_mod_cast htan_ne
  let I0 : ℂ := ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))
  let I1 : ℂ := ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (δ : ℂ) * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))
  have hI0_val : I0 = ((2 * Real.sin ((θ + α) / 2) / (θ + α) : ℝ) : ℂ) := integral_I0_cexp hx_ne
  have hI1_val : I1 = (1 / (Complex.I * ((θ + α : ℝ) : ℂ))) * ((Real.cos ((θ + α) / 2) : ℂ) - I0) := by
    rw [hI0_val]; exact integral_I1_cexp hx_ne
  have hI0_ne : I0 ≠ 0 := by
    rw [hI0_val]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) hsin_pos.ne') hx_ne)
  -- Helper for `T * ∫ ∑_q (rotorWeight β T (q + a + δ) / rotorWeight β T 0) exp(i (θ+α)(q+δ))`
  have hopen_slope : ∀ a : ℝ,
      Tendsto (fun T : ℕ => (T : ℂ) * ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((rotorWeight β T ((q : ℝ) + a + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ)))
        atTop
        (𝓝 (-(2 * Real.pi ^ 2 * β : ℂ) *
          (dirichletMom2 N (θ + α) * I0 + 2 * dirichletMom1 N (θ + α) * (I1 + (a : ℂ) * I0)))) := by
    intro a
    have hrew : ∀ᶠ T : ℕ in atTop,
        (T : ℂ) * ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              ((rotorWeight β T ((q : ℝ) + a + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ)) =
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) *
              ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                (((T : ℝ) * (Real.exp (-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a + δ) ^ 2) / (T : ℝ)) - 1) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)) := by
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hzero_int : (∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ))) = 0 := by
        have hpt : ∀ δ : ℝ, (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ))) = 0 := by
          intro δ
          have h1 : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ))) =
              dirichletKernel N (θ + α) * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)) := by
            unfold dirichletKernel; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [h1, hD0, zero_mul]
        simp_rw [hpt]
        exact intervalIntegral.integral_zero
      have hsub : (∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              ((rotorWeight β T ((q : ℝ) + a + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ))) =
          (∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              ((rotorWeight β T ((q : ℝ) + a + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ))) -
          (∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ))) := by
        rw [hzero_int, sub_zero]
      have hint1 : IntervalIntegrable (fun δ : ℝ =>
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((rotorWeight β T ((q : ℝ) + a + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ)))
          volume (-1 / 2) (1 / 2) :=
        intervalIntegrable_finset_sum _ fun q _ =>
          ((Complex.continuous_ofReal.comp
            (((continuous_rotorWeight β T).comp (continuous_const.add continuous_id)).div_const _)).mul
            (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.add continuous_id))))).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun δ : ℝ =>
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ)))
          volume (-1 / 2) (1 / 2) :=
        intervalIntegrable_finset_sum _ fun q _ =>
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)))).intervalIntegrable _ _
      rw [hsub, ← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_const_mul]
      have hintegrand : (fun δ : ℝ => (T : ℂ) *
            ((∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                ((rotorWeight β T ((q : ℝ) + a + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ))) -
              (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ))))) =
          fun δ => ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) *
              ((((T : ℝ) * (Real.exp (-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a + δ) ^ 2) / (T : ℝ)) - 1) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))) := by
        ext δ
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [rotorWeight_ratio hβ hT ((q : ℝ) + a + δ)]
        have hexp : Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]
        ring
      rw [hintegrand, intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun q _ => intervalIntegral.integral_const_mul _ _
      · intro q _
        have hc_exp : Continuous (fun δ : ℝ =>
            Real.exp (-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a + δ) ^ 2) / (T : ℝ))) :=
          Real.continuous_exp.comp
            (((continuous_const.mul ((continuous_const.add continuous_id).pow 2)).neg).div_const _)
        exact (continuous_const.mul ((Complex.continuous_ofReal.comp
          (continuous_const.mul (hc_exp.sub continuous_const))).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
    rw [tendsto_congr' hrew]
    -- Evaluate the target sum of integrals in terms of `dirichletMom2`, `dirichletMom1`, `I0`, `I1`
    let I2 : ℂ := ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((a : ℂ) + (δ : ℂ)) ^ 2 *
      Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))
    have hterm_int : ∀ q : ℤ,
        Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) *
          (∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ((-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a + δ) ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))) =
        -(2 * Real.pi ^ 2 * β : ℂ) *
          ((q : ℂ) ^ 2 * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) * I0 +
            2 * ((q : ℂ) * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ))) * (I1 + (a : ℂ) * I0) +
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) * I2) := by
      intro q
      have hdecomp : (fun δ : ℝ =>
            ((-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a + δ) ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))) =
          fun δ : ℝ => (-(2 * Real.pi ^ 2 * β : ℂ) * (q : ℂ) ^ 2) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)) +
            ((-(2 * Real.pi ^ 2 * β : ℂ) * (2 * (q : ℂ))) *
              ((δ : ℂ) * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))) +
            ((-(2 * Real.pi ^ 2 * β : ℂ) * (2 * (q : ℂ) * (a : ℂ))) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)) +
            (-(2 * Real.pi ^ 2 * β : ℂ)) *
              (((a : ℂ) + (δ : ℂ)) ^ 2 * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))))) := by
        ext δ; push_cast; ring
      have hcE : Continuous (fun δ : ℝ => Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hc0 : Continuous (fun δ : ℝ => (-(2 * Real.pi ^ 2 * β : ℂ) * (q : ℂ) ^ 2) *
          Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))) := continuous_const.mul hcE
      have hc1 : Continuous (fun δ : ℝ => (-(2 * Real.pi ^ 2 * β : ℂ) * (2 * (q : ℂ))) *
          ((δ : ℂ) * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)))) :=
        continuous_const.mul (Complex.continuous_ofReal.mul hcE)
      have hc2 : Continuous (fun δ : ℝ => (-(2 * Real.pi ^ 2 * β : ℂ) * (2 * (q : ℂ) * (a : ℂ))) *
          Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))) := continuous_const.mul hcE
      have hc3 : Continuous (fun δ : ℝ => (-(2 * Real.pi ^ 2 * β : ℂ)) *
          (((a : ℂ) + (δ : ℂ)) ^ 2 * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)))) :=
        continuous_const.mul (((continuous_const.add Complex.continuous_ofReal).pow 2).mul hcE)
      have hc23 : Continuous (fun δ : ℝ =>
          (-(2 * Real.pi ^ 2 * β : ℂ) * (2 * (q : ℂ) * (a : ℂ))) *
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)) +
          (-(2 * Real.pi ^ 2 * β : ℂ)) *
            (((a : ℂ) + (δ : ℂ)) ^ 2 * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)))) :=
        hc2.add hc3
      have hc123 : Continuous (fun δ : ℝ =>
          (-(2 * Real.pi ^ 2 * β : ℂ) * (2 * (q : ℂ))) *
            ((δ : ℂ) * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))) +
          ((-(2 * Real.pi ^ 2 * β : ℂ) * (2 * (q : ℂ) * (a : ℂ))) *
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)) +
          (-(2 * Real.pi ^ 2 * β : ℂ)) *
            (((a : ℂ) + (δ : ℂ)) ^ 2 * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ))))) :=
        hc1.add hc23
      rw [hdecomp,
        intervalIntegral.integral_add (hc0.intervalIntegrable _ _) (hc123.intervalIntegrable _ _),
        intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc23.intervalIntegrable _ _),
        intervalIntegral.integral_add (hc2.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [I0, I1, I2]
      ring
    have hlim_eq : -(2 * Real.pi ^ 2 * β : ℂ) *
          (dirichletMom2 N (θ + α) * I0 + 2 * dirichletMom1 N (θ + α) * (I1 + (a : ℂ) * I0)) =
        ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ)) *
            ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              ((-(2 * Real.pi ^ 2 * β * ((q : ℝ) + a + δ) ^ 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (δ : ℂ)) := by
      simp_rw [hterm_int, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hD_term : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (q : ℂ))) * I2 = 0 := by
        change dirichletKernel N (θ + α) * I2 = 0
        rw [hD0, zero_mul]
      rw [hD_term, add_zero]
      unfold dirichletMom2 dirichletMom1
      ring
    rw [hlim_eq]
    refine tendsto_finset_sum_complex _ fun q _ =>
      (tendsto_integral_exp_slope_uniform β hβ q a (θ + α)).const_mul _
  -- Specialize `hopen_slope` to `a = 0` (denominator) and `a = -m` (numerator)
  have hZ : Tendsto (fun T : ℕ => (T : ℂ) * (ZOpen1Trunc β θ α T N / (rotorWeight β T 0 : ℂ))) atTop
      (𝓝 (-(2 * Real.pi ^ 2 * β : ℂ) * (dirichletMom2 N (θ + α) * I0 + 2 * dirichletMom1 N (θ + α) * I1))) := by
    have hrew : ∀ T : ℕ, (T : ℂ) * (ZOpen1Trunc β θ α T N / (rotorWeight β T 0 : ℂ)) =
        (T : ℂ) * ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((rotorWeight β T ((q : ℝ) + 0 + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ)) := by
      intro T; unfold ZOpen1Trunc
      rw [div_eq_mul_inv, mul_comm _ ((rotorWeight β T 0 : ℂ)⁻¹), ← intervalIntegral.integral_const_mul]
      refine congrArg ((T : ℂ) * ·) (intervalIntegral.integral_congr fun δ _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [add_zero, Complex.ofReal_div]; ring
    simp_rw [hrew]
    simpa using hopen_slope 0
  have hM : Tendsto (fun T : ℕ => (T : ℂ) * (MOpen1Trunc β θ α T N m / (rotorWeight β T 0 : ℂ))) atTop
      (𝓝 (Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
        (-(2 * Real.pi ^ 2 * β : ℂ) *
          (dirichletMom2 N (θ + α) * I0 + 2 * dirichletMom1 N (θ + α) * (I1 + (-(m : ℝ) : ℂ) * I0))))) := by
    have hrew : ∀ T : ℕ, (T : ℂ) * (MOpen1Trunc β θ α T N m / (rotorWeight β T 0 : ℂ)) =
        Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
          ((T : ℂ) * ∫ δ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              ((rotorWeight β T ((q : ℝ) + -(m : ℝ) + δ) / rotorWeight β T 0 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ))) := by
      intro T; unfold MOpen1Trunc
      rw [mul_left_comm (Complex.exp _), ← intervalIntegral.integral_const_mul,
        div_eq_mul_inv, mul_comm _ ((rotorWeight β T 0 : ℂ)⁻¹), ← intervalIntegral.integral_const_mul]
      refine congrArg ((T : ℂ) * ·) (intervalIntegral.integral_congr fun δ _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      have hq : (((q - m : ℤ) : ℝ) + δ) = (q : ℝ) + -(m : ℝ) + δ := by push_cast; ring
      have hexp : Complex.exp (Complex.I * ((θ : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ) +
            (α : ℂ) * ((((q - m : ℤ) : ℝ) + δ : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ) * (((q : ℝ) + δ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp, hq, Complex.ofReal_div]; ring
    simp_rw [hrew]
    exact (hopen_slope (-(m : ℝ))).const_mul _
  -- Key miracle cancellation: `S_2 * I0 + 2 * S_1 * I1 = S_2 * (2 * tan((θ+α)/2) / (θ+α)) * I0`!
  have hM1_eq : dirichletMom1 N (θ + α) = -Complex.I * (Real.tan ((θ + α) / 2) : ℂ) * dirichletMom2 N (θ + α) :=
    (div_eq_iff hM2_ne).mp hratio
  have hden_cancel : dirichletMom2 N (θ + α) * I0 + 2 * dirichletMom1 N (θ + α) * I1 =
      dirichletMom2 N (θ + α) * ((2 * (Real.tan ((θ + α) / 2) : ℂ) / ((θ + α : ℝ) : ℂ)) * I0) := by
    rw [hM1_eq, hI1_val]
    have htan_cos : (Real.tan ((θ + α) / 2) : ℂ) * (Real.cos ((θ + α) / 2) : ℂ) =
        (Real.sin ((θ + α) / 2) : ℂ) := by
      rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
      have hcosC : (Real.cos ((θ + α) / 2) : ℂ) ≠ 0 := by exact_mod_cast hcos_ne
      exact div_mul_cancel₀ _ hcosC
    have hsin_I0 : (2 : ℂ) * (Real.sin ((θ + α) / 2) : ℂ) / ((θ + α : ℝ) : ℂ) = I0 := by
      rw [hI0_val]; push_cast; ring
    have h1 : (2 * (-Complex.I * (Real.tan ((θ + α) / 2) : ℂ) * dirichletMom2 N (θ + α))) *
        ((1 / (Complex.I * ((θ + α : ℝ) : ℂ))) * ((Real.cos ((θ + α) / 2) : ℂ) - I0)) =
        dirichletMom2 N (θ + α) *
          (-(2 * ((Real.tan ((θ + α) / 2) : ℂ) * (Real.cos ((θ + α) / 2) : ℂ)) / ((θ + α : ℝ) : ℂ)) +
            (2 * (Real.tan ((θ + α) / 2) : ℂ) / ((θ + α : ℝ) : ℂ)) * I0) := by
      field_simp [Complex.I_ne_zero, hxC_ne]; ring
    rw [h1, htan_cos, hsin_I0]; ring
  have hnum_cancel : dirichletMom2 N (θ + α) * I0 +
        2 * dirichletMom1 N (θ + α) * (I1 + (-(m : ℝ) : ℂ) * I0) =
      dirichletMom2 N (θ + α) * ((2 * (Real.tan ((θ + α) / 2) : ℂ) / ((θ + α : ℝ) : ℂ)) * I0) *
        (1 + Complex.I * (m : ℂ) * ((θ + α : ℝ) : ℂ)) := by
    have hsplit : dirichletMom2 N (θ + α) * I0 +
          2 * dirichletMom1 N (θ + α) * (I1 + (-(m : ℝ) : ℂ) * I0) =
        (dirichletMom2 N (θ + α) * I0 + 2 * dirichletMom1 N (θ + α) * I1) +
          2 * dirichletMom1 N (θ + α) * (-(m : ℝ) : ℂ) * I0 := by ring
    rw [hsplit, hden_cancel, hM1_eq]
    field_simp [hxC_ne]
    push_cast
    ring
  have h2piβ : (2 * Real.pi ^ 2 * β : ℂ) ≠ 0 := by
    have : (2 * Real.pi ^ 2 * β : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hfac_ne : (2 * (Real.tan ((θ + α) / 2) : ℂ) / ((θ + α : ℝ) : ℂ)) * I0 ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) htanC_ne) hxC_ne) hI0_ne
  have hZ_lim_ne : -(2 * Real.pi ^ 2 * β : ℂ) *
      (dirichletMom2 N (θ + α) * I0 + 2 * dirichletMom1 N (θ + α) * I1) ≠ 0 := by
    rw [hden_cancel]
    exact mul_ne_zero (neg_ne_zero.mpr h2piβ) (mul_ne_zero hM2_ne hfac_ne)
  have hrew_A : ∀ᶠ T : ℕ in atTop,
      AOpen1Trunc β θ α T N m =
        ((T : ℂ) * (MOpen1Trunc β θ α T N m / (rotorWeight β T 0 : ℂ))) /
          ((T : ℂ) * (ZOpen1Trunc β θ α T N / (rotorWeight β T 0 : ℂ))) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
    have hg0 : (rotorWeight β T 0 : ℂ) ≠ 0 := by exact_mod_cast (rotorWeight_pos hβ hT 0).ne'
    unfold AOpen1Trunc
    rw [mul_div_mul_left _ _ hTC, div_div_div_cancel_right₀ hg0]
  rw [tendsto_congr' hrew_A]
  have hdiv : Tendsto (fun T : ℕ => ((T : ℂ) * (MOpen1Trunc β θ α T N m / (rotorWeight β T 0 : ℂ))) /
      ((T : ℂ) * (ZOpen1Trunc β θ α T N / (rotorWeight β T 0 : ℂ)))) atTop
      (𝓝 ((Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) *
          (-(2 * Real.pi ^ 2 * β : ℂ) *
            (dirichletMom2 N (θ + α) * I0 + 2 * dirichletMom1 N (θ + α) * (I1 + (-(m : ℝ) : ℂ) * I0)))) /
        (-(2 * Real.pi ^ 2 * β : ℂ) * (dirichletMom2 N (θ + α) * I0 + 2 * dirichletMom1 N (θ + α) * I1)))) :=
    hM.div hZ hZ_lim_ne
  convert hdiv using 1
  congr 1
  rw [hden_cancel, hnum_cancel]
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hβC, hpiC, hM2_ne, hfac_ne]

/-- **Open constant-boundary limit at any Dirichlet zero (`N ≥ 1, 1 ≤ k ≤ 2 N`,
`θ + α = 2 π k / (2 N + 1)`, `m ≠ 0`):** the Order-2 limit `exp(-i m α) * (1 + i m (θ + α))`
has modulus strictly `> 1`, hence equals NEITHER `exp(-i m α)` NOR `exp(i m θ)`. -/
theorem AOpen1Trunc_root_neither_phase {N k : ℕ} (hN : 1 ≤ N)
    (hk1 : 1 ≤ k) (_hk2 : k ≤ 2 * N) {θ α : ℝ}
    (hsum : θ + α = 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)) {m : ℤ} (hm : m ≠ 0) :
    let L : ℂ := Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) * (1 + Complex.I * (m : ℂ) * ((θ + α : ℝ) : ℂ))
    1 < ‖L‖ ∧
    L ≠ Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) ∧
    L ≠ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  intro L
  have hx_pos : 0 < θ + α := by rw [hsum]; positivity
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hmx_ne : (m : ℝ) * (θ + α) ≠ 0 := mul_ne_zero hmR hx_pos.ne'
  have hnorm_L : 1 < ‖L‖ := by
    dsimp only [L]
    rw [norm_mul,
      show -Complex.I * (m : ℂ) * (α : ℂ) = ((-((m : ℝ) * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsq : 1 < ‖(1 + Complex.I * (m : ℂ) * ((θ + α : ℝ) : ℂ))‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (1 + Complex.I * (m : ℂ) * ((θ + α : ℝ) : ℂ)).re = 1 := by
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have him : (1 + Complex.I * (m : ℂ) * ((θ + α : ℝ) : ℂ)).im = (m : ℝ) * (θ + α) := by
        simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre, him]
      nlinarith [sq_pos_of_ne_zero hmx_ne]
    nlinarith [norm_nonneg (1 + Complex.I * (m : ℂ) * ((θ + α : ℝ) : ℂ))]
  have hne_alpha : L ≠ Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) := by
    intro h; have hn := congrArg norm h
    rw [show -Complex.I * (m : ℂ) * (α : ℂ) = ((-((m : ℝ) * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I] at hn
    linarith
  have hne_theta : L ≠ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
    intro h; have hn := congrArg norm h
    rw [show Complex.I * (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I] at hn
    linarith
  exact ⟨hnorm_L, hne_alpha, hne_theta⟩

/-! ## Headline Provenance Records -/

/-- Headline provenance for large-`T` boundary comparison & winding sector decomposition (`Ai:2022htq#CLAIM-01`). -/
def boundary_largeT_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_166.ZOpen_periodic_gamma_iff_zero"
  kind := .claim
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 113
    lineEnd := 113
    latexLabel := none
  }
  assumptions := ["Ai:2022htq#ASSUMP-04"]
  validityLimits := ["Ai:2022htq#LIMIT-01", "Ai:2022htq#LIMIT-02"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

/-- Headline provenance for effective vertex phase extraction (`Ai:2022htq#EQ-07`). -/
def vertexPhase_eq07_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_166.tendsto_APerTrunc_atTop_T_of_dirichlet_ne_zero"
  kind := .equation
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 168
    lineEnd := 171
    latexLabel := some "eq:eff:operator"
  }
  assumptions := ["Ai:2022htq#ASSUMP-06"]
  validityLimits := ["Ai:2022htq#LIMIT-03"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

/-- Headline provenance for comparison of `ξ = -α`, `ξ = θ`, and Dirichlet-zero breakdown (`Ai:2022htq#CLAIM-02`). -/
def vertexPhase_claim02_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_166.tendsto_APerTrunc_at_root"
  kind := .claim
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 172
    lineEnd := 172
    latexLabel := none
  }
  assumptions := ["Ai:2022htq#ASSUMP-06"]
  validityLimits := ["Ai:2022htq#LIMIT-03"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_166
