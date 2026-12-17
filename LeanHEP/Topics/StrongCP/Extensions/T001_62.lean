/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_56

/-!
# Local moments and diagonal total-charge cutoffs (T001-62)

Ai:2024cnp (cpconservation.tex L622–638, EQ-12 and EQ-13) and Ai:2025quf
(clearingcomment.tex L257–261, EQ-11). We use the finite model of T001-56
and take x → +∞ at each fixed cutoff before sending the diagonal cutoff
N → ∞. One window M contains both local supports, independent of N and θ.
Only the effective exterior angle ψ = θ + α + mπ varies with θ.

When M₀(Z) and the applicable corrected denominators are nonzero, the
diagonal limit at an odd root exists iff M₁(O) M₀(Z) = M₀(O) M₁(Z).
Away from cancelling windows the regular value always applies under
M₀(Z) ≠ 0. With M₀(Z) = 0 the second moment enters even on regular
windows. We give an exact test for an eventually defined O(x) quotient
when M₀(O) ≠ 0, and examples showing why four moments cannot suffice.
All moments here are taken after applying the local phase.

The finite sums use the original local data, including the inverse exterior
phase on both O and Z. The limits are conditional on ChargeCutoff.Kernel.
They do not construct continuum path integrals or justify factorization
of the field theory.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.ExteriorRemoval.Moments

open Filter PhaseFactorizedSectorModel OddRootOfUnityClassification SubleadingRootOfUnity
open ChargeCutoff
open scoped Topology

noncomputable section

/-- A fixed bound on the support. The local cutoff can then be frozen at M. -/
def Supported (M : ℕ) (u : ℤ → ℂ) : Prop :=
  ∀ j : ℤ, j ∉ sectorWindow M → u j = 0

def ratio (K : Kernel) (m : ℕ) (θ α : ℝ) (O Z : ℤ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  eq12Sum K m θ α N N x O / eq12Sum K m θ α N N x Z

def correction (ψ : ℝ) : ℂ := 2 * Complex.I * (Real.tan (ψ / 2) : ℂ)

def corrected (m : ℕ) (α ψ : ℝ) (M : ℕ) (u : ℤ → ℂ) : ℂ :=
  localMoment0 m α M u + correction ψ * localMoment1 m α M u

/-- Proportionality of the first two moment pairs, without dividing by
either numerator moment. -/
def Balanced (m : ℕ) (α : ℝ) (M : ℕ) (O Z : ℤ → ℂ) : Prop :=
  localMoment1 m α M O * localMoment0 m α M Z =
    localMoment0 m α M O * localMoment1 m α M Z

variable {m M N : ℕ} {θ α ψ : ℝ} {O Z u : ℤ → ℂ}

lemma freeze (K : Kernel) (m : ℕ) (θ α x : ℝ) (hu : Supported M u) (hN : M ≤ N) :
    eq12Sum K m θ α N N x u = eq12Sum K m θ α M N x u := by
  unfold eq12Sum
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsub : sectorWindow M ⊆ sectorWindow N :=
    Finset.Icc_subset_Icc (by omega) (by omega)
  exact (Finset.sum_subset hsub fun j _ hj => by rw [hu j hj, mul_zero]).symm

lemma inner_regular (K : Kernel) (hO : Supported M O) (hZ : Supported M Z) (hN : M ≤ N)
    (hS : phaseWindowSum (effAngle θ α m) N ≠ 0) (hz : localMoment0 m α M Z ≠ 0) :
    Tendsto (ratio K m θ α O Z N) atTop
      (𝓝 (localMoment0 m α M O / localMoment0 m α M Z)) := by
  unfold ratio
  simp_rw [freeze K m θ α _ hO hN, freeze K m θ α _ hZ hN]
  have hw : window 0 M (localWeighted m α Z) ≠ 0 := by
    simpa [window, phaseExp, localMoment0] using hz
  simpa [window, phaseExp, localMoment0] using eq12_ratio_regular K m θ α M N O Z hS hw

lemma inner_cancelling (K : Kernel) (hO : Supported M O) (hZ : Supported M Z) (hN : M ≤ N)
    (hS : phaseWindowSum (effAngle θ α m) N = 0)
    (hz : corrected m α (effAngle θ α m) M Z ≠ 0) :
    Tendsto (ratio K m θ α O Z N) atTop
      (𝓝 (corrected m α (effAngle θ α m) M O / corrected m α (effAngle θ α m) M Z)) := by
  unfold ratio
  simp_rw [freeze K m θ α _ hO hN, freeze K m θ α _ hZ hN]
  exact eq12_ratio_at_phase_zero K m θ α M N O Z hS hz

lemma agreement_iff (hS : phaseWindowSum ψ N = 0)
    (hz : localMoment0 m α M Z ≠ 0) (hc : corrected m α ψ M Z ≠ 0) :
    corrected m α ψ M O / corrected m α ψ M Z =
      localMoment0 m α M O / localMoment0 m α M Z ↔ Balanced m α M O Z := by
  have ht : correction ψ ≠ 0 := by
    intro he
    exact one_sub_two_I_tan_ne_one hS (by change 1 - correction ψ = 1; rw [he, sub_zero])
  rw [div_eq_div_iff hc hz, corrected, corrected, add_mul, mul_add, add_right_inj,
    mul_assoc, mul_left_comm (localMoment0 m α M O), mul_right_inj' ht, Balanced]

/-- Every cancelling window recurs. Multiples of its odd length are regular.
This avoids any assumption that the given angle is in lowest terms. -/
lemma both_frequent (hS : phaseWindowSum ψ N = 0) :
    (∃ᶠ n in atTop, phaseWindowSum ψ n = 0) ∧
    (∃ᶠ n in atTop, phaseWindowSum ψ n ≠ 0) := by
  obtain ⟨hne, hp⟩ := (phaseWindowSum_eq_zero_iff ψ N).mp hS
  have aux (k : ℕ) : phaseExp ψ ^ (2 * ((2 * N + 1) * k)) = 1 := by
    rw [show 2 * ((2 * N + 1) * k) = (2 * N + 1) * (2 * k) by ring, pow_mul, hp, one_pow]
  constructor
  · refine frequently_atTop.2 fun k => ⟨(2 * N + 1) * k + N, ?_, ?_⟩
    · exact (Nat.le_mul_of_pos_left k (by omega : 0 < 2 * N + 1)).trans (Nat.le_add_right _ _)
    · apply (phaseWindowSum_eq_zero_iff _ _).mpr
      refine ⟨hne, ?_⟩
      rw [mul_add, add_assoc, pow_add, aux, hp, one_mul]
  · refine frequently_atTop.2 fun k => ⟨(2 * N + 1) * k,
      Nat.le_mul_of_pos_left k (by omega), ?_⟩
    intro h
    have hh := ((phaseWindowSum_eq_zero_iff _ _).mp h).2
    rw [pow_succ, aux, one_mul] at hh
    exact hne hh

lemma two_limits_iff {f : ℕ → ℝ → ℂ} {P : ℕ → Prop} {a b L : ℂ}
    (hf : ∀ᶠ n in atTop, (P n → Tendsto (f n) atTop (𝓝 a)) ∧
                         (¬ P n → Tendsto (f n) atTop (𝓝 b)))
    (hp : ∃ᶠ n in atTop, P n) (hn : ∃ᶠ n in atTop, ¬ P n) :
    IteratedLimit f atTop atTop L ↔ L = a ∧ L = b := by
  constructor
  · rintro ⟨h, hi, ho⟩
    constructor
    · apply tendsto_nhds_unique_of_frequently_eq ho tendsto_const_nhds
      exact hp.mp ((hi.and hf).mono fun _ e p => tendsto_nhds_unique e.1 (e.2.1 p))
    · apply tendsto_nhds_unique_of_frequently_eq ho tendsto_const_nhds
      exact hn.mp ((hi.and hf).mono fun _ e p => tendsto_nhds_unique e.1 (e.2.2 p))
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun _ => _, ?_, tendsto_const_nhds⟩
    exact hf.mono fun n e => (em (P n)).elim e.1 e.2

/-- On the domain where the relevant denominator coefficients survive,
there is just one possible limit. A determinant condition is needed exactly
when the exterior phase sum vanishes at some cutoff. -/
theorem diagonal_iff (K : Kernel) (hO : Supported M O) (hZ : Supported M Z)
    (hz : localMoment0 m α M Z ≠ 0)
    (hc : ∀ N, phaseWindowSum (effAngle θ α m) N = 0 →
      corrected m α (effAngle θ α m) M Z ≠ 0) (L : ℂ) :
    IteratedLimit (ratio K m θ α O Z) atTop atTop L ↔
      L = localMoment0 m α M O / localMoment0 m α M Z ∧
      ((∃ N, phaseWindowSum (effAngle θ α m) N = 0) → Balanced m α M O Z) := by
  by_cases hex : ∃ N, phaseWindowSum (effAngle θ α m) N = 0
  · obtain ⟨n, hn⟩ := hex
    obtain ⟨hp, hreg⟩ := both_frequent hn
    have hlim := two_limits_iff (f := ratio K m θ α O Z) (L := L)
      (a := corrected m α (effAngle θ α m) M O / corrected m α (effAngle θ α m) M Z)
      (b := localMoment0 m α M O / localMoment0 m α M Z)
      ((eventually_ge_atTop M).mono fun N hN =>
        ⟨fun h => inner_cancelling K hO hZ hN h (hc N h), fun h => inner_regular K hO hZ hN h hz⟩)
      hp hreg
    rw [hlim, ← agreement_iff (O := O) hn hz (hc n hn)]
    exact ⟨fun h => ⟨h.2, fun _ => h.1.symm.trans h.2⟩,
      fun h => ⟨h.1.trans (h.2 ⟨n, hn⟩).symm, h.1⟩⟩
  · have hlim : ∀ᶠ N in atTop, Tendsto (ratio K m θ α O Z N) atTop
        (𝓝 (localMoment0 m α M O / localMoment0 m α M Z)) :=
      (eventually_ge_atTop M).mono fun N hN =>
        inner_regular K hO hZ hN (fun h => hex ⟨N, h⟩) hz
    constructor
    · rintro ⟨g, hg, hl⟩
      exact ⟨tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds
        ((hg.and hlim).mono fun _ h => tendsto_nhds_unique h.1 h.2), fun h => (hex h).elim⟩
    · rintro ⟨rfl, _⟩
      exact ⟨fun _ => _, hlim, tendsto_const_nhds⟩

/-- At reduced odd order q the cancelling class is N = qk + (q−1)/2.
If the determinant is nonzero, its limit differs from the regular class. -/
theorem odd_root_iff (K : Kernel) (hO : Supported M O) (hZ : Supported M Z)
    (hz : localMoment0 m α M Z ≠ 0) (hc : corrected m α (effAngle θ α m) M Z ≠ 0)
    (p : ℤ) {q : ℕ} (ho : Odd q) (hq : 3 ≤ q) (hcop : Int.gcd p q = 1)
    (hψ : effAngle θ α m = 2 * Real.pi * (p : ℝ) / q) :
    (∃ L, IteratedLimit (ratio K m θ α O Z) atTop atTop L) ↔ Balanced m α M O Z := by
  have hex : ∃ N, phaseWindowSum (effAngle θ α m) N = 0 := by
    rw [hψ]
    exact ⟨q * 0 + (q - 1) / 2, (phaseWindowSum_odd_rat_eq_zero_iff p ho hq hcop _).mpr ⟨0, rfl⟩⟩
  simp only [diagonal_iff K hO hZ hz (fun _ _ => hc), hex, true_implies, exists_eq_left]

/-- At every effective angle with a cancelling window the corrected
denominator must be nonzero. No condition on tan is imposed elsewhere. -/
theorem all_angles_iff (K : Kernel) (hO : Supported M O) (hZ : Supported M Z)
    (hz : localMoment0 m α M Z ≠ 0)
    (hc : ∀ ψ N, phaseWindowSum ψ N = 0 → corrected m α ψ M Z ≠ 0) :
    (∀ θ, IteratedLimit (ratio K m θ α O Z) atTop atTop
      (localMoment0 m α M O / localMoment0 m α M Z)) ↔ Balanced m α M O Z := by
  constructor
  · intro h
    let t := 2 * Real.pi * (1 : ℤ) / (3 : ℕ) - α - (m : ℝ) * Real.pi
    have he : effAngle t α m = 2 * Real.pi * (1 : ℤ) / (3 : ℕ) := by unfold effAngle t; ring
    apply ((diagonal_iff K hO hZ hz (hc _) _).mp (h t)).2
    rw [he]
    exact ⟨1, (phaseWindowSum_odd_rat_eq_zero_iff 1 (q := 3) (by decide)
      (by decide) (by decide) 1).mpr ⟨0, rfl⟩⟩
  · intro hb θ
    exact (diagonal_iff K hO hZ hz (hc _) _).mpr ⟨rfl, fun _ => hb⟩

/-! ## The first correction on arbitrary windows -/

def localMoment2 (m : ℕ) (α : ℝ) (M : ℕ) (u : ℤ → ℂ) : ℂ :=
  ∑ j ∈ sectorWindow M, (j : ℂ) ^ 2 * localWeighted m α u j

def nextCoeff (m : ℕ) (α ψ : ℝ) (M N : ℕ) (u : ℤ → ℂ) : ℂ :=
  -(1 / 2 : ℂ) * moment2 ψ N * localMoment0 m α M u +
    moment1 ψ N * localMoment1 m α M u -
    phaseWindowSum ψ N / 2 * localMoment2 m α M u

def normalized (K : Kernel) (m : ℕ) (θ α : ℝ) (u : ℤ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  eq12Sum K m θ α N N x u / K.w x 0

lemma leading (K : Kernel) (θ α : ℝ) (m : ℕ) (hu : Supported M u) (hN : M ≤ N) :
    Tendsto (normalized K m θ α u N) atTop
      (𝓝 (localMoment0 m α M u * phaseWindowSum (effAngle θ α m) N)) := by
  unfold normalized
  simp_rw [freeze K m θ α _ hu hN, eq12Sum_eq_boundedTotal]
  simpa [window, phaseExp, localMoment0] using
    bounded_leading K (localWeighted m α u) M N (effAngle θ α m)

/-- The term quadratic in the shift survives on a regular window. -/
lemma shifted_correction (K : Kernel) (j : ℤ) (ψ : ℝ) (N : ℕ) :
    Tendsto (fun x : ℝ => (x : ℂ) *
      (window ψ N (fun k => K.w x (k-j) / K.w x 0) - phaseWindowSum ψ N))
      atTop (𝓝 (-(1 / 2 : ℂ) * moment2 ψ N + j * moment1 ψ N -
        ((j : ℂ) ^ 2 / 2) * phaseWindowSum ψ N)) := by
  have heq (x : ℝ) : (x : ℂ) *
      (window ψ N (fun k => K.w x (k-j) / K.w x 0) - phaseWindowSum ψ N) =
      ∑ k ∈ sectorWindow N, phaseExp ψ ^ k * ((x : ℂ) * (K.w x (k-j) / K.w x 0 - 1)) := by
    rw [phaseWindowSum_eq_zpow, window, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [heq]
  have hl : ∑ k ∈ sectorWindow N, phaseExp ψ ^ k * (-(((k-j : ℤ) : ℂ) ^ 2) / 2) =
      -(1 / 2 : ℂ) * moment2 ψ N + j * moment1 ψ N -
        ((j : ℂ) ^ 2 / 2) * phaseWindowSum ψ N := by
    unfold moment1 moment2
    rw [phaseWindowSum_eq_zpow, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [← hl]
  exact tendsto_finsetSum _ fun k _ => (K.expansion.subleading_quad (k-j)).const_mul _

/-- Fixed N, with the local support inside the cutoff. No interchange of
the large-x expansion with an infinite sum or the outer limit is used. -/
theorem first_correction (K : Kernel) (θ α : ℝ) (m : ℕ)
    (hu : Supported M u) (hN : M ≤ N) :
    Tendsto (fun x : ℝ => (x : ℂ) * (normalized K m θ α u N x -
      localMoment0 m α M u * phaseWindowSum (effAngle θ α m) N)) atTop
      (𝓝 (nextCoeff m α (effAngle θ α m) M N u)) := by
  let ψ := effAngle θ α m
  let v := localWeighted m α u
  have hsum (x : ℝ) : (x : ℂ) * (normalized K m θ α u N x -
      localMoment0 m α M u * phaseWindowSum ψ N) =
      ∑ j ∈ sectorWindow M, v j * ((x : ℂ) *
        (window ψ N (fun k => K.w x (k-j) / K.w x 0) - phaseWindowSum ψ N)) := by
    rw [normalized, freeze K m θ α x hu hN, eq12Sum_eq_boundedTotal]
    simp only [boundedTotal, localMoment0, div_eq_mul_inv, Finset.sum_mul,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [window, Finset.sum_mul, mul_assoc, ψ, v]
    ring
  have hcoeff : (∑ j ∈ sectorWindow M, v j *
      (-(1 / 2 : ℂ) * moment2 ψ N + j * moment1 ψ N -
        ((j : ℂ) ^ 2 / 2) * phaseWindowSum ψ N)) = nextCoeff m α ψ M N u := by
    unfold nextCoeff localMoment0 localMoment1 localMoment2
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by dsimp [v]; ring
  have h := tendsto_finsetSum (sectorWindow M) fun j _ =>
    (shifted_correction K j ψ N).const_mul (v j)
  rw [hcoeff] at h
  exact h.congr' (Eventually.of_forall fun x => (hsum x).symm)

lemma scaled (K : Kernel) (hu : Supported M u) (hN : M ≤ N)
    (h : localMoment0 m α M u * phaseWindowSum (effAngle θ α m) N = 0) :
    Tendsto (fun x : ℝ => (x : ℂ) * normalized K m θ α u N x) atTop
      (𝓝 (nextCoeff m α (effAngle θ α m) M N u)) := by
  simpa only [h, sub_zero] using first_correction K θ α m hu hN

lemma denominator_eventually_ne (K : Kernel) (hZ : Supported M Z) (hN : M ≤ N)
    (hz : localMoment0 m α M Z * phaseWindowSum (effAngle θ α m) N = 0)
    (hb : nextCoeff m α (effAngle θ α m) M N Z ≠ 0) :
    ∀ᶠ x in atTop, eq12Sum K m θ α N N x Z ≠ 0 := by
  filter_upwards [(scaled K hZ hN hz).eventually_ne hb] with x hx
  intro he
  exact hx (by rw [normalized, he, zero_div, mul_zero])

/-- When both leading terms vanish the next coefficients can still
give an ordinary finite quotient, including when both local sums vanish. -/
theorem subleading_ratio (K : Kernel) (hO : Supported M O) (hZ : Supported M Z) (hN : M ≤ N)
    (ho : localMoment0 m α M O * phaseWindowSum (effAngle θ α m) N = 0)
    (hz : localMoment0 m α M Z * phaseWindowSum (effAngle θ α m) N = 0)
    (hb : nextCoeff m α (effAngle θ α m) M N Z ≠ 0) :
    Tendsto (ratio K m θ α O Z N) atTop
      (𝓝 (nextCoeff m α (effAngle θ α m) M N O / nextCoeff m α (effAngle θ α m) M N Z)) := by
  refine ((scaled K hO hN ho).div (scaled K hZ hN hz) hb).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Pi.div_apply, normalized, ratio]
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),
    div_div_div_cancel_right₀ (K.nonzero x hx)]

/-- On a regular window with M₀(Z) = 0, the slope depends on M₂(Z). -/
theorem slope (K : Kernel) (hO : Supported M O) (hZ : Supported M Z) (hN : M ≤ N)
    (hz : localMoment0 m α M Z = 0)
    (hb : nextCoeff m α (effAngle θ α m) M N Z ≠ 0) :
    Tendsto (fun x : ℝ => ratio K m θ α O Z N x / (x : ℂ)) atTop
      (𝓝 (localMoment0 m α M O * phaseWindowSum (effAngle θ α m) N /
        nextCoeff m α (effAngle θ α m) M N Z)) := by
  refine ((leading K θ α m hO hN).div (scaled K hZ hN (mul_eq_zero_of_left hz _)) hb).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Pi.div_apply, normalized, ratio]
  rw [mul_comm (x : ℂ), div_mul_eq_div_div, div_div_div_cancel_right₀ (K.nonzero x hx)]

open Asymptotics

/-- An exact O(x) test for divergent, ordinarily defined ratios. Including
eventual nonvanishing excludes Lean's convention that division by zero is zero.
In the reverse direction, `slope` also gives the nonzero asymptotic constant. -/
theorem linear_iff (K : Kernel) (hO : Supported M O) (hZ : Supported M Z) (hN : M ≤ N)
    (hS : phaseWindowSum (effAngle θ α m) N ≠ 0)
    (ho : localMoment0 m α M O ≠ 0) (hz : localMoment0 m α M Z = 0) :
    ((∀ᶠ x in atTop, eq12Sum K m θ α N N x Z ≠ 0) ∧
      ratio K m θ α O Z N =O[atTop] (fun x : ℝ => (x : ℂ))) ↔
      nextCoeff m α (effAngle θ α m) M N Z ≠ 0 := by
  have hzero := mul_eq_zero_of_left hz (phaseWindowSum (effAngle θ α m) N)
  constructor
  · rintro ⟨hd, hbound⟩ hb
    have hs := scaled K hZ hN hzero
    rw [hb] at hs
    have hlim := (hbound.mul (isBigO_refl (normalized K m θ α Z N) atTop)).trans_tendsto hs
    apply mul_ne_zero ho hS
    apply tendsto_nhds_unique (leading K θ α m hO hN)
    refine hlim.congr' ?_
    filter_upwards [hd] with x hx
    dsimp only [ratio, normalized]
    rw [← mul_div_assoc, div_mul_cancel₀ _ hx]
  · intro hb
    have h := isTheta_of_div_tendsto_nhds_ne_zero (slope K hO hZ hN hz hb)
      (div_ne_zero (mul_ne_zero ho hS) hb)
    exact ⟨denominator_eventually_ne K hZ hN hzero hb, h.2⟩

/-- With a nonzero leading numerator and a vanishing leading denominator,
the norm tends to infinity whenever the quotient is eventually defined.
This also covers higher orders of denominator cancellation. -/
theorem norm_diverges (K : Kernel) (hO : Supported M O) (hZ : Supported M Z) (hN : M ≤ N)
    (hS : phaseWindowSum (effAngle θ α m) N ≠ 0)
    (ho : localMoment0 m α M O ≠ 0) (hz : localMoment0 m α M Z = 0)
    (hd : ∀ᶠ x in atTop, eq12Sum K m θ α N N x Z ≠ 0) :
    Tendsto (fun x => ‖ratio K m θ α O Z N x‖) atTop atTop := by
  have hn := leading K θ α m hO hN
  have h := (leading K θ α m hZ hN).div hn (mul_ne_zero ho hS)
  rw [hz, zero_mul, zero_div] at h
  have hpunct : Tendsto (normalized K m θ α Z N / normalized K m θ α O N)
      atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h, ?_⟩
    filter_upwards [hd, hn.eventually_ne (mul_ne_zero ho hS), eventually_gt_atTop (0 : ℝ)]
      with x hx hu hp
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Pi.div_apply]
    have hv : normalized K m θ α Z N x ≠ 0 := div_ne_zero hx (K.nonzero x hp)
    exact div_ne_zero hv hu
  refine (tendsto_norm_inv_nhdsNE_zero_atTop.comp hpunct).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, Pi.div_apply, normalized, ratio, inv_div,
    div_div_div_cancel_right₀ (K.nonzero x hx)]

/-- Infinitely many regular cutoffs suffice to exclude a diagonal limit.
No hypothesis about the ratio at a cancelling cutoff is needed. -/
theorem singular_no_outer (K : Kernel) (hO : Supported M O) (hZ : Supported M Z)
    (ho : localMoment0 m α M O ≠ 0) (hz : localMoment0 m α M Z = 0)
    (hd : ∀ᶠ N in atTop, phaseWindowSum (effAngle θ α m) N ≠ 0 →
      ∀ᶠ x in atTop, eq12Sum K m θ α N N x Z ≠ 0) :
    ¬ ∃ L, IteratedLimit (ratio K m θ α O Z) atTop atTop L := by
  have hf : ∃ᶠ N in atTop, phaseWindowSum (effAngle θ α m) N ≠ 0 := by
    by_cases h : ∃ N, phaseWindowSum (effAngle θ α m) N = 0
    · obtain ⟨_, he⟩ := h
      exact (both_frequent he).2
    · exact (Eventually.of_forall fun n he => h ⟨n, he⟩).frequently
  rintro ⟨_, g, hi, _⟩
  obtain ⟨N, hS, hN, hden, hlim⟩ := (hf.and_eventually
    ((eventually_ge_atTop M).and (hd.and hi))).exists
  exact not_tendsto_nhds_of_tendsto_atTop
    (norm_diverges K hO hZ hN hS ho hz (hden hS)) ‖g N‖ hlim.norm

/-! ## Ordinary division on the two classes -/

lemma coeff_at_zero (m : ℕ) (α : ℝ) (M : ℕ) (u : ℤ → ℂ) (hS : phaseWindowSum ψ N = 0) :
    nextCoeff m α ψ M N u = -(1 / 2 : ℂ) * moment2 ψ N * corrected m α ψ M u := by
  have hm := (div_eq_iff (moment2_ne_zero_of_phaseWindowSum_eq_zero hS)).mp
    (moment1_div_moment2_eq_neg_I_tan hS)
  rw [nextCoeff, corrected, correction, hS, hm]
  ring

/-- In the domain of diagonal_iff the original denominator is eventually
nonzero in x at every sufficiently large cutoff. -/
theorem defined_on_tail (K : Kernel) (hZ : Supported M Z) (hz : localMoment0 m α M Z ≠ 0)
    (hc : ∀ N, phaseWindowSum (effAngle θ α m) N = 0 →
      corrected m α (effAngle θ α m) M Z ≠ 0) :
    ∀ᶠ N in atTop, ∀ᶠ x in atTop, eq12Sum K m θ α N N x Z ≠ 0 := by
  filter_upwards [eventually_ge_atTop M] with N hN
  by_cases hS : phaseWindowSum (effAngle θ α m) N = 0
  · apply denominator_eventually_ne K hZ hN (mul_eq_zero_of_right _ hS)
    rw [coeff_at_zero _ _ _ _ hS]
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (moment2_ne_zero_of_phaseWindowSum_eq_zero hS)) (hc N hS)
  · filter_upwards [(leading K θ α m hZ hN).eventually_ne (mul_ne_zero hz hS)] with x hx
    intro he
    exact hx (by rw [normalized, he, zero_div])

/-- If the corrected denominator also vanishes, a finite ordinary inner
limit forces the corrected numerator to vanish. No converse at double
cancellation follows from the first correction. -/
theorem double_cancellation_necessary (K : Kernel) (hO : Supported M O) (hZ : Supported M Z)
    (hN : M ≤ N) (hS : phaseWindowSum (effAngle θ α m) N = 0)
    (hz : corrected m α (effAngle θ α m) M Z = 0)
    (hd : ∀ᶠ x in atTop, eq12Sum K m θ α N N x Z ≠ 0)
    {L : ℂ} (hl : Tendsto (ratio K m θ α O Z N) atTop (𝓝 L)) :
    corrected m α (effAngle θ α m) M O = 0 := by
  have hn := scaled K hO hN (mul_eq_zero_of_right _ hS)
  have hm := hl.mul (scaled K hZ hN (mul_eq_zero_of_right _ hS))
  rw [coeff_at_zero _ _ _ _ hS, hz, mul_zero, mul_zero] at hm
  rw [coeff_at_zero _ _ _ _ hS] at hn
  apply (mul_eq_zero.mp (tendsto_nhds_unique hn (hm.congr' ?_))).resolve_left
    (mul_ne_zero (by norm_num) (moment2_ne_zero_of_phaseWindowSum_eq_zero hS))
  filter_upwards [hd] with x hx
  dsimp only [ratio, normalized]
  rw [mul_left_comm, ← mul_div_assoc, div_mul_cancel₀ _ hx]

/-! ## Finite witnesses

At m = 2 and α = 0 choose Z = (1, 2, 1) on the three central sites.
Changing the insertion from δ₀ to δ₁ changes agreement to oscillation.
At m = 1 the signs alternate. Varying the outer two sites then changes
the second moment while keeping the zeroth and first moments fixed. -/

def probe (a : ℂ) (j : ℤ) : ℂ :=
  (if j = -2 then a else 0) + (if j = -1 then 1 else 0) +
  (if j = 0 then 2 - 2*a else 0) + (if j = 1 then 1 else 0) + (if j = 2 then a else 0)

lemma supported_probe (a : ℂ) : Supported 2 (probe a) := by
  intro j hj
  simp only [sectorWindow, Finset.mem_Icc] at hj
  simp [probe, show j ≠ -2 by omega, show j ≠ -1 by omega, show j ≠ 0 by omega,
    show j ≠ 1 by omega, show j ≠ 2 by omega]

lemma supported_delta0 : Supported 2 delta0 := by
  intro j hj
  simp only [sectorWindow, Finset.mem_Icc] at hj
  simp [delta0, show j ≠ 0 by omega]

lemma supported_delta1 : Supported 2 delta1 := by
  intro j hj
  simp only [sectorWindow, Finset.mem_Icc] at hj
  simp [delta1, show j ≠ 1 by omega]

lemma window_two : sectorWindow 2 = {-2, -1, 0, 1, 2} := by decide

lemma even_probe : localMoment0 2 0 2 (probe 0) = 4 ∧ localMoment1 2 0 2 (probe 0) = 0 := by
  norm_num [localMoment0, localMoment1, localWeighted, localPhase, extPhaseBase, window_two, probe]

lemma odd_probe (a : ℂ) : localMoment0 1 0 2 (probe a) = 0 ∧
    localMoment1 1 0 2 (probe a) = 0 ∧ localMoment2 1 0 2 (probe a) = 8*a - 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [localMoment0, localMoment1, localMoment2, localWeighted, localPhase, extPhaseBase,
    window_two, probe] <;> ring

lemma even_corrected (ψ : ℝ) : corrected 2 0 ψ 2 (probe 0) ≠ 0 := by
  rw [corrected, even_probe.1, even_probe.2, mul_zero, add_zero]
  norm_num

theorem convergence_example (K : Kernel) (θ : ℝ) :
    IteratedLimit (ratio K 2 θ 0 delta0 (probe 0)) atTop atTop (1/4) := by
  have hz : localMoment0 2 0 2 (probe 0) ≠ 0 := by rw [even_probe.1]; norm_num
  have hb : Balanced 2 0 2 delta0 (probe 0) := by
    simp [Balanced, localMoment1_delta0, even_probe.2]
  have h := (all_angles_iff K supported_delta0 (supported_probe 0) hz
    (fun ψ _ _ => even_corrected ψ)).mpr hb θ
  rwa [localMoment0_delta0, even_probe.1] at h

theorem oscillation_example (K : Kernel) (p : ℤ) {q : ℕ} (ho : Odd q)
    (hq : 3 ≤ q) (hcop : Int.gcd p q = 1)
    (hψ : effAngle θ 0 2 = 2 * Real.pi * (p : ℝ) / q) :
    ¬ ∃ L, IteratedLimit (ratio K 2 θ 0 delta1 (probe 0)) atTop atTop L := by
  have hz : localMoment0 2 0 2 (probe 0) ≠ 0 := by rw [even_probe.1]; norm_num
  rw [odd_root_iff K supported_delta1 (supported_probe 0) hz (even_corrected _) p ho hq hcop hψ,
    Balanced, localMoment1_delta1 _ _ (by decide : 1 ≤ 2), even_probe.1, even_probe.2]
  norm_num [localPhase, extPhaseBase]

lemma zero_angle_regular (N : ℕ) : phaseWindowSum (effAngle (-Real.pi) 0 1) N ≠ 0 := by
  have hz : (0 : ℤ) ∈ sectorWindow N := by simp [sectorWindow]
  have hn := Finset.card_pos.mpr (show (sectorWindow N).Nonempty from ⟨0, hz⟩)
  simpa [phaseWindowSum, effAngle] using hn.ne'

lemma probe_coeff (a : ℂ) (N : ℕ) (ψ : ℝ) :
    nextCoeff 1 0 ψ 2 N (probe a) = (1 - 4*a) * phaseWindowSum ψ N := by
  rw [nextCoeff, (odd_probe a).1, (odd_probe a).2.1, (odd_probe a).2.2]
  ring

theorem growth_example (K : Kernel) (hN : 2 ≤ N) :
    Tendsto (fun x : ℝ => ratio K 1 (-Real.pi) 0 delta0 (probe 0) N x / (x : ℂ))
      atTop (𝓝 1) := by
  have hb : nextCoeff 1 0 (effAngle (-Real.pi) 0 1) 2 N (probe 0) ≠ 0 := by
    simpa [probe_coeff] using zero_angle_regular N
  have h := slope K supported_delta0 (supported_probe 0) hN (odd_probe 0).1 hb
  simpa [localMoment0_delta0, probe_coeff, div_self (zero_angle_regular N)] using h

/-- Two nonzero denominator profiles with the same M₀ and M₁, and the same
numerator δ₀. Exactly one yields an eventually defined O(x) quotient.
No inference about the next nonzero order is made for the second profile. -/
theorem four_moments_insufficient (K : Kernel) (hN : 2 ≤ N) :
    localMoment0 1 0 2 (probe 0) = localMoment0 1 0 2 (probe (1/4)) ∧
    localMoment1 1 0 2 (probe 0) = localMoment1 1 0 2 (probe (1/4)) ∧
    (∀ a : ℂ, ((∀ᶠ x in atTop, eq12Sum K 1 (-Real.pi) 0 N N x (probe a) ≠ 0) ∧
      ratio K 1 (-Real.pi) 0 delta0 (probe a) N =O[atTop] (fun x : ℝ => (x : ℂ))) ↔
      a ≠ 1/4) := by
  refine ⟨(odd_probe 0).1.trans (odd_probe _).1.symm,
    (odd_probe 0).2.1.trans (odd_probe _).2.1.symm, fun a => ?_⟩
  rw [linear_iff K supported_delta0 (supported_probe a) hN (zero_angle_regular N)
    (by rw [localMoment0_delta0]; exact one_ne_zero) (odd_probe a).1, probe_coeff,
    mul_ne_zero_iff, and_iff_left (zero_angle_regular N), ne_eq, ne_eq, sub_eq_zero,
    eq_div_iff (by norm_num : (4 : ℂ) ≠ 0), mul_comm a, eq_comm]

/-- Keep the same eventually nonzero denominator for all a. Both numerator
moments in odd_probe vanish identically, yet the diagonal limit at ψ = 0
ranges over all 1 − 4a. In particular a = 0 and a = 1/4 give 1 and 0. -/
theorem common_denominator_example (K : Kernel) (a : ℂ) :
    (∀ᶠ N in atTop, ∀ᶠ x in atTop, eq12Sum K 1 (-Real.pi) 0 N N x (probe 0) ≠ 0) ∧
    IteratedLimit (ratio K 1 (-Real.pi) 0 (probe a) (probe 0)) atTop atTop (1 - 4*a) := by
  have hb (N : ℕ) : nextCoeff 1 0 (effAngle (-Real.pi) 0 1) 2 N (probe 0) ≠ 0 := by
    simpa [probe_coeff] using zero_angle_regular N
  constructor
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact denominator_eventually_ne K (supported_probe 0) hN
      (mul_eq_zero_of_left (odd_probe 0).1 _) (hb N)
  · refine ⟨fun _ => 1 - 4*a, ?_, tendsto_const_nhds⟩
    filter_upwards [eventually_ge_atTop 2] with N hN
    have h := subleading_ratio K (supported_probe a) (supported_probe 0) hN
      (mul_eq_zero_of_left (odd_probe a).1 _) (mul_eq_zero_of_left (odd_probe 0).1 _) (hb N)
    simpa [probe_coeff, mul_div_cancel_right₀ _ (zero_angle_regular N)] using h

end

def moments_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.ExteriorRemoval.Moments.diagonal_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 622
    lineEnd := 627
    latexLabel := some "eq:O1Omega:Bessel"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-01", "Ai:2024cnp#ASSUMP-03", "Ai:2024cnp#ASSUMP-04"]
  validityLimits := ["Ai:2024cnp#LIMIT-01", "Ai:2024cnp#LIMIT-03",
    "Ai:2024cnp#LIMIT-04", "Ai:2024cnp#LIMIT-05"]
  signedBy := ⟨"arossia94", "gpt-6.3-astra", .unknown⟩

end LeanHEP.Topics.StrongCP.ExteriorRemoval.Moments
