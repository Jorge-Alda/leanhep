/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_42
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The hypotheses of T001-42 hold for every real β

T001-42 proves that its hypotheses force g n Ω = I_n(2βΩ). The only explicit
family used there has β = 0. Any family with β ≠ 0 must be the Bessel family
itself, so this file proves that the Bessel family satisfies every hypothesis
of `sectorZ_eq_besselI`, with A = B = β. This includes the expansion of
exp(x cos t) and the addition theorem, for arguments of either sign.

`summable_of_genFun_exp` checks the value Lean assigns to a divergent sum. It
cannot satisfy the exponential identity, so absolute summability of the slice
already follows from that identity.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_42

open LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.GenFun
open LeanHEP.Topics.StrongCP.AnalyticInsertion

noncomputable section

/-- A divergent sum has value 0 in Lean, which is never an exponential. -/
theorem summable_of_genFun_exp {g : ℤ → ℝ → ℝ} {Ω x t : ℝ}
    (h : genFun g t Ω = (Real.exp (x * Real.cos t) : ℂ)) :
    Summable fun k : ℤ => ‖g k Ω‖ := by
  have hs : Summable fun k : ℤ =>
      (g k Ω : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
    by_contra hn
    rw [genFun, tsum_eq_zero_of_not_summable hn] at h
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _) h.symm
  refine hs.norm.congr fun k => ?_
  rw [norm_mul, norm_exp_int_mul, mul_one, Complex.norm_real]

/-- Fourier series of one real coefficient sequence. -/
def series (a : ℤ → ℝ) (t : ℝ) : ℂ :=
  ∑' n : ℤ, (a n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))

/-- T001-42 at one volume, without a separate summability hypothesis. -/
lemma eq_besselI {a : ℤ → ℝ} {x : ℝ}
    (h : ∀ t : ℝ, series a t = (Real.exp (x * Real.cos t) : ℂ)) (n : ℤ) : a n = besselI n x :=
  sector_eq_besselI_of_genFun (g := fun n _ => a n) (Ω := 0)
    (summable_of_genFun_exp (g := fun n _ => a n) (Ω := 0) (h 0)) h n

/-- Convolution of absolutely summable coefficients multiplies the series. -/
lemma series_conv {a b : ℤ → ℝ} (ha : Summable fun k => ‖a k‖)
    (hb : Summable fun k => ‖b k‖) (t : ℝ) :
    series (fun n => ∑' k : ℤ, a k * b (n - k)) t = series a t * series b t := by
  set F : ℤ → ℂ := fun k => (a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) with hF
  set G : ℤ → ℂ := fun k => (b k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) with hG
  have sF : Summable fun k => ‖F k‖ := ha.congr fun k => by
    rw [hF, norm_mul, norm_exp_int_mul, mul_one, Complex.norm_real]
  have sG : Summable fun k => ‖G k‖ := hb.congr fun k => by
    rw [hG, norm_mul, norm_exp_int_mul, mul_one, Complex.norm_real]
  have hprod : Summable fun p : ℤ × ℤ => F p.1 * G p.2 := summable_mul_of_summable_norm sF sG
  have hterm (n : ℤ) : ((∑' k : ℤ, a k * b (n - k) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) = ∑' k : ℤ, F k * G (n - k) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    simp only [hF, hG]
    rw [mul_mul_mul_comm, ← Complex.exp_add, Complex.ofReal_mul]
    congr 2
    push_cast
    ring
  calc series (fun n => ∑' k : ℤ, a k * b (n - k)) t
      = ∑' n : ℤ, ∑' k : ℤ, F k * G (n - k) := tsum_congr hterm
    _ = ∑' p : ℤ × ℤ, F p.1 * G p.2 := tsum_diagonal (F := fun k m => F k * G m) hprod
    _ = (∑' k, F k) * ∑' k, G k := (tsum_mul_tsum_of_summable_norm sF sG).symm

/-- Coefficients of exp((x/2) exp(i t)), supported on the nonnegative integers. -/
def ray (x : ℝ) (n : ℤ) : ℝ := if 0 ≤ n then (x / 2) ^ n.toNat / n.toNat.factorial else 0

lemma ray_natCast (x : ℝ) (k : ℕ) : ray x k = (x / 2) ^ k / k.factorial := by
  simp [ray]

lemma ray_eq_zero {x : ℝ} {n : ℤ} (h : n ∉ Set.range ((↑) : ℕ → ℤ)) : ray x n = 0 :=
  ite_eq_right fun h0 => h ⟨n.toNat, Int.toNat_of_nonneg h0⟩

lemma ray_summable (x : ℝ) : Summable fun n : ℤ => ‖ray x n‖ := by
  rw [← Function.Injective.summable_iff (Nat.cast_injective (R := ℤ))
    fun n hn => by rw [ray_eq_zero hn, norm_zero]]
  simpa only [Function.comp_def, ray_natCast] using
    NormedSpace.norm_expSeries_div_summable (x / 2)

lemma ray_series (x t : ℝ) :
    series (ray x) t = Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * t)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp
    (((x / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * t))
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine ((Function.Injective.hasSum_iff (Nat.cast_injective (R := ℤ))
    fun n hn => by rw [ray_eq_zero hn, Complex.ofReal_zero, zero_mul]).mp
      (h.congr_fun fun k => ?_)).tsum_eq
  rw [Function.comp_apply, ray_natCast, mul_pow, ← Complex.exp_natCast_mul]
  push_cast
  rw [mul_div_right_comm]
  congr 2
  ring

lemma reflected_series (a : ℤ → ℝ) (t : ℝ) : series (fun n => a (-n)) t = series a (-t) := by
  refine Eq.trans (tsum_congr fun n => ?_) ((Equiv.neg ℤ).tsum_eq fun n : ℤ =>
    (a n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * ((-t : ℝ) : ℂ)))
  rw [Equiv.neg_apply]
  congr 2
  push_cast
  ring

/-- The Bessel integrals are the Fourier coefficients of exp(x cos t), for every real x. -/
theorem besselI_series (x t : ℝ) :
    series (fun n => besselI n x) t = (Real.exp (x * Real.cos t) : ℂ) := by
  have h (s : ℝ) : series (fun n => ∑' k : ℤ, ray x k * ray x (-(n - k))) s =
      (Real.exp (x * Real.cos s) : ℂ) := by
    rw [series_conv (b := fun n => ray x (-n)) (ray_summable x)
        ((Equiv.neg ℤ).summable_iff.mpr (ray_summable x)), reflected_series,
      ray_series, ray_series, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    rw [Complex.cos, mul_comm Complex.I, mul_comm Complex.I]
    ring
  rw [← h t, ← funext (eq_besselI h)]

lemma besselI_summable (x : ℝ) : Summable fun n : ℤ => ‖besselI n x‖ :=
  summable_of_genFun_exp (g := fun n _ => besselI n x) (Ω := 0) (besselI_series x 0)

/-- Addition theorem, obtained from the coefficient extraction of T001-42. -/
theorem besselI_add (x y : ℝ) (n : ℤ) :
    ∑' k : ℤ, besselI k x * besselI (n - k) y = besselI n (x + y) := by
  refine eq_besselI (a := fun n => ∑' k : ℤ, besselI k x * besselI (n - k) y) (fun t => ?_) n
  rw [series_conv (besselI_summable x) (besselI_summable y), besselI_series, besselI_series,
    ← Complex.ofReal_mul, ← Real.exp_add, add_mul]

/-- The sector model with weights I_n(2βΩ). -/
def besselModel (β : ℝ) : PhaseFactorizedSectorModel where
  g n Ω := besselI n (2 * β * Ω)
  g_neg n Ω := by simp [besselI, coeff, kernel]

lemma besselModel_genFun (β φ Ω : ℝ) : genFun (besselModel β).g φ Ω =
    Complex.exp ((Ω : ℂ) * ((2 * β * Real.cos φ : ℝ) : ℂ)) := by
  refine (besselI_series (2 * β * Ω) φ).trans ?_
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma besselModel_hasDerivAt (β φ Ω : ℝ) :
    HasDerivAt (fun Ω : ℝ => genFun (besselModel β).g φ Ω)
      (Complex.exp ((Ω : ℂ) * ((2 * β * Real.cos φ : ℝ) : ℂ)) *
        ((2 * β * Real.cos φ : ℝ) : ℂ)) Ω := by
  simp only [besselModel_genFun]
  simpa using ((hasDerivAt_id Ω).ofReal_comp.mul_const ((2 * β * Real.cos φ : ℝ) : ℂ)).cexp

/-- Every hypothesis of `sectorZ_eq_besselI` holds for the Bessel family, at every
real β (zero and negative included) and every angle, with A = B = β. -/
theorem hypotheses_hold (β θ₀ : ℝ) :
    SubvolumeConvolution ((besselModel β).sectorZ θ₀) ∧
    (∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖(besselModel β).g n Ω‖) ∧
    (∀ n : ℤ, (besselModel β).g n 0 = if n = 0 then 1 else 0) ∧
    (∀ φ Ω : ℝ, 0 ≤ Ω → DifferentiableWithinAt ℝ
      (fun Ω : ℝ => genFun (besselModel β).g φ Ω) (Set.Ici 0) Ω) ∧
    ∀ φ : ℝ, genFunH (besselModel β).g φ = β * Complex.exp (Complex.I * (φ : ℂ)) +
      β * Complex.exp (Complex.I * (-(φ : ℂ))) := by
  refine ⟨(subvolume_convolution_iff _ θ₀).mpr ⟨fun n Ω₁ Ω₂ _ _ => ?_, fun n Ω₁ Ω₂ _ _ => ?_⟩,
    fun Ω _ => besselI_summable _, fun n => ?_,
    fun φ Ω _ => (besselModel_hasDerivAt β φ Ω).differentiableAt.differentiableWithinAt,
    fun φ => ?_⟩
  · exact (summable_mul_of_summable_norm (besselI_summable (2 * β * Ω₁))
      (besselI_summable (2 * β * Ω₂))).comp_injective (i := fun k : ℤ => (k, n - k))
        fun k l h => congrArg Prod.fst h
  · exact (congrArg (besselI n) (mul_add _ _ _)).trans (besselI_add _ _ n).symm
  · exact (congrArg (besselI n) (mul_zero _)).trans (besselI_at_zero n)
  · rw [genFunH, (besselModel_hasDerivAt β φ 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)]
    push_cast
    rw [zero_mul, Complex.exp_zero, one_mul, Complex.cos, mul_comm Complex.I, mul_comm Complex.I]
    ring

/-- The weights determine β. A family with β ≠ 0 therefore differs from the one with β = 0. -/
theorem parameter_unique {β β' : ℝ}
    (h : ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → besselI n (2 * β * Ω) = besselI n (2 * β' * Ω)) :
    β = β' := by
  have hs : series (fun n => besselI n (2 * β * 1)) 0 =
      series (fun n => besselI n (2 * β' * 1)) 0 :=
    congrArg (series · 0) (funext fun n => h n 1 zero_le_one)
  rw [besselI_series, besselI_series] at hs
  simpa using Real.exp_injective (Complex.ofReal_injective hs)

/-- `sectorZ_eq_besselI` applied to the Bessel family, for any real β. The parameter it
returns is unique. -/
theorem t001_42_applies (β : ℝ) :
    ∃! β' : ℝ, ∀ (θ : ℝ) (n : ℤ) (Ω : ℝ), 0 ≤ Ω → (besselModel β).sectorZ θ n Ω =
      (besselI n (2 * β' * Ω) : ℂ) * Complex.exp (Complex.I * n * θ) := by
  obtain ⟨hconv, hsum, hnorm, hreg, hform⟩ := hypotheses_hold β 0
  obtain ⟨β', h⟩ := sectorZ_eq_besselI (besselModel β) 0 hconv hsum hnorm hreg β β hform
  refine ⟨β', h, fun γ hγ => parameter_unique fun n Ω hΩ => Complex.ofReal_injective ?_⟩
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) ((hγ 0 n Ω hΩ).symm.trans (h 0 n Ω hΩ))

end

end LeanHEP.Topics.StrongCP.Audits.R001_42
