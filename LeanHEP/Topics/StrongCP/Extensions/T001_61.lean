/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_42
import LeanHEP.Topics.StrongCP.Extensions.T001_56
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Concrete Bessel kernel for charge cutoffs (T001-61)

Ai:2024cnp, arXiv:2404.16026v2, `cpconservation.tex`, L592–638
(EQ-08, EQ-09, EQ-11, EQ-12, EQ-13), and Ai:2025quf, arXiv:2511.04216v1,
`clearingcomment.tex`, L257–261 (EQ-11).
This constructs the analytic kernel of T001-28 from the integral in T001-27.
The sum over pairs of nonnegative integers with fixed difference is identified
by T001-42's coefficient extraction. Grouping by the sum of two signed
indices then gives convolution. The mean value theorem for log I₀ reduces
the shift limit to the fixed-index asymptotics of T001-27.

These are results for the specified weights. A derivation from continuum
instantons or factorization of a gauge-theory path integral is outside this model.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: Ultra
-/

namespace LeanHEP.Topics.StrongCP.BesselKernel

open Filter GenFun AnalyticInsertion ChargeCutoff ExteriorRemoval
open PhaseFactorizedSectorModel OddRootOfUnityClassification SubleadingRootOfUnity
open scoped Topology

noncomputable section

/-- Identify all Fourier coefficients by summing fibers of the integer frequency.
The input series at angle zero ensures the weights are summable even before grouping. -/
theorem regroup {ι : Type} (d : ι → ℤ) (w : ι → ℝ) (x : ℝ)
    (h : ∀ t : ℝ, HasSum (fun p => phaseExp t ^ d p * (w p : ℂ))
      (Real.exp (x * Real.cos t) : ℂ)) :
    (∀ n : ℤ, HasSum (fun p : d ⁻¹' {n} => w p) (besselI n x)) ∧
    ∀ t : ℝ, HasSum (fun n : ℤ => phaseExp t ^ n * (besselI n x : ℂ))
      (Real.exp (x * Real.cos t) : ℂ) := by
  let g (n : ℤ) (_ : ℝ) := ∑' p : d ⁻¹' {n}, w p
  have hs : Summable w := by
    apply Complex.summable_ofReal.mp
    simpa [phaseExp] using (h 0).summable
  have hg (t : ℝ) : HasSum (fun n : ℤ => phaseExp t ^ n * (g n x : ℂ))
      (Real.exp (x * Real.cos t) : ℂ) := by
    refine ((h t).tsum_fiberwise d).congr_fun fun n => ?_
    dsimp only [g]
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    exact tsum_congr fun p => by rw [show d p = n from p.property]
  have hnorm : Summable fun n : ℤ => ‖g n x‖ :=
    (hs.hasSum.tsum_fiberwise d).summable.norm
  have eq (n : ℤ) : g n x = besselI n x := by
    apply sector_eq_besselI_of_genFun hnorm _ n
    intro t
    rw [genFun, ← (hg t).tsum_eq]
    exact tsum_congr fun j => by rw [phaseExp_zpow, mul_comm]
  constructor
  · intro n
    rw [← eq n]
    exact (hs.subtype (fun p => p ∈ d ⁻¹' {n})).hasSum
  · intro t
    simpa only [eq] using hg t

/-- Product of two absolutely convergent complex series, indexed by pairs. -/
theorem product {ι κ : Type} {f : ι → ℂ} {g : κ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

/-- Exponential series at opposite phases. No sign restriction on the argument. -/
theorem transform (x t : ℝ) :
    HasSum (fun n : ℤ => phaseExp t ^ n * (besselI n x : ℂ))
      (Real.exp (x * Real.cos t) : ℂ) := by
  let c (n : ℕ) := (x / 2) ^ n / n.factorial
  let d (p : ℕ × ℕ) : ℤ := p.1 - (p.2 : ℤ)
  refine (regroup d (fun p => c p.1 * c p.2) x ?_).2 t
  intro θ
  have he (z : ℂ) : HasSum (fun n : ℕ => z ^ n * (c n : ℂ))
      (Complex.exp (z * (x / 2))) := by
    rw [Complex.exp_eq_exp_ℂ]
    refine (NormedSpace.expSeries_div_hasSum_exp (z * ((x : ℂ) / 2))).congr_fun fun n => ?_
    simp only [c, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, mul_pow, mul_div_assoc]
  have hcos : phaseExp θ + (phaseExp θ)⁻¹ = 2 * (Real.cos θ : ℂ) := by
    simpa only [phaseExp, mul_neg, Complex.exp_neg] using exp_add_exp_neg θ
  have h := product (he (phaseExp θ)) (he (phaseExp θ)⁻¹)
  rw [← Complex.exp_add, ← add_mul, hcos, show 2 * (Real.cos θ : ℂ) * (x / 2) =
    ((x * Real.cos θ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp] at h
  refine h.congr_fun fun p => ?_
  dsimp only [d]
  rw [zpow_sub₀ (phaseExp_ne_zero θ), zpow_natCast, zpow_natCast, Complex.ofReal_mul,
    div_eq_mul_inv, inv_pow, mul_mul_mul_comm]

/-- Group the product by total charge and parametrize each fiber by its first coordinate. -/
theorem split (a b : ℝ) (k : ℤ) :
    HasSum (fun j : ℤ => (besselI j a : ℂ) * (besselI (k-j) b : ℂ))
      (besselI k (a+b) : ℂ) := by
  let d (p : ℤ × ℤ) := p.1 + p.2
  let w (p : ℤ × ℤ) := besselI p.1 a * besselI p.2 b
  have h (t : ℝ) : HasSum (fun p => phaseExp t ^ d p * (w p : ℂ))
      (Real.exp ((a+b) * Real.cos t) : ℂ) := by
    rw [add_mul, Real.exp_add, Complex.ofReal_mul]
    refine (product (transform a t) (transform b t)).congr_fun fun p => ?_
    dsimp only [d, w]
    rw [zpow_add₀ (phaseExp_ne_zero t), Complex.ofReal_mul, mul_mul_mul_comm]
  let e : ℤ ≃ (d ⁻¹' {k}) :=
    { toFun := fun j => ⟨(j, k - j), show j + (k - j) = k by abel⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨j,l⟩, hl⟩
        have hkl : j + l = k := hl
        apply Subtype.ext
        exact Prod.ext rfl (show k - j = l by omega) }
  have hs := e.hasSum_iff.mpr ((regroup d w (a+b) h).1 k)
  exact (Complex.hasSum_ofReal.mpr hs).congr_fun fun j => (Complex.ofReal_mul _ _).symm

/-- The derivative of log I₀ is asymptotic to one. The two fixed orders involved
are covered individually by the finite-index estimates of T001-27. -/
theorem log_slope :
    Tendsto (fun x => (besselI (0 - 1) x + besselI (0 + 1) x) / 2 / besselI 0 x)
      atTop (𝓝 1) := by
  have hn (n : ℤ) : Tendsto (fun x => besselI n x / besselI 0 x) atTop (𝓝 1) := by
    simpa only [besselI, div_div_div_cancel_right₀ Real.pi_ne_zero] using
      leading (all_corrections n)
  have h := ((hn (0 - 1)).add (hn (0 + 1))).div_const 2
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h
  exact h.congr fun x => by dsimp; ring

/-- Fixed forward shift. Positivity of I₀ holds on the entire real line,
so the common offset b may have either sign. -/
theorem offsets (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => besselI 0 (x+b) / besselI 0 (x+(a+b)))
      atTop (𝓝 (Real.exp (-a))) := by
  let f (x : ℝ) := Real.log (besselI 0 x)
  let g (x : ℝ) := (besselI (0 - 1) x + besselI (0 + 1) x) / 2 / besselI 0 x
  have hd (x : ℝ) : HasDerivAt f (g x) x :=
    (besselI_deriv 0 x).log (besselI_zero_pos x).ne'
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hm (x : ℝ) := exists_hasDerivAt_eq_slope f g
    (show x+b < x+(a+b) by linarith) hc.continuousOn (fun y _ => hd y)
  choose c hmem heq using hm
  have ht : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun x => (hmem x).1.le) (tendsto_atTop_add_const_right _ b tendsto_id)
  have h : Tendsto (fun x => -a * g (c x)) atTop (𝓝 (-a)) := by
    simpa only [mul_one, Function.comp_def] using (log_slope.comp ht).const_mul (-a)
  refine (Real.continuous_exp.continuousAt.tendsto.comp h).congr fun x => ?_
  have hdiff : -a * g (c x) = f (x+b) - f (x+(a+b)) := by
    have eq := heq x
    rw [show x + (a+b) - (x+b) = a by ring, eq_div_iff ha.ne'] at eq
    linarith
  rw [Function.comp_apply, hdiff, Real.exp_sub]
  simp only [f, Real.exp_log (besselI_zero_pos _)]

/-- Concrete kernel realizing all five analytic inputs simultaneously. -/
def besselKernel : Kernel where
  w x j := (besselI j x : ℂ)
  nonzero x _ := Complex.ofReal_ne_zero.mpr (besselI_zero_pos x).ne'
  transform x _ := transform x
  split a b _ _ := split a b
  expansion := by
    simp only [← Complex.ofReal_div]
    exact normalized_asymptotic
  offsets a b ha _ := by
    simpa only [Function.comp_def, Complex.ofReal_div] using
      (Complex.continuous_ofReal.tendsto _).comp (offsets a b ha)

@[simp] theorem weight (x : ℝ) (j : ℤ) : besselKernel.w x j = (besselI j x : ℂ) := rfl

/-- At θ = π/3, the same zero-charge insertion gives distinct iterated limits
for independent windows and for a total window with an unrestricted split.
In each case take the exterior argument to infinity first. -/
theorem cutoff_disagreement (b : ℝ) (hb : 0 < b) :
    let θ := Real.pi / 3
    let u := inserted besselKernel 1 b 0
    let v := besselKernel.w (1+b)
    IteratedLimit (fun N x => independent θ N N u (besselKernel.w x) /
      independent θ N N v (besselKernel.w x)) atTop atTop
      ((besselI 0 1 : ℂ) * (Real.exp (-(1/2)) : ℂ)) ∧
    IteratedLimit (fun N x => total θ N u (besselKernel.w x) /
      total θ N v (besselKernel.w x)) atTop atTop
      ((besselI 0 1 : ℂ) * (Real.exp (-1) : ℂ)) ∧
    (besselI 0 1 : ℂ) * (Real.exp (-(1/2)) : ℂ) ≠
      (besselI 0 1 : ℂ) * (Real.exp (-1) : ℂ) :=
  different_limits besselKernel b hb

/-- Independent cutoffs with the Bessel exterior retain the θ weights.
Both local sums must converge and the limiting denominator must be nonzero. -/
theorem independent_diagonal (f : ℕ) (θ α : ℝ) (O Z : ℤ → ℂ) {u v : ℂ}
    (hO : HasSum (fun j => phaseExp θ ^ j * O j) u)
    (hZ : HasSum (fun j => phaseExp θ ^ j * Z j) v) (hv : v ≠ 0) :
    IteratedLimit (fun N x => eq09Sum besselKernel f θ α N N x O /
      eq09Sum besselKernel f θ α N N x Z) atTop atTop (u / v) :=
  eq09_iteratedLimit besselKernel f θ α O Z hO hZ hv

/-- Bounded total and local cutoffs with the exterior limit first. The rephased
local sums yield the EQ-13 ratio when the leading phase sums are eventually nonzero. -/
theorem regular_diagonal (f : ℕ) (θ α : ℝ) (O Z : ℤ → ℂ) {u v : ℂ}
    (hr : ∀ᶠ N in atTop, phaseWindowSum (effAngle θ α f) N ≠ 0)
    (hO : HasSum (localWeighted f α O) u)
    (hZ : HasSum (localWeighted f α Z) v) (hv : v ≠ 0) :
    IteratedLimit (fun N x => eq12Sum besselKernel f θ α N N x O /
      eq12Sum besselKernel f θ α N N x Z) atTop atTop (u / v) :=
  eq12_iteratedLimit_regular besselKernel f θ α O Z hr hO hZ hv

/-- At nontrivial odd roots, the Bessel exterior and this specific pair of
local point masses admit no such iterated limit. -/
theorem odd_root_obstruction (f : ℕ) (θ α : ℝ) (p : ℤ) {q : ℕ}
    (ho : Odd q) (hq : 3 ≤ q) (hc : Int.gcd p q = 1)
    (hψ : effAngle θ α f = 2 * Real.pi * (p : ℝ) / q) :
    ¬ ∃ L, IteratedLimit (fun N x => eq12Sum besselKernel f θ α N N x delta1 /
      eq12Sum besselKernel f θ α N N x delta0) atTop atTop L :=
  eq12_no_outer_at_odd_root besselKernel f θ α p ho hq hc hψ

/-- The Bessel factor in EQ-12 motivates the choice of weight. Its phase
is accounted for separately by `eq12Sum`. -/
def besselKernel_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.BesselKernel.besselKernel"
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
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .unknown⟩

end

end LeanHEP.Topics.StrongCP.BesselKernel
