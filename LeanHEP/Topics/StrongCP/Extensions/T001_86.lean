/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_79
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Linear truncation and the first omitted Gaussian

Ai:2024cnp#DEF-02, #DEF-03, #CLAIM-03. At equality of exponential
rates the full denominator has an extra square root, so a strict gap
in exponents is unnecessary. The first omitted integer is important.
Tail monotonicity below follows T001-79.
Signed-By: @Jorge-Alda | model: gpt-6.3-astra | effort: medium
-/
namespace LeanHEP.Topics.StrongCP.LinearCut
open RotorJointNonInteger
open Filter Topology Set
open LeanHEP LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.LocalGlobal
open LeanHEP.Topics.StrongCP.LocalGlobalLimits
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.RotorJointScaling
noncomputable section

def edge (m : ℝ) := 1 / (4 * Real.pi * m)

def Z (m β : ℝ) (N : ℕ) :=
  cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) 0 (1 / 2)

theorem tail_bound {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (N : ℕ)
    (hn : edge m * β ≤ (N:ℝ)+1) :
    ‖moment 0 m β 0 (1/2) - Z m β N‖ ≤ 2 * Real.exp (-β/(8*m)) := by
  set a := 2 * Real.pi ^ 2 * m / β
  have ha_pos : 0 < a := by positivity
  have hu0_anti : Antitone (fun j : ℕ => gaussW m β ((N + 1 + j : ℕ) : ℤ)) := fun i j hij => by
    unfold gaussW; apply Real.exp_le_exp.mpr
    have hle : ((N + 1 + i : ℕ) : ℝ) ^ 2 ≤ ((N + 1 + j : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : N + 1 + i ≤ N + 1 + j)) 2
    push_cast at hle ⊢; nlinarith [ha_pos]
  have hs0 : Summable (fun j : ℕ => gaussW m β ((N + 1 + j : ℕ) : ℤ)) := by
    have h := (summable_centered_gaussian a ha_pos 0 0).comp_injective
      (Int.ofNat_injective.comp (add_left_injective (N + 1)))
    exact h.congr fun n => by
      simp only [Function.comp_def, gaussW, Int.cast_zero, sub_zero, pow_zero, one_mul,
        Int.ofNat_eq_natCast, Int.cast_natCast, add_comm n (N + 1), a]
  have hT0_b := tsum_alternating_nonneg_le (fun _ => (gaussW_pos _ _ _).le) hu0_anti hs0
  have hg : gaussW m β ((N+1:ℕ):ℤ) ≤ Real.exp (-β/(8*m)) := by
    unfold gaussW
    apply Real.exp_le_exp.mpr
    push_cast
    have h := pow_le_pow_left₀ (show 0 ≤ edge m * β by unfold edge; positivity) hn 2
    refine (mul_le_mul_of_nonpos_left h (by exact neg_nonpos.mpr ha_pos.le)).trans ?_
    unfold edge
    apply le_of_eq
    field_simp ; norm_num
  unfold Z
  rw [halfInt_full_eq_cutoff_add_tail N hm hβ, add_sub_cancel_left,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, mul_one, abs_of_nonneg hT0_b.1, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (hT0_b.2.trans hg) (by norm_num)

theorem critical_nonzero {m : ℝ} (hm : 0 < m) :
    ∀ᶠ β : ℝ in atTop, ∀ N : ℕ, ⌊edge m * β⌋₊ ≤ N → Z m β N ≠ 0 := by
  have h0 := image_moment_tendsto_half_integer m 0 0 hm 0
  simp only [pow_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h0
  have hnorm := h0.norm
  rw [show ‖(1 : ℂ) + 1‖ = 2 by norm_num] at hnorm
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop (4*(2*Real.pi*m)),
    hnorm.eventually (lt_mem_nhds (by norm_num : (1:ℝ)<2))] with β hβ hb hi
  intro N hn hz
  have he := (Nat.lt_floor_add_one (edge m * β)).le.trans
    (add_le_add_left (Nat.cast_le.mpr hn : (⌊edge m * β⌋₊:ℝ) ≤ N) 1)
  have h := tail_bound hm hβ N he
  rw [hz, sub_zero, halfInt_m0_eq_image hm hβ, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  have hs : 2 < Real.sqrt (β / (2*Real.pi*m)) := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 2), lt_div_iff₀ (by positivity)]
    norm_num
    exact hb
  have hp := Real.exp_pos (-β/(8*m))
  nlinarith [mul_lt_mul_of_pos_right hs hp, mul_lt_mul_of_pos_left hi
    (show 0 < Real.sqrt (β / (2*Real.pi*m)) * Real.exp (-β/(8*m)) by positivity)]

/-- Transfer a common normalization of all three moments to either
observable. The normalization may oscillate with parity or vanish
asymptotically. Only the limiting normalized denominator needs a gap. -/
theorem scaled {m s t : ℝ} (N : ℝ → ℕ) (D r : ℝ → ℂ) (z u v : ℂ)
    (hz : z ≠ 0)
    (h0 : Tendsto (fun β : ℝ => cutoffMoment (sectorWindow (N β)) 0
      (2*Real.pi*m/β) s t / D β) atTop (𝓝 z))
    (h1 : Tendsto (fun β : ℝ => cutoffMoment (sectorWindow (N β)) 1
      (2*Real.pi*m/β) s t / D β / r β) atTop (𝓝 u))
    (h2 : Tendsto (fun β : ℝ => cutoffMoment (sectorWindow (N β)) 2
      (2*Real.pi*m/β) s t / D β / (r β)^2) atTop (𝓝 v)) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2*Real.pi*m/β) s t ≠ 0) ∧
    Tendsto (fun β : ℝ => cutoffVar (sectorWindow (N β)) m s t β * β / (r β)^2)
      atTop (𝓝 (v/z - (u/z)^2)) := by
  have he := h0.eventually (isOpen_ne.mem_nhds hz)
  constructor
  · filter_upwards [he] with β h
    exact (div_ne_zero_iff.mp h).1
  refine ((h2.div h0 hz).sub ((h1.div h0 hz).pow 2)).congr' ?_
  filter_upwards [he, eventually_gt_atTop (0:ℝ)] with β h hb
  obtain ⟨hZ,hD⟩ := div_ne_zero_iff.mp h
  have hβ : (β:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [Pi.div_apply, cutoffVar, normVar]
  by_cases hr : r β = 0
  · simp [hr]
  field_simp

/-- Uniform Taylor estimate at the last retained integer. Adapted from
the mean-value calculation inside T001-79, without any phase condition. -/
lemma last_diff {a : ℝ} (ha : 0 ≤ a) (m0 : ℕ) :
    let n := ((m0+2:ℕ):ℝ)
    |g0 a ((m0+1:ℕ):ℝ) - g0 a n - 2*a*n*g0 a n| ≤ 2*a+4*a^2*n^2 := by
  dsimp only
  have hcont : ContinuousOn (g0 a) (Icc ((m0 + 1 : ℕ) : ℝ) ((m0 + 2 : ℕ) : ℝ)) :=
    fun x _ => (hasDerivAt_g0 a x).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (g0 a) (Ioo ((m0 + 1 : ℕ) : ℝ) ((m0 + 2 : ℕ) : ℝ)) :=
    fun x _ => (hasDerivAt_g0 a x).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (g0 a)
    (by push_cast; linarith : ((m0 + 1 : ℕ) : ℝ) < ((m0 + 2 : ℕ) : ℝ)) hcont hdiff
  rw [(hasDerivAt_g0 a c).deriv, show ((m0 + 2 : ℕ) : ℝ) - ((m0 + 1 : ℕ) : ℝ) = 1 by push_cast; ring,
    div_one] at hslope
  have hd_eq : g0 a ((m0 + 1 : ℕ) : ℝ) - g0 a ((m0 + 2 : ℕ) : ℝ) =
    2 * a * c * Real.exp (-a * c ^ 2) := by linarith
  rw [hd_eq]; unfold g0
  -- Apply MVT to `f'(x) = (-2 a x) exp(-a x²)` on `[c, N β]`
  have hc_lt : c < ((m0+2:ℕ):ℝ) := by exact hc.2
  have hcont' : ContinuousOn (fun s => (-2 * a * s) * Real.exp (-a * s ^ 2)) (Icc c ((m0+2:ℕ):ℝ)) :=
    fun x _ => (hasDerivAt_g0_d1 a x).continuousAt.continuousWithinAt
  have hdiff' : DifferentiableOn ℝ (fun s => (-2 * a * s) * Real.exp (-a * s ^ 2)) (Ioo c ((m0+2:ℕ):ℝ)) :=
    fun x _ => (hasDerivAt_g0_d1 a x).differentiableAt.differentiableWithinAt
  obtain ⟨d, hd, hslope'⟩ := exists_deriv_eq_slope _ hc_lt hcont' hdiff'
  rw [(hasDerivAt_g0_d1 a d).deriv] at hslope'
  have hsub_eq : 2 * a * c * Real.exp (-a * c ^ 2) - 2 * a * ((m0+2:ℕ):ℝ) * Real.exp (-a * ((m0+2:ℕ):ℝ) ^ 2) =
      ((-2 * a + 4 * a ^ 2 * d ^ 2) * Real.exp (-a * d ^ 2) * (((m0+2:ℕ):ℝ) - c)) := by
    have := (eq_div_iff (by linarith : ((m0+2:ℕ):ℝ) - c ≠ 0)).mp hslope'
    linear_combination -this
  rw [hsub_eq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hlen : |((m0+2:ℕ):ℝ) - c| ≤ 1 := by
    rw [abs_of_pos (by linarith)]
    have : ((m0 + 1 : ℕ) : ℝ) < c := hc.1
    push_cast at this ⊢; linarith
  have hd0 : 0 ≤ d := by linarith [hc.1, hd.1, Nat.cast_nonneg (α := ℝ) (m0 + 1)]
  have hdN : d ≤ ((m0+2:ℕ):ℝ) := hd.2.le
  have hdsq : d ^ 2 ≤ ((m0+2:ℕ):ℝ) ^ 2 := pow_le_pow_left₀ hd0 hdN 2
  have hb2 : |-2 * a + 4 * a ^ 2 * d ^ 2| ≤ 2 * a + 4 * a ^ 2 * ((m0+2:ℕ):ℝ) ^ 2 := by
    calc _ ≤ |-2 * a| + |4 * a ^ 2 * d ^ 2| := abs_add_le _ _
      _ = 2 * a + 4 * a ^ 2 * d ^ 2 := by
          rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg ha, abs_of_nonneg (by positivity)]
      _ ≤ _ := by nlinarith [sq_nonneg a]
  calc _ ≤ ((2 * a + 4 * a ^ 2 * ((m0+2:ℕ):ℝ) ^ 2) * 1) * 1 :=
        mul_le_mul (mul_le_mul hb2 (exp_neg_sq_le_one ha d) (Real.exp_pos _).le (by positivity))
          hlen (abs_nonneg _) (by positivity)
    _ = _ := by ring

def errorBound (x a n : ℝ) :=
  (1 / (2 * Real.sin x ^ 2)) * (2*a) +
  (1 / (4 * |Real.sin x| ^ 3)) *
    (2 * (2*a + 4*a^2*(n+2)^2) + n*(12*a^2*(n+3)+8*a^3*(n+3)^3)) +
  (2*a+4*a^2*n^2)*(1/(2*Real.sin x^2))

/-- The second term has a sign. No lower bound on the Dirichlet
numerator or division by the finite partition function is used. -/
theorem signed_endpoint {m β t : ℝ} (hm : 0 < m) (hb : 0 < β)
    (ht : Real.sin (Real.pi*t) ≠ 0) (N : ℕ) (hn : 2 ≤ N) :
    let a := 2*Real.pi^2*m/β
    let x := Real.pi*t
    let n := (N:ℝ)
    |(cutoffMoment (sectorWindow N) 0 (2*Real.pi*m/β) 0 t).re -
      g0 a n * (Real.sin (x*(2*n+1))/Real.sin x -
        a*n*Real.cos (2*x*n)/Real.sin x^2)| ≤ errorBound x a n := by
  obtain ⟨j,rfl⟩ : ∃ j, N = j+2 := ⟨N-2, by omega⟩
  intro a x n
  have ha : 0 ≤ a := by unfold a; positivity
  have h := even_cos_abel1 t ht (fun k => g0 a (k:ℝ)) (j+2)
  have h0 : g0 a ((0:ℕ):ℝ) = gaussW m β 0 := g0_eq_gaussW m β 0
  have h1 : ∀ k : ℕ, g0 a ((k+1:ℕ):ℝ) = gaussW m β ((k+1:ℕ):ℤ) :=
    fun k => g0_eq_gaussW m β (k+1)
  let S := ∑ k ∈ Finset.range (j+2),
    (g0 a (k:ℝ) - g0 a ((k+1:ℕ):ℝ))*dirichletK t (k:ℤ)
  let d := g0 a ((j+1:ℕ):ℝ) - g0 a n
  let Q := fejerQ t ((j+1:ℕ):ℤ)
  have he : (cutoffMoment (sectorWindow (j+2)) 0 (2*Real.pi*m/β) 0 t).re =
      g0 a n * dirichletK t ((j+2:ℕ):ℤ) + S := by
    rw [cutoffMoment_s0_0_eq, Complex.ofReal_re]
    conv_lhs => rw [← h0]; enter [2, 2, k]; rw [← h1]
    exact h
  have hq : Q = -Real.cos (2*x*n)/(2*Real.sin x^2) := by
    unfold Q fejerQ x n
    push_cast
    ring_nf
  have hd : dirichletK t ((j+2:ℕ):ℤ) = Real.sin (x*(2*n+1))/Real.sin x := by
    unfold dirichletK
    rw [Int.cast_natCast]
  rw [he, hd]
  refine le_trans (le_of_eq (congrArg abs (show _ = (S-d*Q)+(d-2*a*n*g0 a n)*Q by
    rw [hq]; ring))) ?_
  refine (abs_add_le _ _).trans (add_le_add (g0_abel_rem_triple_bound t ht ha j) ?_)
  rw [abs_mul]
  exact mul_le_mul (last_diff ha j) (abs_fejerQ_le t _) (abs_nonneg _) (by positivity)

/-- The displayed finite error is uniformly O(1/β) for n ≤ K√β. -/
theorem error_uniform (x : ℝ) {α n K β : ℝ} (ha : 0 ≤ α) (hn : 0 ≤ n)
    (hb : 1 ≤ β) (hK : n ≤ K * Real.sqrt β) :
    errorBound x (α/β) n ≤ errorBound x α K / β := by
  let s := Real.sqrt β
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hb
  have hp : 0 < s := by linarith
  have hk : 0 ≤ K := nonneg_of_mul_nonneg_left (hn.trans hK) hp
  have he : β = s^2 := (Real.sq_sqrt (by linarith : 0 ≤ β)).symm
  have hn' : n ≤ K*s := hK
  rw [he]
  unfold errorBound
  have h2 : n+2 ≤ (K+2)*s := by linarith
  have h3 : n+3 ≤ (K+3)*s := by linarith
  calc
    _ ≤ (1 / (2 * Real.sin x ^ 2)) * (2*(α/s^2)) +
        (1 / (4 * |Real.sin x| ^ 3)) *
          (2 * (2*(α/s^2) + 4*(α/s^2)^2*((K+2)*s)^2) +
           K*s*(12*(α/s^2)^2*((K+3)*s)+8*(α/s^2)^3*((K+3)*s)^3)) +
        (2*(α/s^2)+4*(α/s^2)^2*(K*s)^2)*(1/(2*Real.sin x^2)) := by gcongr
    _ = _ := by
      generalize 1 / (2 * Real.sin x ^ 2) = c
      generalize 1 / (4 * |Real.sin x| ^ 3) = d
      field_simp

def lead (x a n : ℝ) := g0 a n * (Real.sin (x*(2*n+1))/Real.sin x -
    a*n*Real.cos (2*x*n)/Real.sin x^2)

theorem signed_form {x : ℝ} (a n : ℝ) (hx : Real.sin x ≠ 0)
    (hc : Real.cos (x*(2*n+1)) ≠ 0) :
    let φ := x*(2*n+1)
    lead x a n = g0 a n * Real.cos φ / Real.sin x *
      (Real.tan φ - a*n*(Real.cos x/Real.sin x + Real.tan φ)) := by
  intro φ
  have he : 2*x*n = φ-x := by unfold φ; ring
  unfold lead
  rw [he, Real.cos_sub, Real.tan_eq_sin_div_cos]
  change Real.cos φ ≠ 0 at hc
  change g0 a n * (Real.sin φ / _ - _) = _
  field_simp

def part (m t : ℝ) (N : ℕ) (β : ℝ) :=
  cutoffMoment (sectorWindow N) 0 (2*Real.pi*m/β) 0 t

theorem crossing {m t l u : ℝ} (N : ℕ) (hl : 0 < l) (hu : l ≤ u)
    (h1 : (part m t N l).re ≤ 0) (h2 : 0 ≤ (part m t N u).re) :
    ∃ β ∈ Icc l u, part m t N β = 0 := by
  have h : ContinuousOn (fun β => (part m t N β).re) (Icc l u) := by
    simp_rw [part, cutoffMoment_s0_0_eq, Complex.ofReal_re, gaussW]
    have hn : ∀ β ∈ Icc l u, β ≠ 0 := fun _ h => (hl.trans_le h.1).ne'
    have hg (k : ℤ) : ContinuousOn (fun β => gaussW m β k) (Icc l u) :=
      Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.div continuousOn_id hn).neg.mul continuousOn_const)
    refine (hg 0).add ?_
    apply continuousOn_finsetSum
    intro k _
    exact (hg _).mul continuousOn_const
  obtain ⟨β,hβ,he⟩ := intermediate_value_Icc hu h (show (0:ℝ) ∈
    Icc (part m t N l).re (part m t N u).re from ⟨h1,h2⟩)
  refine ⟨β,hβ,Complex.ext he ?_⟩
  rw [part, cutoffMoment_s0_0_eq, Complex.ofReal_im, Complex.zero_im]


def approx (m t : ℝ) (N : ℕ) (β : ℝ) :=
  lead (Real.pi*t) (2*Real.pi^2*m/β) N

theorem uniform {m t K β : ℝ} {N : ℕ} (hm : 0 < m)
    (ht : Real.sin (Real.pi*t) ≠ 0) (hn : 2 ≤ N) (hb : 1 ≤ β)
    (hk : (N:ℝ) ≤ K * Real.sqrt β) :
    |(part m t N β).re - approx m t N β| ≤
      errorBound (Real.pi*t) (2*Real.pi^2*m) K / β :=
  (signed_endpoint hm (by linarith : 0 < β) ht N hn).trans
    (error_uniform _ (by positivity) (by positivity) hb hk)

/-- Sufficient inequalities for an actual zero. Neither margin is
assumed to hold just from small absolute sine. -/
theorem bracket {m t K l u : ℝ} {N : ℕ} (hm : 0 < m)
    (ht : Real.sin (Real.pi*t) ≠ 0) (hn : 2 ≤ N) (hl : 1 ≤ l)
    (hu : l ≤ u) (hk : (N:ℝ) ≤ K * Real.sqrt l)
    (h1 : approx m t N l ≤ -errorBound (Real.pi*t) (2*Real.pi^2*m) K / l)
    (h2 : errorBound (Real.pi*t) (2*Real.pi^2*m) K / u ≤ approx m t N u) :
    ∃ β ∈ Icc l u, part m t N β = 0 := by
  have hp : 0 < l := by linarith
  have hK := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg N).trans hk) (Real.sqrt_pos.mpr hp)
  apply crossing N hp hu
  · have h := (abs_le.mp (uniform hm ht hn hl hk)).2
    rw [neg_div] at h1
    linarith
  · have h := (abs_le.mp (uniform hm ht hn (hl.trans hu)
      (hk.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) hK)))).1
    linarith



def amplitude (m t r c : ℝ) : ℂ :=
  ((-c / Real.sin (Real.pi*t) * r * Real.exp (-(2*Real.pi^2*m)*r^2) : ℝ) : ℂ)

lemma near_moments {m t r c : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi*t) ≠ 0)
    (N : ℝ → ℕ) (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 r))
    (hs : Tendsto (fun β => Real.sin (Real.pi*t*(2*(N β:ℝ)+1))) atTop (𝓝 0))
    (hc : Tendsto (fun β => Real.cos (Real.pi*t*(2*(N β:ℝ)+1))) atTop (𝓝 c))
    :
    Tendsto (fun β => part m t (N β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => cutoffMoment (sectorWindow (N β)) 1 (2*Real.pi*m/β) 0 t /
      (Real.sqrt β:ℂ)) atTop (𝓝 (Complex.I * amplitude m t r c)) ∧
    Tendsto (fun β : ℝ => cutoffMoment (sectorWindow (N β)) 2 (2*Real.pi*m/β) 0 t /
      (β:ℂ)) atTop (𝓝 0) := by
  let α := 2*Real.pi^2*m
  have he : Tendsto (fun β => Real.exp (-α*((N β:ℝ)/Real.sqrt β)^2)) atTop
      (𝓝 (Real.exp (-α*r^2))) :=
    (Real.continuous_exp.tendsto _).comp ((hn.pow 2).const_mul (-α))
  have hd : Tendsto (fun β => dirichletK t (N β:ℤ)) atTop (𝓝 0) := by
    simpa [dirichletK] using hs.div_const (Real.sin (Real.pi*t))
  have hB : Tendsto (fun β => 2 * sinKernelB t (N β:ℤ)) atTop
      (𝓝 (-c / Real.sin (Real.pi*t))) := by
    have H := (hc.neg.div_const (2*Real.sin (Real.pi*t))).const_mul 2
    rw [show 2*(-c/(2*Real.sin (Real.pi*t))) = -c/Real.sin (Real.pi*t) by ring] at H
    simpa [sinKernelB] using H
  have h0 := (moment0_asymp_nonint hm ht N hn).add
    ((Complex.continuous_ofReal.tendsto _).comp (hd.mul he))
  have h1 := (moment1_asymp_nonint hm ht N hn).add
    (((Complex.continuous_ofReal.tendsto _).comp ((hB.mul hn).mul he)).const_mul Complex.I)
  have h2 := (moment2_asymp_nonint hm ht N hn).add
    ((Complex.continuous_ofReal.tendsto _).comp ((hd.mul (hn.pow 2)).mul he))
  simp only [Function.comp_def, α, sub_add_cancel, zero_mul, Complex.ofReal_zero,
    zero_add] at h0 h1 h2
  exact ⟨h0,h1,h2⟩

/-- Clear the denominator only on paths on which it is eventually
nonzero. Work on either limiting cosine branch. -/
theorem near {m t r c : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi*t) ≠ 0)
    (N : ℝ → ℕ) (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 r))
    (hs : Tendsto (fun β => Real.sin (Real.pi*t*(2*(N β:ℝ)+1))) atTop (𝓝 0))
    (hc : Tendsto (fun β => Real.cos (Real.pi*t*(2*(N β:ℝ)+1))) atTop (𝓝 c))
    (hz : ∀ᶠ β in atTop, part m t (N β) β ≠ 0) :
    Tendsto (fun β => part m t (N β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 t β *
      part m t (N β) β ^ 2) atTop (𝓝 (amplitude m t r c ^ 2)) := by
  obtain ⟨h0,h1,h2⟩ := near_moments hm ht N hn hs hc
  refine ⟨h0, ?_⟩
  have H := (h2.mul h0).sub (h1.pow 2)
  rw [zero_mul, mul_pow, Complex.I_sq, neg_one_mul, zero_sub, neg_neg] at H
  refine H.congr' ?_
  filter_upwards [hz, eventually_gt_atTop (0:ℝ)] with β hβ hp
  have hsq : (Real.sqrt β : ℂ)^2 = β := by exact_mod_cast Real.sq_sqrt hp.le
  unfold part at hβ h0
  simp only [part, cutoffVar, normVar, div_pow, hsq]
  field_simp


lemma product_escape {V D : ℝ → ℂ} {A : ℂ} (ha : A ≠ 0)
    (h : Tendsto (fun β => V β * D β) atTop (𝓝 A))
    (hd : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun β => ‖V β‖) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have he := (hd.norm.const_mul b).sub h.norm
  rw [norm_zero, mul_zero, zero_sub] at he
  filter_upwards [he.eventually (gt_mem_nhds (neg_neg_of_pos (norm_pos_iff.mpr ha)))]
    with β hb
  simp only [norm_mul, sub_neg] at hb
  exact (lt_of_mul_lt_mul_right hb (norm_nonneg _)).le

set_option maxHeartbeats 600000 in
/-- At intermediate scaling, the global magnitude escapes. For the
local window the controlling denominator is βZ². This version works
on a fixed cosine branch and does not presume a Diophantine gap. -/
theorem rates {V Z : ℝ → ℂ} {A : ℂ} (hA : A ≠ 0)
    (h : Tendsto (fun β => V β * Z β ^ 2) atTop (𝓝 A))
    (hz : Tendsto Z atTop (𝓝 0)) (c : ℝ) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :
    let D := fun β : ℝ => (β : ℂ) * Z β ^ 2
    let W := fun β => localWindow c (V β) β a b
    Tendsto (fun β => ‖V β‖) atTop atTop ∧
    (Tendsto D atTop (𝓝 0) → Tendsto (fun β => ‖W β‖) atTop atTop) ∧
    (∀ d : ℂ, d ≠ 0 → Tendsto D atTop (𝓝 d) →
      Tendsto W atTop (𝓝 (c + ((b-a:ℝ):ℂ) * (A/d)))) ∧
    (Tendsto (fun β => ‖D β‖) atTop atTop → Tendsto W atTop (𝓝 (c:ℂ))) := by
  intro D W
  have hz2 := hz.pow 2
  norm_num at hz2
  refine ⟨product_escape hA h hz2, ?_, ?_, ?_⟩
  · intro hd
    have H := (hd.const_mul (c:ℂ)).add
      ((h.sub (hz2.const_mul (c:ℂ))).const_mul ((b-a:ℝ):ℂ))
    rw [mul_zero, sub_zero, zero_add] at H
    have hw : ((b-a:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hab).ne'
    apply product_escape (mul_ne_zero hw hA) _ hd
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
    have hn : (β:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold W D
    rw [localWindow_eq c _ _ ha hb]
    field_simp
  · intro d hd hd'
    apply localWindow_tendsto_of_scaled c _ ha hb
    refine (h.div hd' hd).congr' ?_
    filter_upwards [hd'.eventually (isOpen_ne.mem_nhds hd)] with β hn
    have he : Z β ^ 2 ≠ 0 := (mul_ne_zero_iff.mp (show (β:ℂ)*Z β^2 ≠ 0 from hn)).2
    exact mul_div_mul_right (V β) (β:ℂ) he
  · intro hd
    have H := h.norm.div_atTop hd
    have hv : Tendsto (fun β => V β / (β:ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine H.congr' ?_
      filter_upwards [hd.eventually (eventually_gt_atTop 0)] with β hn
      have he : Z β ^ 2 ≠ 0 := (mul_ne_zero_iff.mp (show (β:ℂ)*Z β^2 ≠ 0 from norm_pos_iff.mp hn)).2
      rw [← norm_div]
      exact congrArg norm (mul_div_mul_right (V β) (β:ℂ) he)
    simpa using localWindow_tendsto_of_scaled c hv ha hb



def phase (t : ℝ) (N : ℕ) := Real.pi*t*(2*(N:ℝ)+1)

/-- The signed detuning p competes with the endpoint term. -/
theorem signed_root {m t r p c : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi*t) ≠ 0)
    (N : ℝ → ℕ) (h2 : ∀ᶠ β in atTop, 2 ≤ N β)
    (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 r))
    (hs : Tendsto (fun β => Real.sqrt β * Real.sin (phase t (N β))) atTop (𝓝 p))
    (hc : Tendsto (fun β => Real.cos (phase t (N β))) atTop (𝓝 c)) :
    let x := Real.pi*t
    let α := 2*Real.pi^2*m
    Tendsto (fun β : ℝ => (Real.sqrt β:ℂ) * part m t (N β) β) atTop
      (𝓝 (((Real.exp (-α*r^2) * (p/Real.sin x -
        α*r*(c*Real.cos x)/Real.sin x^2) : ℝ) : ℂ))) := by
  intro x α
  let K := r+1
  let C := errorBound x α K
  have hi : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hr : Tendsto (fun β => Real.sqrt β *
      ((part m t (N β) β).re - approx m t (N β) β)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim := hi.const_mul C
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [h2, eventually_ge_atTop (1:ℝ),
      hn.eventually (gt_mem_nhds (show r < K by unfold K; linarith))] with β hN hb hK
    have hp : 0 < β := by linarith
    have hq := (div_lt_iff₀ (Real.sqrt_pos.mpr hp)).mp hK
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg β)]
    refine (mul_le_mul_of_nonneg_left (uniform hm ht hN hb hq.le)
      (Real.sqrt_nonneg β)).trans (le_of_eq ?_)
    change Real.sqrt β * (C/β) = C * (Real.sqrt β)⁻¹
    field_simp
    rw [Real.sq_sqrt hp.le, mul_comm]
  have hs0 : Tendsto (fun β => Real.sin (phase t (N β))) atTop (𝓝 0) := by
    have h := hs.mul hi
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
    have hp := Real.sqrt_pos.mpr hb
    field_simp
  have hcos := (hc.mul_const (Real.cos x)).add (hs0.mul_const (Real.sin x))
  rw [zero_mul, add_zero] at hcos
  have he := (Real.continuous_exp.tendsto _).comp ((hn.pow 2).const_mul (-α))
  have hl := hr.add (he.mul ((hs.div_const (Real.sin x)).sub
    (((hn.const_mul α).mul hcos).div_const (Real.sin x^2))))
  rw [zero_add] at hl
  have hmain : Tendsto (fun β => Real.sqrt β * (part m t (N β) β).re) atTop
      (𝓝 (Real.exp (-α*r^2)*(p/Real.sin x-α*r*(c*Real.cos x)/Real.sin x^2))) := by
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
    have hp := Real.sqrt_pos.mpr hb
    have hx : 2*x*(N β:ℝ) = phase t (N β)-x := by unfold phase x; ring
    have hE : g0 (α/β) (N β:ℝ) = Real.exp (-α*((N β:ℝ)/Real.sqrt β)^2) := by
      unfold g0
      rw [div_pow, Real.sq_sqrt hb.le]
      congr 1
      ring
    change Real.sqrt β * (_ - g0 (α/β) (N β:ℝ) *
      (Real.sin (phase t (N β))/Real.sin x - α/β*(N β:ℝ)*Real.cos (2*x*(N β:ℝ))/Real.sin x^2)) +
      Real.exp (-α*((N β:ℝ)/Real.sqrt β)^2) * _ = _
    rw [hx, Real.cos_sub, hE]
    have hxt : Real.sin x ≠ 0 := ht
    field_simp
    ring_nf
    simp only [Real.sq_sqrt hb.le]
    ring
  refine ((Complex.continuous_ofReal.tendsto _).comp hmain).congr fun β => ?_
  simp only [Function.comp_apply, part, cutoffMoment_s0_0_eq, Complex.ofReal_re, Complex.ofReal_mul]

theorem signed_scale {m t r p c : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi*t) ≠ 0)
    (N : ℝ → ℕ) (h2 : ∀ᶠ β in atTop, 2 ≤ N β)
    (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 r))
    (hs : Tendsto (fun β => Real.sqrt β * Real.sin (phase t (N β))) atTop (𝓝 p))
    (hc : Tendsto (fun β => Real.cos (phase t (N β))) atTop (𝓝 c)) :
    let x := Real.pi*t
    let α := 2*Real.pi^2*m
    Tendsto (fun β : ℝ => (β:ℂ) * part m t (N β) β ^ 2) atTop
      (𝓝 (((Real.exp (-α*r^2) * (p/Real.sin x -
        α*r*(c*Real.cos x)/Real.sin x^2) : ℝ) : ℂ)^2)) := by
  intro x α
  have H := signed_root hm ht N h2 hn hs hc
  dsimp only at H
  refine (H.pow 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hb.le]

/-- Unshifted near cancellation at intermediate scale. At zero detuning
relative to the signed endpoint correction the local magnitude escapes
too, along paths avoiding exact partition zeros. -/
theorem intermediate {m t r p c a b : ℝ} (hm : 0 < m)
    (ht : Real.sin (Real.pi*t) ≠ 0) (hr : 0 < r) (hc0 : c ≠ 0)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b)
    (N : ℝ → ℕ) (h2 : ∀ᶠ β in atTop, 2 ≤ N β)
    (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 r))
    (hs : Tendsto (fun β => Real.sqrt β * Real.sin (phase t (N β))) atTop (𝓝 p))
    (hc : Tendsto (fun β => Real.cos (phase t (N β))) atTop (𝓝 c))
    (hz : ∀ᶠ β in atTop, part m t (N β) β ≠ 0) :
    let x := Real.pi*t
    let α := 2*Real.pi^2*m
    let d := (((Real.exp (-α*r^2) * (p/Real.sin x -
        α*r*(c*Real.cos x)/Real.sin x^2) : ℝ) : ℂ)^2)
    let V := fun β => cutoffVar (sectorWindow (N β)) m 0 t β
    let B := rotorContactSusceptibility m
    let W := fun β => localWindow B (V β) β a b
    Tendsto (fun β => ‖globalSusc B (V β) β‖) atTop atTop ∧
    (d = 0 → Tendsto (fun β => ‖W β‖) atTop atTop) ∧
    (d ≠ 0 → Tendsto W atTop (𝓝 (B + ((b-a:ℝ):ℂ)*(amplitude m t r c ^ 2/d)))) := by
  intro x α d V B W
  have hi : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hs0 : Tendsto (fun β => Real.sin (phase t (N β))) atTop (𝓝 0) := by
    have h := hs.mul hi
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
    have hq := Real.sqrt_pos.mpr hp
    field_simp
  have hA : amplitude m t r c ^ 2 ≠ 0 := by
    unfold amplitude
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hc0) ht) hr.ne') (Real.exp_pos _).ne'))
  obtain ⟨h0,h⟩ := near hm ht N hn hs0 hc hz
  obtain ⟨hg,hw,hf,_⟩ := rates hA h h0 B ha hb hab
  have hd : Tendsto (fun β : ℝ => (β:ℂ)*part m t (N β) β ^ 2) atTop (𝓝 d) :=
    signed_scale hm ht N h2 hn hs hc
  refine ⟨hg.congr' ?_, fun e => hw (e ▸ hd), fun e => hf d e hd⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
  rw [globalSusc_eq B _ hp]


def first (ρ β : ℝ) : ℕ := ⌊ρ*β⌋₊+1

lemma first_lim {ρ : ℝ} (hr : 0 < ρ) :
    Tendsto (fun β : ℝ => (first ρ β:ℝ)/β) atTop (𝓝 ρ) := by
  simpa [first, add_div, one_div] using
    (tendsto_nat_floor_mul_div_atTop hr.le).add tendsto_inv_atTop_zero

def tailTerm (α ρ β : ℝ) (j k : ℕ) :=
  (-1:ℝ)^k * (((first ρ β:ℝ)+k)/β)^j *
    Real.exp ((k:ℝ)*(-α*(2*((first ρ β:ℝ)/β)+k/β)))

theorem tail_lim {α ρ : ℝ} (ha : 0 < α) (hr : 0 < ρ) (j : ℕ) :
    Tendsto (fun β => ∑' k, tailTerm α ρ β j k) atTop
      (𝓝 (ρ^j * (1+Real.exp (-α*(2*ρ)))⁻¹)) := by
  let q := Real.exp (-α*(2*ρ))
  have hq : ‖-q‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hs : Summable (fun k : ℕ => (ρ+1+(k:ℝ))^j * q^k) := by
    have hg : ‖q‖ < 1 := by rwa [norm_neg] at hq
    have H := (summable_geometric_of_norm_lt_one hg).add
      (summable_pow_mul_geometric_of_norm_lt_one j hg)
    refine Summable.of_nonneg_of_le (fun k => by dsimp [q]; positivity) ?_
      (H.mul_left ((ρ+2)^j))
    intro k
    by_cases h : k = 0
    · subst k
      simp only [Nat.cast_zero, add_zero, pow_zero, mul_one]
      exact le_trans (by gcongr; norm_num : (ρ+1)^j ≤ (ρ+2)^j)
        (le_mul_of_one_le_right (by positivity) (by have := pow_nonneg (by norm_num : (0:ℝ) ≤ 0) j; linarith))
    have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have he : ρ+1+(k:ℝ) ≤ (ρ+2)*k := by nlinarith
    have hp : 0 < q := Real.exp_pos _
    calc
      _ ≤ ((ρ+2)*(k:ℝ))^j * q^k := by gcongr
      _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr; exact le_add_of_nonneg_left (by positivity)
  have he : (∑' k : ℕ, ρ^j * (-q)^k) = ρ^j * (1+q)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hq, sub_neg_eq_add]
  rw [← he]
  refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
  · intro k
    have hk : Tendsto (fun β : ℝ => (k:ℝ)/β) atTop (𝓝 0) :=
      tendsto_id.const_div_atTop _
    have h := (((first_lim hr).add hk).pow j).const_mul ((-1:ℝ)^k)
    have h' := (Real.continuous_exp.tendsto _).comp
      (((((first_lim hr).const_mul 2).add hk).const_mul (-α)).const_mul (k:ℝ))
    have H := h.mul h'
    simp only [Function.comp_def, add_zero, Real.exp_natCast_mul] at H
    unfold tailTerm
    simp only [Real.exp_natCast_mul, add_div, show -q = (-1)*q by ring, mul_pow, q]
    convert H using 2
    ring
  · filter_upwards [eventually_ge_atTop (1:ℝ),
      (first_lim hr).eventually (gt_mem_nhds (show ρ < ρ+1 by linarith))] with β hb hN
    intro k
    have hp : 0 < β := by linarith
    have hn : ρ ≤ (first ρ β:ℝ)/β := by
      rw [le_div_iff₀ hp]
      simpa [first] using (Nat.lt_floor_add_one (ρ*β)).le
    have hk := div_nonneg (Nat.cast_nonneg (α := ℝ) k) hp.le
    unfold tailTerm
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _), add_div]
    unfold q
    rw [← Real.exp_natCast_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (add_le_add hN.le (div_le_self (by positivity) hb)) j)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonpos_left (by linarith) (by linarith)) (by positivity)))
      (Real.exp_pos _).le (by positivity)


def factor (m ρ β : ℝ) : ℂ :=
  ((2*(-1:ℝ)^first ρ β * gaussW m β (first ρ β) : ℝ) : ℂ)

def T (m ρ β : ℝ) (j : ℕ) : ℂ :=
  ((∑' k, tailTerm (2*Real.pi^2*m) ρ β j k : ℝ) : ℂ)

def F (m β : ℝ) (j : ℕ) := moment j m β 0 (1/2)
def P (m ρ β : ℝ) (j : ℕ) :=
  cutoffMoment (sectorWindow ⌊ρ*β⌋₊) j (2*Real.pi*m/β) 0 (1/2)

lemma expand_tail (m ρ : ℝ) {β : ℝ} (hb : 0 < β) (j : ℕ) :
    factor m ρ β * T m ρ β j * (β:ℂ)^j =
      ((2*(-1:ℝ)^first ρ β * ∑' k : ℕ, (-1:ℝ)^k *
        ((first ρ β+k:ℕ):ℝ)^j * gaussW m β ((first ρ β+k:ℕ):ℤ) : ℝ) : ℂ) := by
  unfold factor T
  rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold gaussW tailTerm
  push_cast
  have he : Real.exp (-(2*Real.pi^2*m/β)*((first ρ β:ℝ)+k)^2) =
      Real.exp (-(2*Real.pi^2*m/β)*(first ρ β:ℝ)^2) *
      Real.exp ((k:ℝ)*(-(2*Real.pi^2*m)*(2*((first ρ β:ℝ)/β)+k/β))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, div_pow]
  field_simp

lemma split_sum {m β : ℝ} (hm : 0 < m) (hb : 0 < β) (ρ : ℝ) (j : ℕ)
    (hj : j = 0 ∨ j = 2) :
    P m ρ β j / (β:ℂ)^j = F m β j / (β:ℂ)^j - factor m ρ β * T m ρ β j := by
  have hβ : (β:ℂ)^j ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hb.ne')
  rw [eq_sub_iff_add_eq, ← mul_left_inj' hβ, add_mul, div_mul_cancel₀ _ hβ,
    div_mul_cancel₀ _ hβ, expand_tail m ρ hb]
  rcases hj with rfl | rfl
  · simpa only [P, F, first, pow_zero, mul_one] using
      (halfInt_full_eq_cutoff_add_tail ⌊ρ*β⌋₊ hm hb).symm
  · exact (halfInt_full_m2_eq_cutoff_add_tail ⌊ρ*β⌋₊ hm hb).symm

lemma factor_norm (m ρ β : ℝ) :
    ‖factor m ρ β‖ = 2 * gaussW m β (first ρ β) := by
  rw [factor, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, mul_one, abs_of_pos two_pos, abs_of_pos (gaussW_pos _ _ _)]

lemma T_lim {m ρ : ℝ} (hm : 0 < m) (hr : 0 < ρ) (j : ℕ) :
    Tendsto (fun β => T m ρ β j) atTop
      (𝓝 ((ρ:ℂ)^j * ((1+Real.exp (-(2*Real.pi^2*m)*(2*ρ)))⁻¹:ℝ))) := by
  simpa only [T, Function.comp_def, Complex.ofReal_mul, Complex.ofReal_pow] using
    (Complex.continuous_ofReal.tendsto _).comp
      (tail_lim (show 0 < 2*Real.pi^2*m by positivity) hr j)


lemma full_ratio {m : ℝ} (hm : 0 < m) :
    Tendsto (fun β : ℝ => F m β 2 / (β:ℂ)^2 / F m β 0)
      atTop (𝓝 (halfCoefficient m 0)) := by
  obtain ⟨hn,h⟩ := connected_scaled_tendsto_half_integer m 0 0 hm (by norm_num)
  simp only [Int.cast_zero, zero_add] at hn h
  refine h.congr' ?_
  filter_upwards [hn, eventually_gt_atTop (0:ℝ)] with β hz hb
  have hm1 : moment 1 m β 0 (1 / 2) = 0 := by
    unfold moment
    let f : ℤ → ℂ := fun k => (k : ℂ) ^ 1 * weight (2 * Real.pi * m / β) 0 (1 / 2) k
    let e : ℤ ≃ ℤ := Equiv.neg ℤ
    have h1 : (∑' k : ℤ, f (e k)) = ∑' k : ℤ, f k := e.tsum_eq f
    have h2 : (∑' k : ℤ, f (e k)) = -(∑' k : ℤ, f k) := by
      rw [← tsum_neg]
      refine tsum_congr fun k => ?_
      simp only [f, e, Equiv.neg_apply, halfInt_weight_eq, gaussW, pow_one, Int.cast_neg, neg_sq]
      have hinv : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
        rw [zpow_neg]
        rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [show j + j = 2 * j by ring, zpow_mul]; norm_num
        · rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
      rw [hinv]; ring
    exact (mul_eq_zero.mp (by linear_combination h1.symm.trans h2 :
      (2 : ℂ) * (∑' k : ℤ, f k) = 0)).resolve_left two_ne_zero
  unfold F connected
  rw [hm1, zero_div, zero_pow two_ne_zero, sub_zero]
  have hβ : (β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  field_simp

lemma sub_ratio {m ρ : ℝ} (hm : 0 < m) (hr : 0 < ρ) (hlt : ρ < edge m) :
    Tendsto (fun β : ℝ => F m β 0 / factor m ρ β) atTop (𝓝 0) := by
  let α := 2*Real.pi^2*m
  have ha : 0 < α := by unfold α; positivity
  have hg : α*ρ^2 < 1/(8*m) := by
    have H := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hr.le two_ne_zero) ha
    refine H.trans_eq ?_
    unfold α edge
    field_simp
    norm_num
  let δ := (1/(8*m)-α*ρ^2)/2
  have hd : 0 < δ := by unfold δ; linarith
  have he := ((first_lim hr).pow 2).const_mul α
  have hlim : Tendsto (fun β : ℝ => 2 * β * Real.exp (-(β*δ))) atTop (𝓝 0) := by
    have H := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_mul_const hd)).const_mul (2/δ)
    rw [mul_zero] at H
    refine H.congr fun β => ?_
    simp only [Function.comp_def, id_eq, pow_one]
    field_simp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [(halfInt_full_moments_ub hm).1, eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (1/(2*Real.pi*m)),
    he.eventually (gt_mem_nhds (show α*ρ^2 < 1/(8*m)-δ by unfold δ; linarith))]
    with β h0 hb hbig hgap
  have hs : Real.sqrt (β/(2*Real.pi*m)) ≤ β := by
    rw [Real.sqrt_le_iff]
    exact ⟨hb.le, by rw [sq, div_eq_mul_one_div]; gcongr⟩
  rw [norm_div, factor_norm, div_le_iff₀ (mul_pos two_pos (gaussW_pos _ _ _))]
  refine h0.trans ?_
  have hE : Real.exp (-β/(8*m)) ≤ Real.exp (-(β*δ)) * gaussW m β (first ρ β) := by
    unfold gaussW
    rw [← Real.exp_add, Real.exp_le_exp, Int.cast_natCast]
    have h := mul_lt_mul_of_pos_left hgap hb
    change β * (α * ((first ρ β:ℝ)/β)^2) < _ at h
    rw [show -(2*Real.pi^2*m/β)*(first ρ β:ℝ)^2 =
       -(β*(α*((first ρ β:ℝ)/β)^2)) by unfold α; field_simp]
    rw [show -β/(8*m) = -(β*(1/(8*m))) by ring]
    linarith
  calc
    _ ≤ 4 * β * (Real.exp (-(β*δ)) * gaussW m β (first ρ β)) := by gcongr
    _ = _ := by ring


lemma critical_ratio {m : ℝ} (hm : 0 < m) :
    Tendsto (fun β : ℝ => factor m (edge m) β / F m β 0) atTop (𝓝 0) := by
  have h0 := image_moment_tendsto_half_integer m 0 0 hm 0
  simp only [Int.cast_zero, zero_add, pow_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero] at h0
  have hi := h0.norm
  rw [show ‖(1:ℂ)+1‖ = 2 by norm_num] at hi
  have hs : Tendsto (fun β : ℝ => Real.sqrt (β/(2*Real.pi*m))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (hs.const_div_atTop 2)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    hi.eventually (lt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with β hb hI
  have he : gaussW m β (first (edge m) β) ≤ Real.exp (-β/(8*m)) := by
    unfold gaussW
    rw [Real.exp_le_exp, Int.cast_natCast]
    have hn : edge m * β ≤ (first (edge m) β:ℝ) := by
      simpa [first] using (Nat.lt_floor_add_one (edge m*β)).le
    have H := pow_le_pow_left₀ (show 0 ≤ edge m * β by unfold edge; positivity) hn 2
    refine (mul_le_mul_of_nonpos_left H (by exact neg_nonpos.mpr (by positivity))).trans_eq ?_
    unfold edge
    field_simp
    norm_num
  rw [norm_div, factor_norm, F, halfInt_m0_eq_image hm hb, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hs' : 0 < Real.sqrt (β/(2*Real.pi*m)) := by positivity
  have H := mul_le_mul_of_nonneg_left hI.le
    (mul_pos hs' (Real.exp_pos (-β/(8*m)))).le
  nlinarith [mul_le_mul_of_nonneg_right he hs'.le]

lemma normalize {m ρ : ℝ} (hm : 0 < m) (hr : 0 < ρ)
    (D : ℝ → ℂ) (u v : ℂ)
    (hu : Tendsto (fun β => F m β 0 / D β) atTop (𝓝 u))
    (hv : Tendsto (fun β => factor m ρ β / D β) atTop (𝓝 v))
    (j : ℕ) (hj : j = 0 ∨ j = 2) :
    Tendsto (fun β : ℝ => P m ρ β j / (β:ℂ)^j / D β) atTop
      (𝓝 ((if j = 0 then 1 else halfCoefficient m 0) * u -
        v * ((ρ:ℂ)^j * ((1+Real.exp (-(2*Real.pi^2*m)*(2*ρ)))⁻¹:ℝ)))) := by
  have hn := (connected_scaled_tendsto_half_integer m 0 0 hm (by norm_num)).1
  simp only [Int.cast_zero, zero_add] at hn
  have h : Tendsto (fun β : ℝ => F m β j / (β:ℂ)^j / F m β 0) atTop
      (𝓝 (if j = 0 then 1 else halfCoefficient m 0)) := by
    rcases hj with rfl | rfl
    · simp only [pow_zero, div_one, ite_true]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hn] with β hb
      exact (div_self hb).symm
    · simpa using full_ratio hm
  refine ((h.mul hu).sub (hv.mul (T_lim hm hr j))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), hn] with β hb hz
  have he : F m β 0 ≠ 0 := hz
  rw [split_sum hm hb ρ j hj, sub_div, div_mul_div_cancel₀ he]
  ring


lemma ratio_limit {m ρ : ℝ} (D : ℝ → ℂ) {u v : ℂ} (hu : u ≠ 0)
    (h0 : Tendsto (fun β : ℝ => P m ρ β 0 / D β) atTop (𝓝 u))
    (h2 : Tendsto (fun β : ℝ => P m ρ β 2 / (β:ℂ)^2 / D β) atTop (𝓝 v)) :
    (∀ᶠ β : ℝ in atTop, Z m β ⌊ρ * β⌋₊ ≠ 0) ∧
    Tendsto (fun β : ℝ => P m ρ β 2 / Z m β ⌊ρ*β⌋₊ / (β:ℂ)^2)
      atTop (𝓝 (v/u)) := by
  have hn := h0.eventually (isOpen_ne.mem_nhds hu)
  constructor
  · filter_upwards [hn] with β h
    exact (div_ne_zero_iff.mp h).1
  refine (h2.div h0 hu).congr' ?_
  filter_upwards [hn] with β h
  have hd := (div_ne_zero_iff.mp h).2
  simp only [Pi.div_apply, div_div_div_cancel_right₀ hd]
  exact div_right_comm _ _ _

lemma linear_second {m ρ : ℝ} (hm : 0 < m) (hr : 0 < ρ) (hle : ρ ≤ edge m) :
    (∀ᶠ β : ℝ in atTop, Z m β ⌊ρ * β⌋₊ ≠ 0) ∧
    Tendsto (fun β : ℝ => cutoffMoment (sectorWindow ⌊ρ*β⌋₊) 2
      (2*Real.pi*m/β) 0 (1/2) / Z m β ⌊ρ*β⌋₊ / (β:ℂ)^2)
      atTop (𝓝 (if ρ = edge m then halfCoefficient m 0 else (ρ:ℂ)^2)) := by
  rcases hle.eq_or_lt with e|e
  · subst ρ
    have hu : Tendsto (fun β => F m β 0 / F m β 0) atTop (𝓝 1) := by
      have hn := (connected_scaled_tendsto_half_integer m 0 0 hm (by norm_num)).1
      simp only [Int.cast_zero, zero_add] at hn
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hn] with β h
      exact (div_self h).symm
    have H := normalize hm hr (fun β => F m β 0) 1 0 hu (critical_ratio hm)
    have h0 := H 0 (.inl rfl)
    have h2 := H 2 (.inr rfl)
    norm_num at h0 h2
    simpa only [P, div_one, ite_true] using ratio_limit _ one_ne_zero h0 h2
  · have hv : Tendsto (fun β => factor m ρ β / factor m ρ β) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr fun β => (div_self ?_).symm
      rw [← norm_ne_zero_iff, factor_norm]
      exact (mul_pos two_pos (gaussW_pos _ _ _)).ne'
    have H := normalize hm hr (factor m ρ) 0 1 (sub_ratio hm hr e) hv
    have h0 := H 0 (.inl rfl)
    have h2 := H 2 (.inr rfl)
    simp only [pow_zero, div_one, mul_zero, one_mul, zero_sub] at h0 h2
    let L : ℂ := (((1+Real.exp (-(2*Real.pi^2*m)*(2*ρ)))⁻¹:ℝ):ℂ)
    have hL : L ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hh := ratio_limit (factor m ρ) (neg_ne_zero.mpr hL) h0 h2
    rw [ite_eq_right e.ne]
    rw [show -((ρ:ℂ)^2 * L) / -L = (ρ:ℂ)^2 by field_simp] at hh
    exact hh

theorem linear_scaled {m ρ : ℝ} (hm : 0 < m) (hr : 0 < ρ) (hle : ρ ≤ edge m) :
    (∀ᶠ β : ℝ in atTop, Z m β ⌊ρ * β⌋₊ ≠ 0) ∧
    Tendsto (fun β : ℝ => cutoffVar (sectorWindow ⌊ρ*β⌋₊) m 0 (1/2) β / (β:ℂ))
      atTop (𝓝 (if ρ = edge m then halfCoefficient m 0 else (ρ:ℂ)^2)) := by
  obtain ⟨hn,hs⟩ := linear_second hm hr hle
  refine ⟨hn, hs.congr' (Eventually.of_forall fun β => ?_)⟩
  simp only [cutoffVar, normVar, halfInt_moment1_zero, zero_div, Z, sq]
  ring


/-- The critical slope belongs to the negative branch. The sign of
the omitted tail alternates, but cancels between moments below the
transition. At equality the full denominator wins by a square root.
Eventual nonvanishing does not exclude isolated finite-volume zeros. -/
theorem linear_orders {m ρ a b : ℝ} (hm : 0 < m) (hr : 0 < ρ)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a ≠ b) :
    let V := fun β : ℝ => cutoffVar (sectorWindow ⌊ρ*β⌋₊) m 0 (1/2) β
    let B := rotorContactSusceptibility m
    let G := fun β => (globalSusc B (V β) β).re
    let L := if ρ < edge m then (ρ:ℂ)^2 else halfCoefficient m 0
    (∀ᶠ β : ℝ in atTop, Z m β ⌊ρ*β⌋₊ ≠ 0) ∧
    Tendsto (fun β : ℝ => V β / (β:ℂ)) atTop (𝓝 L) ∧
    (ρ < edge m → Tendsto G atTop atTop) ∧
    (edge m ≤ ρ → Tendsto G atTop atBot) ∧
    Tendsto (fun β => localWindow B (V β) β a b) atTop
      (𝓝 (B + ((b-a:ℝ):ℂ)*L)) := by
  intro V B G L
  have H : (∀ᶠ β : ℝ in atTop, Z m β ⌊ρ*β⌋₊ ≠ 0) ∧
      Tendsto (fun β : ℝ => V β / (β:ℂ)) atTop (𝓝 L) := by
    rcases lt_trichotomy ρ (edge m) with h|h|h
    · simpa only [V,L,ite_eq_left_iff, h, h.ne, ite_true, ite_false] using linear_scaled hm hr h.le
    · subst ρ
      simpa [V,L] using linear_scaled hm hr le_rfl
    · obtain ⟨κ,hk,hk'⟩ := exists_between h
      have hh := (tendsto_nat_floor_mul_div_atTop hr.le).eventually (lt_mem_nhds hk')
      obtain ⟨hz,hs,_⟩ := halfInt_joint_fast_superthreshold hm hk
        (fun β => ⌊ρ*β⌋₊) (hh.mono fun _ h' => h'.le) ha hb hab
      exact ⟨hz, by simpa only [L,ite_eq_right h.not_gt] using hs⟩
  have hre := Complex.continuous_re.continuousAt.tendsto.comp H.2
  have he : (fun β : ℝ => (V β / (β:ℂ)).re * β) =ᶠ[atTop] G := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
    unfold G
    rw [globalSusc_eq _ _ hp, Complex.div_ofReal_re, div_mul_cancel₀ _ hp.ne']
  refine ⟨H.1,H.2,?_,?_,localWindow_tendsto_of_scaled B H.2 ha hb⟩
  · intro h
    have hp : 0 < L.re := by
      unfold L
      rw [ite_eq_left h, ← Complex.ofReal_pow, Complex.ofReal_re]
      positivity
    exact (Filter.Tendsto.pos_mul_atTop hp hre tendsto_id).congr' he
  · intro h
    have hneg : L.re < 0 := by
      unfold L
      rw [ite_eq_right h.not_gt]
      have e : halfCoefficient m 0 = ((-((1 / 4 : ℝ) / (4 * Real.pi ^ 2 * m ^ 2)) : ℝ) : ℂ) := by
        unfold halfCoefficient
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        push_cast
        ring
      rw [e, Complex.ofReal_re]
      exact neg_neg_of_pos (by positivity)
    exact (Filter.Tendsto.neg_mul_atTop hneg hre tendsto_id).congr' he


/-! ## Moving the endpoint
The k-independent Gaussian factor cancels from ratios. The remaining
tilt is linear in k in the exponent. -/

def M (m s t β : ℝ) (N j : ℕ) :=
  cutoffMoment (sectorWindow N) j (2*Real.pi*m/β) s t

def tilt (m t β y : ℝ) (N j : ℕ) :=
  ∑ k ∈ sectorWindow N, (k:ℂ)^j * weight (2*Real.pi*m/β) 0 t k *
    Complex.exp ((y:ℂ)*k)

theorem shift_eq (m s t β : ℝ) (N j : ℕ) :
    M m s t β N j = Complex.exp (((-(2*Real.pi^2*m)*s^2/β:ℝ):ℂ)) *
      tilt m t β (-(4*Real.pi^2*m*s)/β) N j := by
  unfold M cutoffMoment tilt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold weight
  rw [mul_assoc ((k:ℂ)^j), mul_left_comm, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 2
  ring

lemma wt_le {m β : ℝ} (hm : 0 < m) (hb : 0 < β) (t : ℝ) (k : ℤ) :
    ‖weight (2*Real.pi*m/β) 0 t k‖ ≤ 1 := by
  rw [weight_s0_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (gaussW_pos _ _ _),
    show 2 * Real.pi * Complex.I * t * (k : ℂ) = ((2 * Real.pi * t * (k : ℝ) : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact exp_neg_sq_le_one (by positivity) _

lemma tilt_bound {m β y : ℝ} (hm : 0 < m) (hb : 0 < β) (t : ℝ)
    (N j : ℕ) (hy : |y| * N ≤ 1) :
    ‖tilt m t β y N j - M m 0 t β N j - (y:ℂ)*M m 0 t β N (j+1) -
      (y:ℂ)^2/2*M m 0 t β N (j+2)‖ ≤
      (2*(N:ℝ)+1)*((N:ℝ)^j*(|y| * N)^3) := by
  unfold tilt M cutoffMoment
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hcard : ((sectorWindow N).card : ℝ) = 2*(N:ℝ)+1 := by
    unfold sectorWindow
    rw [Int.card_Icc]
    exact_mod_cast (show ((N:ℤ)+1- -N).toNat = 2*N+1 by omega)
  rw [← hcard]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (N:ℝ)^j*(|y| * N)^3) ?_).trans ?_
  swap; · simp
  intro k hk
  have hk' : ‖(k:ℂ)‖ ≤ N := by
    rw [Complex.norm_intCast]
    simp only [sectorWindow, Finset.mem_Icc] at hk
    exact_mod_cast abs_le.mpr hk
  let z := (y:ℂ)*k
  have hz : ‖z‖ ≤ |y| * N := by
    unfold z; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hk' (abs_nonneg _)
  have he : ‖Complex.exp z - (1+z+z^2/2)‖ ≤ (|y| * N)^3 := by
    have H := Complex.exp_bound (hz.trans hy) (show 0 < 3 by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at H
    exact H.trans (le_trans (mul_le_of_le_one_right (by positivity) (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) hz 3))
  have h := mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hk' j)
    (wt_le hm hb t k) (norm_nonneg _) (by positivity)) he (norm_nonneg _) (by positivity)
  rw [mul_one, ← norm_pow, ← norm_mul, ← norm_mul] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  unfold z
  ring


def R (m t β y : ℝ) (N j : ℕ) :=
  tilt m t β y N j - M m 0 t β N j - (y:ℂ)*M m 0 t β N (j+1) -
    (y:ℂ)^2/2*M m 0 t β N (j+2)

lemma Mbound {m β : ℝ} (hm : 0 < m) (hb : 0 < β) (t : ℝ) (N j : ℕ) :
    ‖M m 0 t β N j‖ ≤ (2*(N:ℝ)+1)*N^j := by
  have hcard : ((sectorWindow N).card : ℝ) = 2*(N:ℝ)+1 := by
    unfold sectorWindow
    rw [Int.card_Icc]
    exact_mod_cast (show ((N:ℤ)+1- -N).toNat = 2*N+1 by omega)
  rw [← hcard]
  unfold M cutoffMoment
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (N:ℝ)^j) ?_).trans ?_
  swap; · simp
  intro k hk
  have hk' : ‖(k:ℂ)‖ ≤ N := by
    rw [Complex.norm_intCast]
    simp only [sectorWindow, Finset.mem_Icc] at hk
    exact_mod_cast abs_le.mpr hk
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (wt_le hm hb t k)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hk' j)

lemma Rsmall {m r : ℝ} (hm : 0 < m) (t b : ℝ) (N : ℝ → ℕ)
    (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 r)) (j : ℕ) :
    Tendsto (fun β : ℝ => (Real.sqrt β:ℂ) *
      R m t β (b/β) (N β) j / (Real.sqrt β:ℂ)^j) atTop (𝓝 0) := by
  have hi : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have h := ((((hn.const_mul 2).add hi).mul (hn.pow j)).mul
    ((hn.const_mul |b|).pow 3)).mul hi
  rw [mul_zero] at h
  have hy := (hn.const_mul |b|).mul hi
  rw [mul_zero] at hy
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop (0:ℝ),
    hy.eventually (gt_mem_nhds zero_lt_one)] with β hp hh
  have hs := Real.sqrt_pos.mpr hp
  have hb : |b/β| * N β = |b| * ((N β:ℝ)/Real.sqrt β) * (Real.sqrt β)⁻¹ := by
    rw [abs_div, abs_of_pos hp]
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
  have he := tilt_bound hm hp t (N β) j (hb.trans_le hh.le)
  rw [hb] at he
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hs.le)
    (by positivity)).trans (le_of_eq ?_)
  rw [div_pow _ _ j]
  field_simp

lemma Msmall {m r : ℝ} (hm : 0 < m) (t : ℝ) (N : ℝ → ℕ)
    (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 r)) (j : ℕ) :
    Tendsto (fun β : ℝ => M m 0 t β (N β) j / (Real.sqrt β:ℂ)^(j+2))
      atTop (𝓝 0) := by
  have hi : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have h := (((hn.const_mul 2).add hi).mul (hn.pow j)).mul hi
  rw [mul_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
  have hs := Real.sqrt_pos.mpr hp
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  refine (div_le_div_of_nonneg_right (Mbound hm hp t (N β) j)
    (by positivity)).trans (le_of_eq ?_)
  rw [pow_add, div_pow _ _ j]
  field_simp


def root (β : ℝ) : ℂ := Real.sqrt β

lemma root_sq {β : ℝ} (hb : 0 < β) : root β ^ 2 = β := by
  unfold root
  exact_mod_cast Real.sq_sqrt hb.le

lemma root_inv : Tendsto (fun β => (root β)⁻¹) atTop (𝓝 0) := by
  simpa [root,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)

lemma moved {m r t : ℝ} (hm : 0 < m) (b : ℝ) (N : ℝ → ℕ)
    (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 r))
    {u z : ℂ}
    (h0 : Tendsto (fun β => root β * M m 0 t β (N β) 0) atTop (𝓝 z))
    (h1 : Tendsto (fun β => M m 0 t β (N β) 1 / root β) atTop (𝓝 u))
    (h2 : Tendsto (fun β => M m 0 t β (N β) 2 / root β ^ 2) atTop (𝓝 0)) :
    let A := fun (β : ℝ) (j : ℕ) => tilt m t β (b/β) (N β) j
    Tendsto (fun β => root β * A β 0) atTop (𝓝 (z + b*u)) ∧
    Tendsto (fun β => A β 1 / root β) atTop (𝓝 u) ∧
    Tendsto (fun β => A β 2 / root β ^ 3) atTop (𝓝 0) := by
  intro A
  have H (j : ℕ) : Tendsto (fun β => root β * R m t β (b/β) (N β) j / root β^j)
      atTop (𝓝 0) := Rsmall hm t b N hn j
  have G (j : ℕ) : Tendsto (fun β => M m 0 t β (N β) j / root β^(j+2))
      atTop (𝓝 0) := Msmall hm t N hn j
  refine ⟨?_,?_,?_⟩
  · have h := ((h0.add (h1.const_mul (b:ℂ))).add
      ((h2.mul root_inv).const_mul ((b:ℂ)^2/2))).add (H 0)
    simp only [mul_zero,add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
    have hr : root β ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    unfold R A
    rw [Complex.ofReal_div, ← root_sq hp]
    field_simp
    ring
  · have h := ((h1.add ((h2.mul root_inv).const_mul (b:ℂ))).add
      ((G 3).const_mul ((b:ℂ)^2/2))).add ((H 1).mul root_inv)
    simp only [mul_zero,add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
    have hr : root β ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    unfold R A
    rw [Complex.ofReal_div, ← root_sq hp]
    norm_num
    field_simp
    ring
  · have h := (((h2.mul root_inv).add ((G 3).const_mul (b:ℂ))).add
      (((G 4).mul root_inv).const_mul ((b:ℂ)^2/2))).add ((H 2).mul (root_inv.pow 2))
    simp only [mul_zero,zero_mul,add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
    have hr : root β ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    unfold R A
    rw [Complex.ofReal_div, ← root_sq hp]
    norm_num
    field_simp
    ring


def offset (m s : ℝ) := -(4*Real.pi^2*m*s)

theorem shifted_limit {m r t : ℝ} (hm : 0 < m) (s : ℝ) (N : ℝ → ℕ)
    (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 r))
    {u z : ℂ}
    (h0 : Tendsto (fun β => root β * M m 0 t β (N β) 0) atTop (𝓝 z))
    (h1 : Tendsto (fun β => M m 0 t β (N β) 1 / root β) atTop (𝓝 u))
    (h2 : Tendsto (fun β => M m 0 t β (N β) 2 / root β ^ 2) atTop (𝓝 0))
    (hd : z + offset m s*u ≠ 0) :
    (∀ᶠ β in atTop, M m s t β (N β) 0 ≠ 0) ∧
    Tendsto (fun β : ℝ => cutoffVar (sectorWindow (N β)) m s t β / (β:ℂ)) atTop
      (𝓝 (-(u/(z+offset m s*u))^2)) := by
  obtain ⟨hZ,hU,hV⟩ := moved hm (offset m s) N hn h0 h1 h2
  have he := hZ.eventually (isOpen_ne.mem_nhds hd)
  constructor
  · filter_upwards [he] with β hβ
    rw [shift_eq]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero_iff.mp hβ).2
  have H := (hV.div hZ hd).sub ((hU.div hZ hd).pow 2)
  rw [zero_div, zero_sub] at H
  refine H.congr' ?_
  filter_upwards [he, eventually_gt_atTop (0:ℝ)] with β hβ hp
  have hr : root β ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  let A := fun j => tilt m t β (offset m s/β) (N β) j
  have ha : A 0 ≠ 0 := (mul_ne_zero_iff.mp hβ).2
  change A 2/root β^3/(root β*A 0) - (A 1/root β/(root β*A 0))^2 =
    ((M m s t β (N β) 2 / M m s t β (N β) 0 -
      (M m s t β (N β) 1 / M m s t β (N β) 0)^2)/(β:ℂ))/(β:ℂ)
  simp only [shift_eq, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  change _ = (A 2/A 0 - (A 1/A 0)^2)/(β:ℂ)/(β:ℂ)
  rw [← root_sq hp]
  field_simp


def detuning (m t r p c : ℝ) :=
  let α := 2*Real.pi^2*m
  let x := Real.pi*t
  Real.exp (-α*r^2) * (p/Real.sin x - α*r*(c*Real.cos x)/Real.sin x^2)

/-- A fixed nonzero shift contributes an imaginary part to the limiting
denominator. In particular even exact cancellation of the real leading
terms does not produce a pole in this intermediate scaling regime. -/
theorem shifted_intermediate {m s t r p c a b : ℝ} (hm : 0 < m) (hs' : s ≠ 0)
    (ht : Real.sin (Real.pi*t) ≠ 0) (hr : 0 < r) (hc0 : c ≠ 0)
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (N : ℝ → ℕ) (h2 : ∀ᶠ β in atTop, 2 ≤ N β)
    (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 r))
    (hs : Tendsto (fun β => Real.sqrt β * Real.sin (phase t (N β))) atTop (𝓝 p))
    (hc : Tendsto (fun β => Real.cos (phase t (N β))) atTop (𝓝 c)) :
    let V := fun β => cutoffVar (sectorWindow (N β)) m s t β
    let B := rotorContactSusceptibility m
    let u := Complex.I * amplitude m t r c
    let d := (detuning m t r p c:ℂ) + offset m s*u
    let L := -(u/d)^2
    d ≠ 0 ∧ L ≠ 0 ∧ (∀ᶠ β in atTop, M m s t β (N β) 0 ≠ 0) ∧
    Tendsto (fun β : ℝ => V β / (β:ℂ)) atTop (𝓝 L) ∧
    Tendsto (fun β => ‖globalSusc B (V β) β‖) atTop atTop ∧
    Tendsto (fun β => localWindow B (V β) β a b) atTop
      (𝓝 (B + ((b-a:ℝ):ℂ)*L)) := by
  intro V B u d L
  have hs0 : Tendsto (fun β => Real.sin (phase t (N β))) atTop (𝓝 0) := by
    have hi : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have h := hs.mul hi
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
    have hq := Real.sqrt_pos.mpr hp
    field_simp
  obtain ⟨_,h1,hM⟩ := near_moments hm ht N hn hs0 hc
  have h0 := signed_root hm ht N h2 hn hs hc
  have hM' : Tendsto (fun β => M m 0 t β (N β) 2 / root β ^ 2) atTop (𝓝 0) := by
    refine hM.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
    rw [root_sq hp]; rfl
  have hA : -c / Real.sin (Real.pi*t) * r * Real.exp (-(2*Real.pi^2*m)*r^2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hc0) ht) hr.ne') (Real.exp_pos _).ne'
  have hu : u ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hA)
  have ho : offset m s ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by positivity : 4*Real.pi^2*m ≠ 0) hs')
  have hd : d ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp only [d, u, amplitude, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.zero_im, zero_mul, mul_zero,
      add_zero, zero_add, one_mul] at he
    exact (mul_ne_zero ho hA) he
  have hl : L ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (div_ne_zero hu hd))
  obtain ⟨hz,hv⟩ := shifted_limit (t := t) (u := u) (z := detuning m t r p c)
    hm s N hn h0 h1 hM' hd
  refine ⟨hd,hl,hz,hv,?_,localWindow_tendsto_of_scaled B hv ha hb⟩
  have H := Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hl) hv.norm tendsto_id
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
  rw [globalSusc_eq _ _ hp, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, id_eq, div_mul_cancel₀ _ hp.ne']

/-! ## Cutoffs below the square-root scale

Use j-th moments divided by N^j. The Abel estimates from T001-79
then have errors polynomial in q = α N² / β and y = 1/N,
with a common factor y. -/
def e1 (x q y : ℝ) :=
  2*y*(1/(2*|Real.sin x|) + 1/(4*Real.sin x^2)*
    ((1+2*q*(1+y)^2)+(1+8*q*y^2)+(6*q*(1+2*y)+4*q^2*(1+2*y)^3)))

def e2 (x q y : ℝ) :=
  y*(1/(2*Real.sin x^2))*((2*(1+y)+2*q*(1+y)^3) + y*(2+2*q*y^2) +
    (2+10*q*(1+2*y)^2+4*q^2*(1+2*y)^4))

lemma cut_errors {m β t : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (ht : Real.sin (Real.pi*t) ≠ 0) (N : ℕ) (hn : 0 < N) :
    let α := 2*Real.pi^2*m
    let n := (N:ℝ)
    let q := α/β*n^2
    let E := Real.exp (-q)
    ‖M m 0 t β N 1 / (n:ℂ) -
        Complex.I * ((2*sinKernelB t N*E:ℝ):ℂ)‖ ≤ e1 (Real.pi*t) q n⁻¹ ∧
    ‖M m 0 t β N 2 / (n:ℂ)^2 -
        ((dirichletK t N*E:ℝ):ℂ)‖ ≤ e2 (Real.pi*t) q n⁻¹ := by
  intro α n q E
  have ha : 0 ≤ α/β := by unfold α; positivity
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  unfold M n E q
  constructor
  · rw [cutoffMoment_s0_1_eq]
    have hsum_eq : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * gaussW m β ((k + 1 : ℕ) : ℤ) *
        Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range N, g1 (α / β) ((k + 1 : ℕ) : ℝ) *
          Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold g1
      rw [show Real.exp (-(α / β) * ((k + 1 : ℕ) : ℝ) ^ 2) = gaussW m β ((k + 1 : ℕ) : ℤ) by
        have := g0_eq_gaussW m β (k + 1); unfold g0 at this; exact this]
    rw [hsum_eq, mul_div_assoc, ← Complex.ofReal_div, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hlead : 2*sinKernelB t N*Real.exp (-(α/β*(N:ℝ)^2)) =
        2*(g1 (α/β) N*sinKernelB t N)/(N:ℝ) := by
      unfold g1
      rw [neg_mul]
      field_simp
    rw [hlead, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hp]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (g1_sin_abel_rem_bound t ht ha N) zero_le_two)
      hp.le).trans (le_of_eq ?_)
    unfold e1
    ring_nf
    field_simp
    ring
  · rw [cutoffMoment_s0_2_eq, ← Complex.ofReal_pow]
    have heq : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * gaussW m β ((k + 1 : ℕ) : ℤ) *
        (2 * Real.cos (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ))) =
        g2 (α / β) N * dirichletK t (N : ℤ) +
          ∑ k ∈ Finset.range N, (g2 (α / β) k - g2 (α / β) ((k + 1 : ℕ) : ℝ)) * dirichletK t (k : ℤ) := by
      have ha := even_cos_abel1 t ht (fun k => g2 (α / β) (k : ℝ)) N
      have h0 : g2 (α / β) 0 = 0 := by simp [g2]
      rw [Nat.cast_zero, h0, zero_add] at ha
      convert ha using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold g2
      rw [show Real.exp (-(α / β) * ((k + 1 : ℕ) : ℝ) ^ 2) = gaussW m β ((k + 1 : ℕ) : ℤ) by
        have := g0_eq_gaussW m β (k + 1); unfold g0 at this; exact this]
    rw [heq, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hlead : dirichletK t N*Real.exp (-(α/β*(N:ℝ)^2)) =
        g2 (α/β) N*dirichletK t N/(N:ℝ)^2 := by
      unfold g2
      rw [neg_mul]
      field_simp
    rw [hlead, ← sub_div, add_sub_cancel_left, abs_div, abs_of_pos (pow_pos hp 2)]
    refine (div_le_div_of_nonneg_right (g2_abel_rem_bound t ht ha N)
      (sq_nonneg _)).trans (le_of_eq ?_)
    unfold e2
    field_simp
    ring

lemma approx_limit {f g : ℝ → ℂ} {e : ℝ → ℝ} {a : ℂ}
    (hg : Tendsto g atTop (𝓝 a)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ β in atTop, ‖f β - g β‖ ≤ e β) : Tendsto f atTop (𝓝 a) := by
  have H : Tendsto (fun β => f β - g β) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h he)
  simpa using H.add hg

def slowD (m t : ℝ) (N : ℝ → ℕ) (β : ℝ) : ℂ :=
  (β:ℂ) * (part m t (N β) β / (N β:ℂ))^2

/-- At slower cutoffs the two relevant scales of the denominator are
N/√β globally and N/β locally. The product limit is nonzero even
when N/√β tends to zero. -/
theorem slow_product {m t c : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi*t) ≠ 0)
    (N : ℝ → ℕ) (hi : Tendsto N atTop atTop)
    (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 0))
    (hs : Tendsto (fun β => Real.sin (phase t (N β))) atTop (𝓝 0))
    (hc : Tendsto (fun β => Real.cos (phase t (N β))) atTop (𝓝 c))
    (hz : ∀ᶠ β in atTop, part m t (N β) β ≠ 0) :
    Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 t β * slowD m t N β)
      atTop (𝓝 (((-c / Real.sin (Real.pi*t) : ℝ):ℂ)^2)) := by
  let α := 2*Real.pi^2*m
  let q := fun β : ℝ => α/β*(N β:ℝ)^2
  let y := fun β : ℝ => (N β:ℝ)⁻¹
  have hy : Tendsto y atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hi)
  have hq : Tendsto q atTop (𝓝 0) := by
    have H := (hn.pow 2).const_mul α
    norm_num at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
    unfold q
    rw [div_pow, Real.sq_sqrt hp.le]; ring
  have hE : Tendsto (fun β => Real.exp (-q β)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp hq.neg
  have hD : Tendsto (fun β => dirichletK t (N β:ℤ)) atTop (𝓝 0) := by
    simpa [dirichletK,phase] using hs.div_const (Real.sin (Real.pi*t))
  have hB : Tendsto (fun β => 2 * sinKernelB t (N β:ℤ)) atTop
      (𝓝 (-c / Real.sin (Real.pi*t))) := by
    have H := (hc.neg.div_const (2*Real.sin (Real.pi*t))).const_mul 2
    rw [show 2*(-c/(2*Real.sin (Real.pi*t))) = -c/Real.sin (Real.pi*t) by ring] at H
    simpa [sinKernelB,phase] using H
  have hpair := hq.prodMk_nhds hy
  have he1 : Tendsto (fun β => e1 (Real.pi*t) (q β) (y β)) atTop (𝓝 0) := by
    have H : Continuous (fun z : ℝ × ℝ => e1 (Real.pi*t) z.1 z.2) := by
      unfold e1; fun_prop
    simpa [Function.comp_def,e1] using (H.tendsto _).comp hpair
  have he2 : Tendsto (fun β => e2 (Real.pi*t) (q β) (y β)) atTop (𝓝 0) := by
    have H : Continuous (fun z : ℝ × ℝ => e2 (Real.pi*t) z.1 z.2) := by
      unfold e2; fun_prop
    simpa [Function.comp_def,e2] using (H.tendsto _).comp hpair
  have he := (eventually_gt_atTop (0:ℝ)).and (hi.eventually (eventually_gt_atTop 0))
  have h1 := (((Complex.continuous_ofReal.tendsto _).comp (hB.mul hE)).const_mul Complex.I)
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp (hD.mul hE))
  rw [mul_one] at h1
  rw [zero_mul, Complex.ofReal_zero] at h2
  have hU : Tendsto (fun β => M m 0 t β (N β) 1 / (N β:ℂ)) atTop
      (𝓝 (Complex.I*((-c/Real.sin (Real.pi*t):ℝ):ℂ))) :=
    approx_limit h1 he1 (he.mono fun β h => (cut_errors hm h.1 ht (N β) h.2).1)
  have hV : Tendsto (fun β => M m 0 t β (N β) 2 / (N β:ℂ)^2) atTop (𝓝 0) :=
    approx_limit h2 he2 (he.mono fun β h => (cut_errors hm h.1 ht (N β) h.2).2)
  have h0 := (near_moments hm ht N hn hs hc).1
  have H := (hV.mul h0).sub (hU.pow 2)
  rw [zero_mul, mul_pow, Complex.I_sq, neg_one_mul, zero_sub, neg_neg] at H
  refine H.congr' ?_
  filter_upwards [hz, eventually_gt_atTop (0:ℝ)] with β hβ hp
  have hp' : (β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  unfold part at hβ
  simp only [slowD, part, M, cutoffVar, normVar]
  field_simp


/-- A rate test shared by both observables. For the global observable
take W = √β, for the scaled variance entering the local window take
W = β. The comparison function is the signed leading term, never
the magnitude of the sine alone. -/
theorem signed_rate {m t : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi*t) ≠ 0)
    (N : ℝ → ℕ) (hi : Tendsto N atTop atTop)
    (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 0))
    (W : ℝ → ℝ) (hw : ∀ᶠ β in atTop, 0 ≤ W β ∧ W β ≤ β) :
    Tendsto (fun β => ((W β / (N β:ℝ):ℝ):ℂ) *
      (part m t (N β) β - (approx m t (N β) β:ℂ))) atTop (𝓝 0) := by
  let C := errorBound (Real.pi*t) (2*Real.pi^2*m) 1
  have hlim : Tendsto (fun β => C/(N β:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hi).const_div_atTop C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hw,hi.eventually_ge_atTop 2, eventually_ge_atTop (1:ℝ),
    hn.eventually (gt_mem_nhds zero_lt_one)] with β h hN hb hK
  have hp : 0 < β := by linarith
  have hh := uniform hm ht hN hb ((div_lt_iff₀ (Real.sqrt_pos.mpr hp)).mp hK).le
  have he : ‖part m t (N β) β - (approx m t (N β) β:ℂ)‖ ≤ C/β := by
    rw [part, cutoffMoment_s0_0_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [part, cutoffMoment_s0_0_eq, Complex.ofReal_re] at hh
    exact hh
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg h.1 (Nat.cast_nonneg _))]
  refine (mul_le_mul (div_le_div_of_nonneg_right h.2 (Nat.cast_nonneg _)) he
    (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  field_simp

lemma alternatives {V D : ℝ → ℂ} {A : ℂ} (ha : A ≠ 0)
    (h : Tendsto (fun β => V β * D β) atTop (𝓝 A)) :
    (Tendsto D atTop (𝓝 0) → Tendsto (fun β => ‖V β‖) atTop atTop) ∧
    (∀ d : ℂ, d ≠ 0 → Tendsto D atTop (𝓝 d) → Tendsto V atTop (𝓝 (A/d))) ∧
    (Tendsto (fun β => ‖D β‖) atTop atTop → Tendsto V atTop (𝓝 0)) := by
  refine ⟨product_escape ha h,?_,?_⟩
  · intro d hd he
    refine (h.div he hd).congr' ?_
    filter_upwards [he.eventually (isOpen_ne.mem_nhds hd)] with β hβ
    exact mul_div_cancel_right₀ _ hβ
  · intro he
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (h.norm.div_atTop he).congr' ?_
    filter_upwards [he.eventually (eventually_gt_atTop 0)] with β hβ
    rw [norm_mul, mul_div_cancel_right₀ _ hβ.ne']

/-- Reinsert the finite-volume contact subtraction before scaling.
The added (b-a) B / β vanishes in the unscaled local limit. -/
theorem slow_local_product {m t c : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi*t) ≠ 0)
    (N : ℝ → ℕ) (hi : Tendsto N atTop atTop)
    (hn : Tendsto (fun β => (N β:ℝ)/Real.sqrt β) atTop (𝓝 0))
    (hs : Tendsto (fun β => Real.sin (phase t (N β))) atTop (𝓝 0))
    (hc : Tendsto (fun β => Real.cos (phase t (N β))) atTop (𝓝 c))
    (hz : ∀ᶠ β in atTop, part m t (N β) β ≠ 0)
    (B a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) :
    let V := fun β => cutoffVar (sectorWindow (N β)) m 0 t β
    Tendsto (fun β : ℝ => (localWindow B (V β) β a b - B + ((b-a:ℝ):ℂ)*B/β) *
      ((β:ℂ)*part m t (N β) β/(N β:ℂ))^2) atTop
      (𝓝 (((b-a:ℝ):ℂ)*((-c / Real.sin (Real.pi*t) : ℝ):ℂ)^2)) := by
  intro V
  have H := slow_product hm ht N hi hn hs hc hz
  refine (H.const_mul ((b-a:ℝ):ℂ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hp
  have he : (β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [localWindow_eq B _ _ ha hb]
  unfold slowD V
  field_simp
  ring



/-! ## Fibonacci subsequence at the inverse golden ratio -/

def gold := -Real.goldenConj

def fibCut (j : ℕ) := Nat.fib (6*j+2)/2

lemma fib_parity (j : ℕ) : Nat.fib (6*j+1) % 2 = 1 ∧ Nat.fib (6*j+2) % 2 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 6*(j+1)+1 = (6*j+1)+6 by omega, show 6*(j+1)+2 = (6*j+1)+7 by omega]
    rw [show 6*j+2 = 6*j+1+1 by omega] at ih
    generalize 6*j+1 = n at *
    change _ ∧ Nat.fib (n+1) % 2 = 1 at ih
    simp only [Nat.fib_add_two]
    omega

lemma fib_grows : Tendsto fibCut atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b+1)] with j hj
  unfold fibCut
  have := Nat.le_fib_self (show 5 ≤ 6*j+2 by omega)
  omega

lemma gold_bounds : 1/2 < gold ∧ gold < 1 := by
  unfold gold Real.goldenConj
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

lemma fib_phase :
    Tendsto (fun j => (fibCut j:ℝ)*Real.sin (phase gold (fibCut j))) atTop
      (𝓝 (Real.pi/(2*Real.sqrt 5))) ∧
    Tendsto (fun j => Real.cos (phase gold (fibCut j))) atTop (𝓝 (-1)) := by
  let d := fun j : ℕ => Real.goldenConj^(6*j+2)
  have he (j : ℕ) : phase gold (fibCut j) =
      Nat.fib (6*j+1)*Real.pi - Real.pi*d j := by
    have H := (fib_parity j).2
    have eq : 2*(fibCut j:ℝ)+1 = Nat.fib (6*j+2) := by
      exact_mod_cast (show 2*fibCut j+1 = Nat.fib (6*j+2) by unfold fibCut; omega)
    unfold phase gold
    rw [eq]
    unfold d
    linear_combination -Real.pi * (Real.goldenConj_mul_fib_succ_add_fib (6*j+1))
  have ho (j : ℕ) : (-1:ℝ)^Nat.fib (6*j+1) = -1 :=
    (Nat.odd_iff.mpr (fib_parity j).1).neg_one_pow
  have hd : Tendsto d atTop (𝓝 0) := by
    have H := gold_bounds
    unfold gold at H
    exact (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |Real.goldenConj| < 1 from abs_lt.mpr (by constructor <;> linarith))).comp
        (tendsto_atTop.2 fun b => by filter_upwards [eventually_ge_atTop b] with j hj; omega)
  have hp := hd.const_mul Real.pi
  rw [mul_zero] at hp
  have hnd : Tendsto (fun j => (fibCut j:ℝ)*d j) atTop (𝓝 (1/(2*Real.sqrt 5))) := by
    have H := (((((hd.pow 2).const_sub 1).div_const (Real.sqrt 5)).sub hd).div_const 2)
    norm_num at H
    convert H.congr (f₂ := fun j => (fibCut j:ℝ)*d j) ?_ using 2
    · ring
    intro j
    have h := (fib_parity j).2
    have eq : 2*(fibCut j:ℝ)+1 = Nat.fib (6*j+2) := by
      exact_mod_cast (show 2*fibCut j+1 = Nat.fib (6*j+2) by unfold fibCut; omega)
    rw [Real.coe_fib_eq] at eq
    have e : Real.goldenRatio^(6*j+2)*d j = 1 := by
      rw [show d j = Real.goldenConj^(6*j+2) from rfl, ← mul_pow, Real.goldenRatio_mul_goldenConj]
      exact Even.neg_one_pow (by exact ⟨3*j+1, by omega⟩)
    have E := congrArg (fun x : ℝ => x*d j) eq
    rw [div_mul_eq_mul_div, sub_mul, e] at E
    change (2*(fibCut j:ℝ)+1)*d j = (1-d j*d j)/_ at E
    linear_combination -E/2
  constructor
  · have H := (hnd.mul_const Real.pi).mul ((Real.continuous_sinc.tendsto _).comp hp)
    rw [Real.sinc_zero, mul_one, show 1/(2*Real.sqrt 5)*Real.pi = Real.pi/(2*Real.sqrt 5) by ring] at H
    refine H.congr fun j => ?_
    simp only [Function.comp_apply, he, Real.sin_nat_mul_pi_sub, ho, neg_one_mul, neg_neg]
    by_cases h : Real.pi*d j = 0
    · have h0 := (mul_eq_zero.mp h).resolve_left Real.pi_ne_zero
      simp [h0]
    rw [Real.sinc_of_ne_zero h]
    have hdj := (mul_ne_zero_iff.mp h).2
    field_simp
  · have H := ((Real.continuous_cos.tendsto _).comp hp).neg
    rw [Real.cos_zero] at H
    exact H.congr fun j => by simp [he, Real.cos_nat_mul_pi_sub, ho]


def angle := Real.pi*gold
def fibSlope (m : ℝ) :=
  -(2*Real.pi^2*m)*Real.cos angle / (Real.sin angle*(Real.pi/(2*Real.sqrt 5)))

lemma angle_signs : 0 < Real.sin angle ∧ Real.cos angle < 0 := by
  obtain ⟨hl,hu⟩ := gold_bounds
  unfold angle
  constructor
  · apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos]
  · apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> nlinarith [Real.pi_pos]

def fibVol (v : ℝ) (j : ℕ) := v*(fibCut j:ℝ)^2

lemma fib_limit {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    let α := 2*Real.pi^2*m
    Tendsto (fun j => (fibCut j:ℝ)*(part m gold (fibCut j) (fibVol v j)).re) atTop
      (𝓝 (Real.exp (-(α/v)) * ((Real.pi/(2*Real.sqrt 5))/(v*Real.sin angle)) *
        (v-fibSlope m))) := by
  intro α
  have hx := angle_signs.1
  have hN : Tendsto (fun j => (fibCut j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp fib_grows
  have hi := tendsto_inv_atTop_zero.comp hN
  have hS : Tendsto (fun j => Real.sin (phase gold (fibCut j))) atTop (𝓝 0) := by
    have H := fib_phase.1.mul hi
    rw [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with j hj
    change 0 < (fibCut j:ℝ) at hj
    simp only [Function.comp_def]
    field_simp
  have hc := (fib_phase.2.mul_const (Real.cos angle)).add (hS.mul_const (Real.sin angle))
  rw [zero_mul, add_zero, neg_one_mul] at hc
  have hh := ((fib_phase.1.div_const (Real.sin angle)).sub
    ((hc.const_mul (α/v)).div_const (Real.sin angle^2))).const_mul (Real.exp (-(α/v)))
  have he : Real.exp (-(α/v)) * (Real.pi/(2*Real.sqrt 5)/Real.sin angle -
      α/v * -Real.cos angle / Real.sin angle^2) =
      Real.exp (-(α/v)) * (Real.pi/(2*Real.sqrt 5)/(v*Real.sin angle)) * (v-fibSlope m) := by
    unfold fibSlope α
    field_simp
  rw [he] at hh
  have happ : Tendsto (fun j => (fibCut j:ℝ)*approx m gold (fibCut j) (fibVol v j))
      atTop (𝓝 (Real.exp (-(α/v)) * (Real.pi/(2*Real.sqrt 5)/(v*Real.sin angle)) *
        (v-fibSlope m))) := by
    refine hh.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with j hj
    change 0 < (fibCut j:ℝ) at hj
    rw [← Real.cos_sub]
    have eq : phase gold (fibCut j) - angle = 2*angle*(fibCut j:ℝ) := by
      unfold phase angle; ring
    rw [eq]
    change _ = (fibCut j:ℝ)*lead angle (α/(v*(fibCut j:ℝ)^2)) (fibCut j)
    unfold lead g0
    rw [show -(α/(v*(fibCut j:ℝ)^2))*(fibCut j:ℝ)^2 = -(α/v) by field_simp]
    change Real.exp _ * ((fibCut j:ℝ)*Real.sin (angle*(2*(fibCut j:ℝ)+1)) / _ - _) = _
    field_simp
  let K := (Real.sqrt v)⁻¹
  let C := errorBound angle α K
  have hlim : Tendsto (fun j => C/v/(fibCut j:ℝ)) atTop (𝓝 0) :=
    hN.const_div_atTop _
  have hvol : Tendsto (fibVol v) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hN).const_mul_atTop hv
  have hd : Tendsto (fun j => (fibCut j:ℝ) *
      ((part m gold (fibCut j) (fibVol v j)).re - approx m gold (fibCut j) (fibVol v j)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [fib_grows.eventually_ge_atTop 2, hvol.eventually_ge_atTop 1]
      with j hj hb
    have hn : 0 < (fibCut j:ℝ) := by exact_mod_cast (show 0 < fibCut j by omega)
    have hk : (fibCut j:ℝ) ≤ K * Real.sqrt (fibVol v j) := by
      unfold K fibVol
      rw [Real.sqrt_mul hv.le, Real.sqrt_sq hn.le, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hv).ne']
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn]
    refine (mul_le_mul_of_nonneg_left (uniform hm hx.ne' hj hb hk) hn.le).trans (le_of_eq ?_)
    change (fibCut j:ℝ)*(C/(v*(fibCut j:ℝ)^2)) = _
    field_simp
  simpa only [zero_add, mul_sub, sub_add_cancel] using hd.add happ


theorem fibSlope_pos {m : ℝ} (hm : 0 < m) : 0 < fibSlope m := by
  obtain ⟨hs,hc⟩ := angle_signs
  unfold fibSlope
  exact div_pos (mul_pos_of_neg_of_neg (by exact neg_neg_of_pos (by positivity)) hc)
    (by positivity)

/-- Every fixed positive bracket around the limiting coefficient
contains an exact partition zero after scaling by the squared cutoff,
for every sufficiently large index of this Fibonacci subsequence. -/
theorem fib_zeros {m l u : ℝ} (hm : 0 < m) (hl : 0 < l)
    (hl' : l < fibSlope m) (hu : fibSlope m < u) :
    ∀ᶠ j in atTop, ∃ β ∈ Icc (fibVol l j) (fibVol u j),
      part m gold (fibCut j) β = 0 := by
  have hp := hl.trans (hl'.trans hu)
  have hs := angle_signs.1
  have hL := fib_limit hm hl
  have hU := fib_limit hm hp
  dsimp only at hL hU
  have hneg := hL.eventually (gt_mem_nhds
    (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hl')))
  have hpos := hU.eventually (lt_mem_nhds
    (mul_pos (by positivity) (sub_pos.mpr hu)))
  filter_upwards [hneg, hpos, fib_grows.eventually (eventually_gt_atTop 0)] with j h1 h2 hj
  have hn : (0:ℝ) < fibCut j := by exact_mod_cast hj
  apply crossing
  · unfold fibVol; positivity
  · exact mul_le_mul_of_nonneg_right (hl'.trans hu).le (sq_nonneg _)
  · exact le_of_not_gt fun h => (mul_pos hn h).not_ge h1.le
  · exact le_of_not_gt fun h => (mul_neg_of_pos_of_neg hn h).not_ge h2.le

end
def provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.LinearCut.linear_orders"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "reply_to_recents.tex", lineStart := 84, lineEnd := 92 }
  assumptions := []
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gpt-6.3-astra", reasoningEffort := .medium }

end LeanHEP.Topics.StrongCP.LinearCut
