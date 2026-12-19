/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_79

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

/-- Remaining analytic estimates at and below the boundary. Work with
the second moment directly since the first moment vanishes by symmetry. -/
lemma linear_second {m ρ : ℝ} (hm : 0 < m) (hr : 0 < ρ) (hle : ρ ≤ edge m) :
    (∀ᶠ β : ℝ in atTop, Z m β ⌊ρ * β⌋₊ ≠ 0) ∧
    Tendsto (fun β : ℝ => cutoffMoment (sectorWindow ⌊ρ*β⌋₊) 2
      (2*Real.pi*m/β) 0 (1/2) / Z m β ⌊ρ*β⌋₊ / (β:ℂ)^2)
      atTop (𝓝 (if ρ = edge m then halfCoefficient m 0 else (ρ:ℂ)^2)) := by
  sorry

theorem linear_scaled {m ρ : ℝ} (hm : 0 < m) (hr : 0 < ρ) (hle : ρ ≤ edge m) :
    (∀ᶠ β : ℝ in atTop, Z m β ⌊ρ * β⌋₊ ≠ 0) ∧
    Tendsto (fun β : ℝ => cutoffVar (sectorWindow ⌊ρ*β⌋₊) m 0 (1/2) β / (β:ℂ))
      atTop (𝓝 (if ρ = edge m then halfCoefficient m 0 else (ρ:ℂ)^2)) := by
  obtain ⟨hn,hs⟩ := linear_second hm hr hle
  refine ⟨hn, hs.congr' (Eventually.of_forall fun β => ?_)⟩
  simp only [cutoffVar, normVar, halfInt_moment1_zero, zero_div, Z, sq]
  ring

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
  refine ⟨h0, ?_⟩
  have H := (h2.mul h0).sub (h1.pow 2)
  rw [zero_mul, mul_pow, Complex.I_sq, neg_one_mul, zero_sub, neg_neg] at H
  refine H.congr' ?_
  filter_upwards [hz, eventually_gt_atTop (0:ℝ)] with β hβ hp
  have hsq : (Real.sqrt β : ℂ)^2 = β := by exact_mod_cast Real.sq_sqrt hp.le
  unfold part at hβ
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
  refine (((Complex.continuous_ofReal.tendsto _).comp hmain).pow 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
  simp only [Function.comp_apply, part, cutoffMoment_s0_0_eq, Complex.ofReal_re,
    Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hb.le]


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

end
def provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.LinearCut.critical_nonzero"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "reply_to_recents.tex", lineStart := 84, lineEnd := 92 }
  assumptions := []
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gpt-6.3-astra", reasoningEffort := .medium }

end LeanHEP.Topics.StrongCP.LinearCut
