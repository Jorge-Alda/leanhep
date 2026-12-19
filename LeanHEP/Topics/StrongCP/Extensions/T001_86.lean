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
