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
  simp only [cutoffVar, normVar, halfInt_moment1_zero, zero_div, zero_pow,
    OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero, Z, div_div_eq_mul_div, sq]
  <;> ring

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
