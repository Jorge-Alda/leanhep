/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Mixed Bloch boundary conditions on an interval and a cyclic chain

Ai:2024vfa, torus.tex L462–466 and L398–405 (CLAIM-02 and EQ-11).
Compare Ai:2024cnp, reply_to_recents.tex L135 (CLAIM-06). This tests the
common-phase argument for the one-dimensional operator −d²/dx². The
boundary identity measures symmetry on the chosen domain. Establishing
self-adjointness would also require identifying the adjoint domain.
No functional integration or gauge fixing in four dimensions is used.

T001-66 by @philip-soerensen-physics, GPT-6.3-Astra, Ultra.
-/

namespace LeanHEP.Topics.StrongCP.BlochBoundary
open Set
open scoped ComplexConjugate
noncomputable section

def phase (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

lemma unit (θ : ℝ) : conj (phase θ) * phase θ = 1 := by
  rw [Complex.conj_mul', phase, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma phase_eq (θ φ : ℝ) :
    conj (phase θ) * phase φ = 1 ↔ phase θ = phase φ := by
  constructor
  · intro h
    exact mul_left_cancel₀ (left_ne_zero_of_mul (show conj (phase θ) * phase θ ≠ 0 by
      rw [unit]; exact one_ne_zero)) ((unit θ).trans h.symm)
  intro h
  rw [h, unit]

/-- A twice differentiable function with continuous traces of the first
two derivatives. Only derivatives in the open interval are used. -/
structure State (L : ℝ) where
  u : ℝ → ℂ
  d : ℝ → ℂ
  dd : ℝ → ℂ
  cu : ContinuousOn u (Icc 0 L)
  cd : ContinuousOn d (Icc 0 L)
  cdd : ContinuousOn dd (Icc 0 L)
  hd : ∀ x ∈ Ioo 0 L, HasDerivAt u (d x) x
  hdd : ∀ x ∈ Ioo 0 L, HasDerivAt d (dd x) x

variable {L : ℝ}

def Bloch (θ : ℝ) (u : State L) : Prop :=
  u.u L = phase θ * u.u 0 ∧ u.d L = phase θ * u.d 0

def H (u : State L) (x : ℝ) := -u.dd x

def pairing (L : ℝ) (u v : ℝ → ℂ) := ∫ x in (0 : ℝ)..L, conj (u x) * v x

def boundary (u v : State L) (x : ℝ) := conj (u.d x) * v.u x - conj (u.u x) * v.d x

theorem green (hL : 0 < L) (u v : State L) :
    pairing L u.u (H v) - pairing L (H u) v.u = boundary u v L - boundary u v 0 := by
  have ha : ContinuousOn (fun x => conj (u.u x) * H v x) (Icc 0 L) :=
    u.cu.star.mul v.cdd.neg
  have hb : ContinuousOn (fun x => conj (H u x) * v.u x) (Icc 0 L) :=
    u.cdd.neg.star.mul v.cu
  unfold pairing
  rw [← intervalIntegral.integral_sub (ha.intervalIntegrable_of_Icc hL.le)
    (hb.intervalIntegrable_of_Icc hL.le)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
    ((u.cd.star.mul v.cu).sub (u.cu.star.mul v.cd)) ?_
    ((ha.sub hb).intervalIntegrable_of_Icc hL.le)
  intro x hx
  have h := ((u.hdd x hx).star.mul (v.hd x hx)).sub ((u.hd x hx).star.mul (v.hdd x hx))
  convert h using 1
  · rfl
  simp only [H, map_neg, Complex.star_def]
  ring

theorem boundary_form (hL : 0 < L) {θ φ : ℝ} {u v : State L}
    (hu : Bloch θ u) (hv : Bloch φ v) :
    pairing L u.u (H v) - pairing L (H u) v.u =
      (conj (phase θ) * phase φ - 1) * boundary u v 0 := by
  rw [green hL]
  unfold boundary
  rw [hu.1, hu.2, hv.1, hv.2, map_mul, map_mul]
  ring

theorem symmetric_iff (hL : 0 < L) {θ φ : ℝ} {u v : State L}
    (hu : Bloch θ u) (hv : Bloch φ v) :
    pairing L u.u (H v) = pairing L (H u) v.u ↔ phase θ = phase φ ∨ boundary u v 0 = 0 := by
  rw [← sub_eq_zero, boundary_form hL hu hv, mul_eq_zero, sub_eq_zero, phase_eq]

/-- This criterion applies to any two constrained families, including
linear subspaces. One coupled trace pair suffices to force equal phases. -/
theorem families_iff (hL : 0 < L) {θ φ : ℝ} {A B : Set (State L)}
    (ha : ∀ u ∈ A, Bloch θ u) (hb : ∀ v ∈ B, Bloch φ v) :
    (∀ u ∈ A, ∀ v ∈ B, pairing L u.u (H v) = pairing L (H u) v.u) ↔
      phase θ = phase φ ∨ ∀ u ∈ A, ∀ v ∈ B, boundary u v 0 = 0 := by
  constructor
  · intro h
    by_cases he : phase θ = phase φ
    · exact .inl he
    exact .inr fun u hu v hv => ((symmetric_iff hL (ha u hu) (hb v hv)).mp
      (h u hu v hv)).resolve_left he
  intro h u hu v hv
  exact (symmetric_iff hL (ha u hu) (hb v hv)).mpr (h.imp_right fun hz => hz u hu v hv)

theorem dirichlet (hL : 0 < L) {θ φ : ℝ} {u v : State L}
    (hu : Bloch θ u) (hv : Bloch φ v) (a : u.u 0 = 0) (b : v.u 0 = 0) :
    pairing L u.u (H v) = pairing L (H u) v.u :=
  (symmetric_iff hL hu hv).mpr (.inr (by simp [boundary, a, b]))

/- Cubic Hermite interpolation lets us test the full trace space. -/
set_option maxHeartbeats 600000 in
def cubic (L : ℝ) (a b c d : ℂ) : State L where
  u x := a + b*(x : ℂ) + c*(x : ℂ)^2 + d*(x : ℂ)^3
  d x := b + c*(2*(x : ℂ)) + d*(3*(x : ℂ)^2)
  dd x := c*2 + d*(6*(x : ℂ))
  cu := by fun_prop
  cd := by fun_prop
  cdd := by fun_prop
  hd x _ := by
    have e : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h := (((e.const_mul b).const_add a).add ((e.pow 2).const_mul c)).add
      ((e.pow 3).const_mul d)
    norm_num [Pi.pow_def] at h
    exact h
  hdd x _ := by
    have e : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h := (((e.const_mul (2 : ℂ)).const_mul c).const_add b).add
      (((e.pow 2).const_mul (3 : ℂ)).const_mul d)
    norm_num [Pi.pow_def] at h
    rw [show (6:ℂ) * (x : ℂ) = 3 * (2 * (x : ℂ)) by ring]
    exact h

theorem realize (hL : 0 < L) (θ : ℝ) (a b : ℂ) :
    ∃ u : State L, Bloch θ u ∧ u.u 0 = a ∧ u.d 0 = b := by
  let s := phase θ * a - a - b*L
  let t := phase θ * b - b
  refine ⟨cubic L a b ((3*s - t*L) / (L : ℂ)^2) ((t*L - 2*s) / (L : ℂ)^3), ?_⟩
  have hn : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  simp [Bloch, cubic, s, t]
  constructor <;> field_simp <;> ring

theorem full_domains (hL : 0 < L) (θ φ : ℝ) :
    (∀ u v : State L, Bloch θ u → Bloch φ v → pairing L u.u (H v) = pairing L (H u) v.u) ↔
    phase θ = phase φ := by
  constructor
  · intro h
    obtain ⟨u, hu, a, b⟩ := realize hL θ 1 0
    obtain ⟨v, hv, c, d⟩ := realize hL φ 0 1
    exact ((symmetric_iff hL hu hv).mp (h u v hu hv)).resolve_right
      (by simp [boundary, a, b, c, d])
  exact fun h _ _ hu hv => (symmetric_iff hL hu hv).mpr (.inl h)

/-- Nonzero states with distinct phase labels can pass the mixed symmetry
test. Their initial values vanish but both derivatives are one. -/
theorem uncoupled (hL : 0 < L) (θ φ : ℝ) :
    ∃ u v : State L, Bloch θ u ∧ Bloch φ v ∧ u.d 0 = 1 ∧ v.d 0 = 1 ∧
      pairing L u.u (H v) = pairing L (H u) v.u := by
  obtain ⟨u, hu, a, b⟩ := realize hL θ 0 1
  obtain ⟨v, hv, c, d⟩ := realize hL φ 0 1
  exact ⟨u, v, hu, hv, b, d, dirichlet hL hu hv a c⟩

section Chain
variable {M : ℕ} [NeZero M]

/-- Wave on a cyclic chain of M sites. -/
def wave (θ : ℝ) (j : ZMod M) : ℂ := phase θ ^ j.val

omit [NeZero M] in
lemma periodic {z : ℂ} (hz : z ^ M = 1) (k : ℕ) : z ^ (k % M) = z ^ k := by
  calc
    _ = z ^ (k % M + M * (k / M)) := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem shift {θ : ℝ} (hθ : phase θ ^ M = 1) (j : ZMod M) :
    wave θ (j+1) = wave θ j * phase θ := by
  unfold wave
  rw [ZMod.val_add, periodic hθ, pow_add]
  have h : (1 : ZMod M).val = 1 % M := by simpa using ZMod.val_natCast M 1
  rw [h, periodic hθ, pow_one]

/-- The counting-measure inner product is M times a Kronecker delta.
There is no distributional normalization or continuous angle limit here. -/
theorem orthogonality {θ φ : ℝ} (hθ : phase θ ^ M = 1) (hφ : phase φ ^ M = 1) :
    ∑ j : ZMod M, conj (wave θ j) * wave φ j =
      if phase θ = phase φ then (M : ℂ) else 0 := by
  classical
  split_ifs with h
  · have one (j : ZMod M) : conj (wave θ j) * wave φ j = 1 := by
      unfold wave
      rw [← h, map_pow, ← mul_pow, unit, one_pow]
    simp [one, ZMod.card]
  let g (j : ZMod M) := conj (wave θ j) * wave φ j
  have inv : (∑ j, g j) * (conj (phase θ) * phase φ) = ∑ j, g j := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) g)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change g j * _ = g (j + 1)
    unfold g
    rw [shift hθ, shift hφ, map_mul]
    ring
  exact (mul_eq_zero.mp (show (∑ j, g j) * (conj (phase θ) * phase φ - 1) = 0 by
    rw [mul_sub, inv, mul_one, sub_self])).resolve_right
      (sub_ne_zero.mpr (mt (phase_eq θ φ).mp h))

end Chain

def provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.BlochBoundary.full_domains"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 462, lineEnd := 466,
              latexLabel := some "product:function:phase2" }
  assumptions := ["Ai:2024vfa#ASSUMP-06", "Ai:2024vfa#ASSUMP-07"]
  validityLimits := []
  signedBy := { github := "philip-soerensen-physics", model := "GPT-6.3-Astra",
                reasoningEffort := .unknown }

end
end LeanHEP.Topics.StrongCP.BlochBoundary
