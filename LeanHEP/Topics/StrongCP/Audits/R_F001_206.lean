/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_206

/-!
# R-F001-206. Flux-corrected limits on finite chains

We test the image criterion for the two Hessians and the coefficient of the
critical charge correlator at distinct sites on a three-site chain.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_206

open Matrix Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_203
open LeanHEP.Topics.StrongCP.Extensions.T001_206

noncomputable section

/-- At bare mass squared one and coupling two, the two-site chain reaches
both scalar limits. On a fixed configuration its real action is negative
for every positive regulator below six. -/
theorem twoSite_supercritical :
    (∀ i j, Tendsto (fun e => (effMatReal 1 2 e (chainDiv 2) - (4 : ℝ) • projSpanOne 2) i j)
      (𝓝[>] 0) (𝓝 (((-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j))) ∧
    (∀ i j, Tendsto (fun e => (effMatImag 1 2 e (chainDiv 2) + (4 : ℝ) • projSpanOne 2) i j)
      (𝓝[>] 0) (𝓝 (((5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j))) ∧
    (∀ e : ℝ, coupledActionReal 1 2 e (chainDiv 2) ![-2, 2] ![1] = e / 2 - 3) := by
  have hrange := chainDiv_range_iff (N := 2) (by decide)
  have hz (L : Fin 1 → ℝ) := (hrange (chainDiv 2 *ᵥ L)).mp ⟨L, rfl⟩
  obtain ⟨hr, hi⟩ := coupled_freeFlux_limits_iff (by decide) (b := 1) (by norm_num)
    2 (chainDiv 2) hz
  refine ⟨?_, ?_, ?_⟩
  · convert hr.mpr (Or.inr hrange) using 1
    norm_num
  · convert hi.mpr (Or.inr hrange) using 1
    norm_num
  · intro e
    rw [chainDiv_two]
    norm_num [coupledActionReal, mulVec, dotProduct, Fin.sum_univ_succ]
    ring

/-- Two disconnected edges on four sites. -/
def twoEdges : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; -1, 0; 0, 1; 0, -1]

/-- On two disconnected edges each scalar limit holds exactly at zero coupling.
The vector (1,1,-1,-1) has zero total sum but nonzero sum on each component. -/
theorem twoEdges_limits (g : ℝ) :
    ((∀ i j, Tendsto (fun e => (effMatReal 1 g e twoEdges - g ^ 2 • projSpanOne 4) i j)
      (𝓝[>] 0) (𝓝 (((1 - g ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) i j))) ↔ g = 0) ∧
    ((∀ i j, Tendsto (fun e => (effMatImag 1 g e twoEdges + g ^ 2 • projSpanOne 4) i j)
      (𝓝[>] 0) (𝓝 (((1 + g ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) i j))) ↔ g = 0) := by
  have hz (L : Fin 2 → ℝ) : ∑ i, (twoEdges *ᵥ L) i = 0 := by
    simp [twoEdges, mulVec, dotProduct, Fin.sum_univ_succ]
  have hmiss : ¬ ∀ q : Fin 4 → ℝ, (∃ L, twoEdges *ᵥ L = q) ↔ ∑ i, q i = 0 := by
    intro h
    obtain ⟨L, hL⟩ := (h ![1, 1, -1, -1]).mpr (by norm_num [Fin.sum_univ_succ])
    have h₀ := congrFun hL 0
    have h₁ := congrFun hL 1
    norm_num [twoEdges, mulVec, dotProduct, Fin.sum_univ_succ] at h₀ h₁
    linarith
  simpa only [hmiss, or_false] using
    (coupled_freeFlux_limits_iff (by decide) (b := 1) (by norm_num) g twoEdges hz)

/-- At critical coupling the first and last sites of a three-site chain
have zero charge correlator for every positive regulator. The neighboring
pair has coefficient minus one. -/
theorem threeSite_critical_entries {e : ℝ} (he : 0 < e) :
    coupledRealCorrQQ 1 1 e (chainDiv 3) 0 2 = 0 ∧
    coupledRealCorrQQ 1 1 e (chainDiv 3) 0 1 = -(1 / e) := by
  have h := coupledReal_critical_correlators_eps (N := 3) (by decide) (m0sq := 1)
    (g := 1) (by norm_num) he (by norm_num) (chainDiv 3) (chainDiv_range_iff (by decide))
  rw [(h 0 2).1, (h 0 1).1]
  norm_num [Matrix.mul_apply, Matrix.transpose_apply, chainDiv, Fin.sum_univ_succ, Function.swap]

end

end LeanHEP.Topics.StrongCP.Audits.R_F001_206
