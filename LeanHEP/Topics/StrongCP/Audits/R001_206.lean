/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_206

/-!
# R001-206. Which modes shift when the uniform flux is integrated?

A single edge on three sites leaves the third site isolated. Its divergence always sums
to zero, yet the third diagonal entry of the Schur complement stays at the bare value.
We check both signs of the flux correction and the real susceptibility on that site.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_206

open LeanHEP.Topics.StrongCP.Extensions.T001_206
open Matrix Filter Topology

noncomputable section

/-- One oriented edge between the first two sites. -/
def oneEdge : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ => if i = 0 then 1 else if i = 1 then -1 else 0

theorem oneEdge_zeroSum (L : Fin 1 → ℝ) : ∑ i, (oneEdge *ᵥ L) i = 0 := by
  simp [Fin.sum_univ_succ, oneEdge, mulVec, dotProduct]

/-- At bare mass squared 2 and coupling 1 the isolated diagonal after the flux
correction differs from both uniform predictions, at every positive regulator. -/
theorem oneEdge_diagonal {eps : ℝ} (he : 0 < eps) :
    (effMatReal 2 1 eps oneEdge - projSpanOne 3) 2 2 = 5 / 3 ∧
    (effMatImag 2 1 eps oneEdge + projSpanOne 3) 2 2 = 7 / 3 ∧
    (5 / 3 : ℝ) ≠ 2 - 1 ^ 2 ∧ (7 / 3 : ℝ) ≠ 2 + 1 ^ 2 := by
  obtain ⟨hr, hi⟩ := effMat_eq_schur 2 1 he oneEdge
  rw [hr, hi]
  norm_num [Matrix.mul_apply, oneEdge, projSpanOne, Fin.sum_univ_succ]

/-- The singleton numerator vanishes pointwise even though the partition function
is positive. Substituting its size into the full-image formula would give 4/3. -/
theorem oneEdge_window {eps : ℝ} (he : 0 < eps) :
    0 < coupledRealZ 2 1 eps oneEdge ∧
    coupledSuscRealEps 2 1 eps oneEdge {2} = 0 ∧
    coupledSuscLim (2 / (2 - 1 ^ 2)) 3 1 = 4 / 3 := by
  have hp := coupledActionReal_posDef_of_le (m0sq := 2) (g := 1)
    (by norm_num) he (by norm_num) oneEdge
  refine ⟨(coupledReal_correlators_eps (by norm_num) he oneEdge hp 2 2).1, ?_, ?_⟩
  · have hz (L : Fin 1 → ℝ) : (oneEdge *ᵥ L) 2 = 0 := by
      simp [oneEdge, mulVec, dotProduct]
    simp [coupledSuscRealEps, hz]
  · norm_num [coupledSuscLim]

/-- With the full zero-sum image, the flux correction really does give the
scalar matrix in the right limit, entry by entry, for each sign. -/
theorem fullImage_flux_limit {N M : ℕ} (hN : 0 < N) {b : ℝ} (hb : 0 < b) (g : ℝ)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hD : ∀ q : Fin N → ℝ, (∃ L, D *ᵥ L = q) ↔ ∑ i, q i = 0) (i j : Fin N) :
    Tendsto (fun e => (effMatReal b g e D - g ^ 2 • projSpanOne N) i j) (𝓝[>] 0)
      (𝓝 (((b - g ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j)) ∧
    Tendsto (fun e => (effMatImag b g e D + g ^ 2 • projSpanOne N) i j) (𝓝[>] 0)
      (𝓝 (((b + g ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j)) := by
  have hz (L : Fin M → ℝ) := (hD (D *ᵥ L)).mp ⟨L, rfl⟩
  obtain ⟨hr, hi⟩ := (effMat_mode_shifts_and_tendsto hN b g D hD).2.2 i j
  obtain ⟨er, ei⟩ := (coupled_freeFlux_vs_zeroFlux hN hb g D hz).2.2.1
  rw [← er, ← ei]
  exact ⟨hr.sub_const _, hi.add_const _⟩

end
end LeanHEP.Topics.StrongCP.Audits.R001_206
