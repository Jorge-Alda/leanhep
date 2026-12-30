import LeanHEP.Topics.StrongCP.Extensions.T001_203

/-!
# A two-site window on four sites

Review of T001-203 (Ai:2024cnp#CLAIM-128 and #CLAIM-130).
The two divergences below have zero total charge at unit cell volume. The charge
on the first pair measures the middle edge of the open chain. On the disjoint
union of two edges, it vanishes pointwise.
Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_203

open LeanHEP.Topics.StrongCP.Extensions.T001_198
open LeanHEP.Topics.StrongCP.Extensions.T001_203
open Matrix MeasureTheory Filter Topology
open scoped Matrix BigOperators

def firstPair : Finset (Fin 4) := {0, 1}

def twoEdges : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; -1, 0; 0, 1; 0, -1]

/-- Every configuration has zero total charge, yet even the proper window gives
zero susceptibility for every positive regulator. -/
theorem twoEdges_pair (ε : ℝ) :
    (∀ L : Fin 2 → ℝ, ∑ i, (twoEdges *ᵥ L) i = 0) ∧
    windowSuscEps 1 ε twoEdges firstPair = 0 := by
  have hpair (L : Fin 2 → ℝ) : windowCharge 1 (twoEdges *ᵥ L) firstPair = 0 := by
    norm_num [windowCharge, firstPair, twoEdges, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro L
    simp [twoEdges, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
  · simp [windowSuscEps, windowSecondMomentEps, windowCovEps, hpair]

/-- At positive regulator the disconnected example has a positive Gaussian
normalization. A zero-sum vector carrying charge between the pairs lies outside its image. -/
theorem twoEdges_partition_and_range {ε : ℝ} (hε : 0 < ε) :
    (0 < ∫ L : Fin 2 → ℝ, Real.exp (-divActionEps 1 ε twoEdges L)) ∧
    (∑ i : Fin 4, (![1, 0, -1, 0] : Fin 4 → ℝ) i) = 0 ∧
    ¬ ∃ L, twoEdges *ᵥ L = (![1, 0, -1, 0] : Fin 4 → ℝ) := by
  refine ⟨?_, by norm_num [Fin.sum_univ_four], ?_⟩
  · simp_rw [divActionEps_eq_quad]
    exact (gaussian_moments_posDef (divOpEps_isHermitian _ _ twoEdges)
      (divOpEps_eigenvalues_pos (by norm_num) hε twoEdges)).2.1
  · rintro ⟨L, h⟩
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    norm_num [twoEdges, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
    linarith

/-- At unit cell volume on the disconnected edges, the two complementary pair
susceptibilities sum to zero. The corresponding size formulas sum to one half. -/
theorem twoEdges_complementary_limit :
    (∀ ε : ℝ, windowSuscEps 1 ε twoEdges firstPair = 0 ∧
      windowSuscEps 1 ε twoEdges firstPairᶜ = 0) ∧
    ¬ Tendsto (fun ε : ℝ => windowSuscEps 1 ε twoEdges firstPair +
        windowSuscEps 1 ε twoEdges firstPairᶜ) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) ∧
    windowSuscLim 4 firstPair.card + windowSuscLim 4 firstPairᶜ.card = 1 / 2 := by
  have hc := complementary_window_identities (N := 4) (by decide)
    (by norm_num : (0 : ℝ) < 1) twoEdges (twoEdges_pair 1).1 firstPair
  have hboth (ε : ℝ) : windowSuscEps 1 ε twoEdges firstPair = 0 ∧
      windowSuscEps 1 ε twoEdges firstPairᶜ = 0 := by
    have hweighted := (hc.2.1 ε).2.2 (by decide) (by decide)
    have hcard : firstPairᶜ.card = 2 := by decide
    rw [(twoEdges_pair ε).2, hcard] at hweighted
    exact ⟨(twoEdges_pair ε).2, by norm_num at hweighted; linarith⟩
  refine ⟨hboth, ?_, hc.2.2⟩
  intro hhalf
  have hzero : Tendsto (fun ε : ℝ => windowSuscEps 1 ε twoEdges firstPair +
      windowSuscEps 1 ε twoEdges firstPairᶜ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [fun ε => (hboth ε).1, fun ε => (hboth ε).2, add_zero] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ)))
  have heq := tendsto_nhds_unique hzero hhalf
  norm_num at heq

/-- For positive cell volume, at least two sites, and image equal to the full
zero-sum subspace, the susceptibilities of a nonempty proper window and its
complement sum to one half in the limit as the regulator tends to zero from above. -/
theorem complementary_limit_of_full_image {N M : ℕ} (hN : 2 ≤ N) {d : ℝ} (hd : 0 < d)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm : ∀ q : Fin N → ℝ, (∃ L, D *ᵥ L = q) ↔ ∑ i, q i = 0)
    (W : Finset (Fin N)) (hW : 0 < W.card) (hWlt : W.card < N) :
    Tendsto (fun ε : ℝ => windowSuscEps d ε D W + windowSuscEps d ε D Wᶜ)
      (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
  have hc : W.card + Wᶜ.card = N := by simp
  have hlim := ((windowSuscEps_tendsto (by omega) hd D hIm W hW).2).add
    (windowSuscEps_tendsto (by omega) hd D hIm Wᶜ (by omega)).2
  have hsum := (complementary_window_identities hN hd D
    (fun L => (hIm _).1 ⟨L, rfl⟩) W).2.2
  simpa only [hsum] using hlim

/-- On the open chain the charge of the first pair is the middle edge variable. -/
lemma chain_pair_charge (L : Fin 3 → ℝ) :
    windowCharge 1 (chainDiv 4 *ᵥ L) firstPair = L 1 := by
  norm_num [firstPair, windowCharge, chainDiv_mulVec_apply]

/-- The precision sends this test vector to a multiple of the middle basis vector. -/
lemma chain_precision_test (ε : ℝ) :
    divOpEps 1 ε (chainDiv 4) *ᵥ ![1, 2 + ε, 1] =
      ![0, (2 + ε)^2 - 2, 0] := by
  have hgram := (chainDiv_transpose_mul_self (N := 4) (by decide)).1
  have hsum (f : Fin (4 - 1) → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 :=
    Fin.sum_univ_three f
  ext i
  fin_cases i <;>
    norm_num [divOpEps, Matrix.mulVec, dotProduct, hsum, hgram,
      Matrix.one_apply]
  ring

/-- Exact response of the two-site window at unit cell volume and positive regulator. -/
theorem chain_pair_susceptibility {ε : ℝ} (hε : 0 < ε) :
    windowSuscEps 1 ε (chainDiv 4) firstPair =
      (2 + ε) / (4 * ((2 + ε)^2 - 2)) := by
  let A := divOpEps 1 ε (chainDiv 4)
  have hA : A.IsHermitian := divOpEps_isHermitian _ _ _
  let U : Matrix (Fin 3) (Fin 3) ℝ := hA.eigenvectorUnitary
  let B := U * Matrix.diagonal (fun k => (hA.eigenvalues k)⁻¹) * Uᵀ
  obtain ⟨_, _, _, hcov, _, hleft⟩ :=
    gaussian_moments_posDef hA (divOpEps_eigenvalues_pos (by norm_num) hε _)
  change B * A = 1 at hleft
  have h := congrArg (fun v : Fin 3 → ℝ => (B *ᵥ v) 1) (chain_precision_test ε)
  change (B *ᵥ (A *ᵥ _)) 1 = _ at h
  rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] at h
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
  have hden : 0 < (2 + ε)^2 - 2 := by nlinarith [sq_nonneg ε]
  have hvar := hcov (1 : Fin 3) 1
  change _ = (1 / 2 : ℝ) * B 1 1 at hvar
  unfold windowSuscEps windowSecondMomentEps windowCovEps
  simp_rw [chain_pair_charge, divActionEps_eq_quad]
  rw [hvar]
  norm_num [firstPair]
  field_simp [hden.ne']
  nlinarith [h]

/-- The regulator limit for the same nonempty proper window on the open chain. -/
theorem chain_pair_limit :
    Tendsto (fun ε : ℝ => windowSuscEps 1 ε (chainDiv 4) firstPair)
      (𝓝[>] 0) (𝓝 (1 / 4 : ℝ)) := by
  have h := (windowSuscEps_tendsto (N := 4) (by decide) (by norm_num : (0 : ℝ) < 1)
    (chainDiv 4) (chainDiv_range_iff (by decide)) firstPair (by decide)).2
  norm_num [firstPair, windowSuscLim] at h ⊢
  exact h

/-- At the empty window the volume normalization uses Lean's division by zero.
The algebraic expression for a nonempty window has a different value at size zero. -/
theorem empty_window_boundary {N M : ℕ} (d ε : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) :
    windowSuscEps d ε D ∅ = 0 ∧ windowSuscLim N 0 = 1 / 2 := by
  simp [windowSuscEps, windowSuscLim]

end LeanHEP.Topics.StrongCP.Audits.R001_203
