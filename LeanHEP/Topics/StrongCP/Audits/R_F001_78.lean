/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_78

/-!
# R-F001-78. Certification witnesses for F001-78 (odd-root split, boundary guards, and finite window)

Witnesses non-vacuity and sharpness of hypotheses in `T001_78.lean`:
1. `oddRoot_one_fifth_split`: at the nontrivial 5th root twist `t = 1/5`, `cutoff_first_odd`
   converges to `(B, c(m))` while `volume_first_odd` (`W = 1 > 0`) proves non-existence of both
   volume-first iterated limits.
2. `w_zero_degenerate_limit`: at `W = 0`, `win B m t 0 N L = B` identically even at `t = 1/5`,
   witnessing why `0 < W` is strictly necessary in `volume_first_odd`.
3. `negative_B_breaks_pair_eq`: at `B = -1 < 0`, `L = 2`, `pair (-1) 0 0 0 = 0 ≠ -1/2`,
   witnessing why `0 ≤ B` is strictly necessary in `pair_eq` and `connected_average`.
4. `half_integer_full_split`: at `t = 1/2`, `m = 1`, `B = 1`, `W = 2`, compares `cutoff_first_half`
   (shifted local limit and `Re → -∞` inner global limit) with `volume_first_half` (`B` and `0`).
5. `finite_window_and_full_average_witness`: concrete `L = 3, W = 2, B = 1` realization of
   `window_realised` and `full_average`.

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_78

open Filter Topology
open LeanHEP.Topics.StrongCP.PeriodicWinding
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.LocalGlobal

noncomputable section

/-- `t = 1/5` is a nontrivial 5th root of unity (`oddRoot (1/5)`). -/
lemma oddRoot_one_fifth : Gapped.oddRoot (1 / 5 : ℝ) := by
  refine ⟨?_, ⟨2, ?_⟩⟩
  · rw [ne_eq, phaseExp_eq_one_iff]
    rintro ⟨k, hk⟩
    have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hfrac : (1 / 5 : ℝ) = (k : ℝ) := by
      apply mul_left_cancel₀ hπ
      linear_combination hk
    have hk5 : (5 * k : ℤ) = 1 := by
      exact_mod_cast (show (5 : ℝ) * (k : ℝ) = 1 by linarith)
    omega
  · rw [phaseExp_pow_eq_one_iff]
    refine ⟨1, ?_⟩
    push_cast
    ring

/-- At `t = 1/5` (nontrivial odd-order root) with `m = 1, B = 1, W = 1`:
sector-first converges to `(1, c(1))`, whereas neither volume-first iterated limit exists. -/
theorem oddRoot_one_fifth_split :
    IteratedLimit (fun L N => win 1 1 (1 / 5 : ℝ) 1 N L) atTop atTop (1 : ℂ) ∧
      IteratedLimit (fun L N => glob 1 (1 / 5 : ℝ) N L) atTop atTop
        (rotorContactSusceptibility 1 : ℂ) ∧
      (¬ ∃ z, IteratedLimit (win 1 1 (1 / 5 : ℝ) 1) atTop atTop z) ∧
      ¬ ∃ z, IteratedLimit (glob 1 (1 / 5 : ℝ)) atTop atTop z := by
  have hc := cutoff_first_odd (B := 1) (W := 1) (m := 1) (t := 1 / 5) (by norm_num) oddRoot_one_fifth
  have hv := volume_first_odd (B := 1) (W := 1) (by norm_num) (m := 1) (t := 1 / 5)
    (by norm_num) oddRoot_one_fifth
  exact ⟨hc.1, hc.2, hv.1, hv.2⟩

/-- At `W = 0`, `win B m t 0 N L = B` identically even at the odd root `t = 1/5`, so its
volume-first iterated limit exists (witnessing necessity of `0 < W` in `volume_first_odd`). -/
theorem w_zero_degenerate_limit :
    IteratedLimit (win 1 1 (1 / 5 : ℝ) 0) atTop atTop (1 : ℂ) := by
  refine ⟨fun _ => (1 : ℂ), Eventually.of_forall fun N => ?_, tendsto_const_nhds⟩
  have hconst : (fun L => win 1 1 (1 / 5 : ℝ) 0 N L) = fun _ => (1 : ℂ) := by
    funext L
    simp [win, window]
  rw [hconst]
  exact tendsto_const_nhds

/-- For `B = -1 < 0` on `L = 2` sites, `Real.sqrt (2 * (-1)) = 0` makes `pair (-1) 0 0 0 = 0`,
which disagrees with the `pair_eq` RHS `-1 - (-1)/2 + 0 = -1/2` (necessity of `0 ≤ B`). -/
theorem negative_B_breaks_pair_eq :
    pair (-1) 0 (0 : Fin 2) 0 = 0 ∧
      ((if dist (0 : Fin 2) 0 = 0 then (-1 : ℝ) else 0) - (-1 : ℝ) / 2 + ((0 : ℤ) / (2 : ℝ)) ^ 2) =
        -(1 / 2 : ℝ) ∧
      pair (-1) 0 (0 : Fin 2) 0 ≠
        (if dist (0 : Fin 2) 0 = 0 then (-1 : ℝ) else 0) - (-1 : ℝ) / 2 + ((0 : ℤ) / (2 : ℝ)) ^ 2 := by
  have hsqrt : Real.sqrt (-2 : ℝ) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (by norm_num)
  have hp : pair (-1) 0 (0 : Fin 2) 0 = 0 := by
    simp [pair, avg, charge, hsqrt]
  have hrhs : ((if PeriodicWinding.dist (0 : Fin 2) 0 = 0 then (-1 : ℝ) else 0) - (-1 : ℝ) / 2 +
      ((0 : ℤ) / (2 : ℝ)) ^ 2) = -(1 / 2 : ℝ) := by
    norm_num [PeriodicWinding.dist_zero]
  refine ⟨hp, hrhs, ?_⟩
  rw [hp, hrhs]
  norm_num

/-- At the half-integer twist `t = 1/2` with `m = 1, B = 1, W = 2`:
sector-first shifts the local limit to `1 + 2 * halfCoefficient 1 0` and sends `Re(connected) → -∞`,
while volume-first gives local `1` and global `0`. -/
theorem half_integer_full_split :
    halfCoefficient 1 0 ≠ 0 ∧
      IteratedLimit (fun L N => win 1 1 (1 / 2 : ℝ) 2 N L) atTop atTop
        ((1 : ℂ) + (2 : ℂ) * halfCoefficient 1 0) ∧
      Tendsto (fun L : ℕ => (connected 1 L 0 (1 / 2 : ℝ)).re) atTop atBot ∧
      IteratedLimit (win 1 1 (1 / 2 : ℝ) 2) atTop atTop (1 : ℂ) ∧
      IteratedLimit (glob 1 (1 / 2 : ℝ)) atTop atTop 0 := by
  have hc := cutoff_first_half (B := 1) (W := 2) (r := 0) (m := 1) (by norm_num)
  have hv := volume_first_half (B := 1) (W := 2) (r := 0) (m := 1) (by norm_num)
  refine ⟨hc.1, ?_, ?_, ?_, ?_⟩
  · simpa using hc.2.1
  · simpa using hc.2.2.2
  · simpa using hv.1
  · simpa using hv.2

/-- Concrete finite-lattice witness (`L = 3, W = 2, B = 1, V = 4`) of `window_realised`
and `full_average`. -/
theorem finite_window_and_full_average_witness :
    let S := (Finset.univ : Finset (Fin 2)).map (Fin.castLEEmb (by decide : 2 ≤ 3))
    ∑ y ∈ S, kernel 1 (4 : ℂ) (⟨0, by decide⟩ : Fin 3) y = 3 ∧
      (∑ x : Fin 3, ∑ y : Fin 3, kernel 1 (4 : ℂ) x y) / (3 : ℂ) = 4 := by
  intro S
  constructor
  · have h := window_realised (L := 3) 1 (4 : ℂ) (W := 2) (by decide) (by decide)
    rw [h]
    simp [window, smoothConn]
    ring
  · exact full_average (L := 3) 1 (4 : ℂ) (by decide)

end

end LeanHEP.Topics.StrongCP.Audits.R_F001_78
