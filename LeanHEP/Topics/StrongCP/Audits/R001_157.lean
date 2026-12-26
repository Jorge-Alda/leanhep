import LeanHEP.Topics.StrongCP.Extensions.T001_157

/-!
# A scaled error at equal masses and directional limits at a singular point

We test the signed correction at the centre of the boundary layer, where both
scaled parameters vanish. We then vary the direction of approach to a single
point on the singular locus of the off-diagonal coefficient.
-/

open Real Filter Topology
open LeanHEP.Topics.StrongCP.ChiralVacuumClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_150
open LeanHEP.Topics.StrongCP.Extensions.T001_157

namespace LeanHEP.Topics.StrongCP.Audits.R001_157

/-- At masses two and angle π, the positive canted minimum for c = n + 2
has a signed error whose product with c² tends to one. -/
theorem equal_mass_scaled_error :
    let c : ℕ → ℝ := fun n => (n : ℝ) + 2
    let u : ℕ → ℝ := fun n => arccos (2 / (2 * c n))
    (∀ n, IsGlobalMinimizer (reducedPotential 2 2 (c n) π) (u n) (u n)) ∧
      Tendsto (fun n => (c n) ^ 2 * (K 2 2 (u n) (u n) - Kstar 2 2 π)) atTop (𝓝 1) := by
  intro c u
  have hc (n : ℕ) : 1 < c n := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos (n : ℕ) : 0 < c n := lt_trans zero_lt_one (hc n)
  have hmin (n : ℕ) : IsGlobalMinimizer (reducedPotential 2 2 (c n) π) (u n) (u n) := by
    apply (reducedPotential_dashen_canted_minimizers (a := 2) (by norm_num) (hpos n)
      (by linarith [hc n]) (u n) (u n)).mpr
    exact ⟨0, 0, Or.inl (by simp [u])⟩
  have hbox (n : ℕ) : u n ∈ Set.Ioc (-π) π :=
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr pi_pos) (arccos_nonneg _), arccos_le_pi _⟩
  have hmax (y : ℝ) (hy : 0 ≤ y) : layerObj 0 0 y ≤ layerObj 0 0 1 := by
    simp [layerObj, Real.sqrt_sq hy]
    nlinarith [sq_nonneg (y - 1)]
  refine ⟨hmin, ?_⟩
  have h := layer_K_scaled_limit (a := 2) (b := fun _ => 2) (c := c) (s := fun _ => π)
    (u := u) (v := u) (E := 0) (D := 0) (x := 1)
    (by norm_num) (fun _ => by norm_num) hpos
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    le_rfl le_rfl (by simp [layerE]) (by simp [layerD])
    hbox hbox hmin (.of_forall fun n => ⟨le_rfl, sin_nonneg_of_nonneg_of_le_pi
      (arccos_nonneg _) (hbox n).2⟩) zero_le_one hmax
  norm_num at h
  exact h

/-- With masses three and one, every real number is a directional limit at
(π, −π) with β = π. The coefficient at that point evaluates to zero. -/
theorem singular_point_real_limits :
    offDiagCoeff 3 1 π π (-π) = 0 ∧
      ∀ L : ℝ, ∃ d : ℝ, Tendsto (fun ε : ℝ =>
        offDiagCoeff 3 1 π (π + (d + 1) / 2 * ε) (-π + (d - 1) / 2 * ε))
        (𝓝[≠] 0) (𝓝 (L : ℂ)) := by
  have hdiff : π - (-π) = 2 * π + (0 : ℤ) * (4 * π) := by push_cast; ring
  have hsum : π + π + (-π) = (2 * 0 + 1 : ℤ) * π := by push_cast; ring
  refine ⟨offDiagCoeff_eq_zero_at_singular _ _ _ _ _ ?_, ?_⟩
  · convert cos_pi_div_two using 2
    ring
  · intro L
    let d := (L - 2) / 2
    refine ⟨d, ?_⟩
    have h := offDiagCoeff_indeterminate_directional (m₁ := 3) (m₂ := 1)
      (k := 0) (n := 0) hdiff hsum d
    have hL : (-1 : ℝ) ^ (0 : ℤ) * ((3 + 1) / 2 + (3 - 1) * d) = L := by
      simp only [zpow_zero, one_mul, d]
      ring
    rwa [hL] at h

end LeanHEP.Topics.StrongCP.Audits.R001_157
