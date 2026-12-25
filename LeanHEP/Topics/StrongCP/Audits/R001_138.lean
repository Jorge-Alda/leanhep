import LeanHEP.Topics.StrongCP.Extensions.T001_138
import LeanHEP.Topics.StrongCP.Audits.R001_102

/-!
At cutoff one, the twist for α = 0 and θ = π/3 cancels the leading geometric
sum. We evaluate the same shifted Bessel quotient on the imaginary axis and
on the parabola with real part x and imaginary part x².

@arossia94 | gpt-6.2-astra | ultra
-/

open Filter Topology LeanHEP
open LeanHEP.Topics.StrongCP.Extensions.T001_97
open LeanHEP.Topics.StrongCP.Extensions.T001_102
open LeanHEP.Topics.StrongCP.Extensions.T001_130
open LeanHEP.Topics.StrongCP.Extensions.T001_138

namespace LeanHEP.Topics.StrongCP.Audits.R001_138

noncomputable section

def parabola (x : ℝ) : ℂ := ⟨x, x ^ 2⟩

lemma parabola_decay :
    Tendsto (fun x => ‖parabola x‖ * Real.exp (-(2 * x))) atTop (𝓝 0) := by
  have decay : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(2 * x))) atTop (𝓝 0) := by
    simpa [Real.rpow_two, neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 2 two_pos)
  refine squeeze_zero' (Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    ?_ (show Tendsto (fun x : ℝ => 2 * (x ^ 2 * Real.exp (-(2 * x)))) atTop (𝓝 0) by
      simpa using decay.const_mul 2)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have h := Complex.norm_le_abs_re_add_abs_im (parabola x)
  change ‖parabola x‖ ≤ |x| + |x ^ 2| at h
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (sq_nonneg _)] at h
  nlinarith [mul_nonneg (show 0 ≤ x from by linarith) (sub_nonneg.mpr hx)]

/-- The denominator is eventually nonzero along each path. The shift by one
has distinct finite limits at the same cutoff and the same twist. -/
theorem two_paths_at_one_root :
    let q := twist 0 (Real.pi / 3)
    let L := 1 + 2 * ((1 - q) / (1 + q))
    let S := fun (d : ℤ) (w : ℂ) => shiftSum 1 q d w
    dirichletSum 1 q = 0 ∧ L ≠ -1 ∧
    (∀ᶠ x : ℝ in atTop, S 0 (tilted x 0) ≠ 0) ∧
    Tendsto (fun x => S 1 (tilted x 0) / S 0 (tilted x 0)) atTop (𝓝 (-1)) ∧
    (∀ᶠ x : ℝ in atTop, S 0 (parabola x) ≠ 0) ∧
    Tendsto (fun x => S 1 (parabola x) / S 0 (parabola x)) atTop (𝓝 L) := by
  intro q L S
  have hq : q ≠ 0 := twist_ne_zero _ _
  have root : dirichletSum 1 q = 0 := R001_102.third_root
  have hsum : 1 + q ≠ 0 := by simpa [add_comm] using (moments_of_root hq root).1
  have distinct : L ≠ -1 := by
    intro heq
    dsimp only [L] at heq
    field_simp [hsum] at heq
    have impossible : (4 : ℂ) = 0 := by linear_combination heq
    norm_num at impossible
  have axis := tilted_tendsto (ε := fun _ => 0) (fun _ => le_rfl)
    (fun _ => by positivity)
  have bounded : ∀ᶠ x : ℝ in atTop, (tilted x 0).re ≤ 0 := by simp [tilted_re]
  obtain ⟨axis_ne, axis_lim⟩ := shift_strip_root axis bounded hq root 1
  have quadrant_limit : Tendsto parabola atTop quadrant := by
    refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_, tendsto_principal.mpr ?_⟩
    · exact tendsto_atTop_mono (fun x => Complex.re_le_norm (parabola x)) tendsto_id
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact ⟨hx, sq_nonneg x⟩
  have slope : Tendsto (fun x : ℝ => x / x ^ 2) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  obtain ⟨curve_ne, curve_lim⟩ := shift_strong quadrant_limit
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)) slope tendsto_id parabola_decay 1 hq 1
  exact ⟨root, distinct, axis_ne, by simpa [S] using axis_lim, curve_ne,
    by simpa [S, L, root] using curve_lim⟩

def two_paths_at_one_root_provenance : ProvenanceRecord :=
  { shift_strong_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Audits.R001_138.two_paths_at_one_root"
    signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩ }

end
end LeanHEP.Topics.StrongCP.Audits.R001_138
