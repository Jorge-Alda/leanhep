import LeanHEP.Topics.ContinuumQCD.Extensions.T002_20

/-! # Two hypotheses in the convergence results of T002-20

The unit disk admits a bounded sequence which vanishes on the real axis and
oscillates at `I / 2`. This tests the holomorphy hypothesis in `vitali_ball`.
A second sequence has normalized entire logarithms with uniformly bounded
exponentials on the disk. Its energies oscillate at `1 / 2` and their
curvatures oscillate at zero. This tests the real-interval convergence
hypothesis in `tendsto_curvature_of_zerofree_exp_bound`. -/

noncomputable section

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_20

open Filter Topology
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_20

theorem no_limit_of_parity {f : ℕ → ℂ} {a b : ℂ} (hab : a ≠ b)
    (he : ∀ m, f (2 * m) = a) (ho : ∀ m, f (2 * m + 1) = b) :
    ¬ ∃ L, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L, h⟩
  have hsub (j : ℕ) : Tendsto (fun m : ℕ => 2 * m + j) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n, fun m hm => by omega⟩
  have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 L) := by
    simpa [Function.comp_def, he] using h.comp (hsub 0)
  have hb : Tendsto (fun _ : ℕ => b) atTop (𝓝 L) := by
    simpa [Function.comp_def, ho] using h.comp (hsub 1)
  exact hab ((tendsto_nhds_unique tendsto_const_nhds ha).trans
    (tendsto_nhds_unique hb tendsto_const_nhds))

def alternatingIm (k : ℕ) (z : ℂ) : ℂ := if Even k then 0 else (z.im : ℂ)

/-- All restrictions to the real axis vanish. The open unit disk admits
no locally uniform limit of this bounded sequence. -/
theorem real_axis_without_holomorphy :
    (∀ k z, z ∈ Metric.ball (0 : ℂ) 1 → ‖alternatingIm k z‖ ≤ 1) ∧
    (∀ k (t : ℝ), alternatingIm k t = 0) ∧
    ¬ ∃ g, TendstoLocallyUniformlyOn alternatingIm g atTop (Metric.ball 0 1) := by
  refine ⟨?_, fun k t => by simp [alternatingIm], ?_⟩
  · intro k z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    by_cases hk : Even k
    · simp [alternatingIm, hk]
    · simpa [alternatingIm, hk, Complex.norm_real, Real.norm_eq_abs] using
        (Complex.abs_im_le_norm z).trans hz'.le
  · rintro ⟨g, hg⟩
    have hz : Complex.I / 2 ∈ Metric.ball (0 : ℂ) 1 := by
      norm_num [Metric.mem_ball]
    apply no_limit_of_parity (f := fun k => alternatingIm k (Complex.I / 2))
      (a := 0) (b := 1 / 2) (by norm_num) _ _ ⟨_, hg.tendsto_at hz⟩
    · intro m
      simp [alternatingIm]
    · intro m
      simp [alternatingIm, Complex.div_ofNat_im]

def logBranch (k : ℕ) (z : ℂ) : ℂ := if Even k then 0 else z ^ 2

/-- At unit volume the exponentials obey the common bound `exp 1` on the
unit disk. The negative logarithms at one half and their second derivatives
at zero both fail to converge. -/
theorem bounded_branches_without_real_limit :
    (∀ k, Differentiable ℂ (logBranch k) ∧ logBranch k 0 = 0) ∧
    (∀ k z, z ∈ Metric.ball (0 : ℂ) 1 →
      ‖Complex.exp (logBranch k z)‖ ≤ Real.exp 1) ∧
    (¬ ∃ L, Tendsto (fun k => -logBranch k (1 / 2)) atTop (𝓝 L)) ∧
    ¬ ∃ L, Tendsto (fun k => iteratedDeriv 2 (fun t : ℝ => -logBranch k (t : ℂ)) 0)
      atTop (𝓝 L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    constructor
    · change Differentiable ℂ (fun z : ℂ => if Even k then 0 else z ^ 2)
      by_cases hk : Even k <;> simp only [hk, if_true, if_false] <;> fun_prop
    · simp [logBranch]
  · intro k z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [Complex.norm_exp, Real.exp_le_exp]
    by_cases hk : Even k
    · simp [logBranch, hk]
    · refine (Complex.re_le_norm _).trans ?_
      simpa [logBranch, hk, norm_pow] using pow_le_one₀ (n := 2) (norm_nonneg z) hz'.le
  · apply no_limit_of_parity (a := 0) (b := -(1 / 4)) (by norm_num)
    · intro m
      simp [logBranch]
    · intro m
      norm_num [logBranch]
  · have hquad : iteratedDeriv 2 (fun t : ℝ => -(t : ℂ) ^ 2) 0 = -2 := by
      rw [iteratedDeriv_comp_ofReal isOpen_univ
        (f := fun z : ℂ => -(z ^ 2)) (by fun_prop) 2 0 (Set.mem_univ _)]
      simp [iteratedDeriv_fun_neg, iteratedDeriv_pow]
    apply no_limit_of_parity (a := 0) (b := -2) (by norm_num)
    · intro m
      simp [logBranch]
    · intro m
      simpa [logBranch] using hquad

end LeanHEP.Topics.ContinuumQCD.Audits.R002_20
