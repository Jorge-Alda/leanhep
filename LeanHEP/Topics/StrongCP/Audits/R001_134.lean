import LeanHEP.Topics.StrongCP.Extensions.T001_134

/-!
# Residual cosine and limiting current in the two-angle potential

We evaluate the residual-cosine threshold at unequal masses and construct a
path with a finite positive limit of the product of the coupling and the mass
difference. The comparison uses Ai:2025quf#EQ-06 and #LIMIT-01,
clearingcomment.tex L203–209.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

open Filter Topology Real Set
open LeanHEP.Topics.StrongCP.ChiralVacuumClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_116
open LeanHEP.Topics.StrongCP.Extensions.T001_134

namespace LeanHEP.Topics.StrongCP.Audits.R001_134

/-- At masses 3 and 4 and coupling 12/5, every minimum at π has zero
residual cosine, and two minima differ modulo the periods. -/
theorem threshold_pair :
    (∀ u v, IsGlobalMinimizer (reducedPotential 3 4 (12 / 5) π) u v →
      cos (π - u - v) = 0) ∧
    ∃ u v x y, IsGlobalMinimizer (reducedPotential 3 4 (12 / 5) π) u v ∧
      IsGlobalMinimizer (reducedPotential 3 4 (12 / 5) π) x y ∧ ¬ Same u v x y := by
  constructor
  · intro u v hm
    apply (residual_sign (by norm_num) (by norm_num) (by norm_num) hm).2.mpr
    norm_num [threshold_pi, Real.sqrt_div]
  · by_contra! h
    have H := (unique_iff (a := 3) (b := 4) (c := 12 / 5)
      (by norm_num) (by norm_num) (by norm_num) π).mp h
    norm_num at H

/-- The continuous periodic envelope attains its minimum on one period. -/
theorem attained (a b c s : ℝ) :
    ∃ u v, IsGlobalMinimizer (reducedPotential a b c s) u v := by
  let F : ℝ → ℝ := fun t => -(radius a b t) - c * cos (s - t)
  have hc : Continuous F := by unfold F radius; fun_prop
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr two_pi_pos.le : (Set.Icc (0 : ℝ) (2 * π)).Nonempty)
    hc.continuousOn
  obtain ⟨u, hu⟩ := fixedSum_radius_attained a b t
  refine ⟨u, t-u, (global_min_iff_envelope ..).2 ?_⟩
  rw [show u + (t-u) = t by ring]
  refine ⟨hu, fun x => ?_⟩
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc two_pi_pos x 0
  rw [zsmul_eq_mul, zero_add] at hk
  have hh := isMinOn_iff.mp ht (x + (k:ℝ) * (2*π)) ⟨hk.1.le, hk.2⟩
  simpa only [F, radius, cos_add_int_mul_two_pi,
    show s - (x + (k:ℝ)*(2*π)) = (s-x) - (k:ℝ)*(2*π) by ring,
    cos_sub_int_mul_two_pi] using hh

/-- For a = k = 1, choose b = 1 + 1/(n+1) and c = (12/5)(n+1).
There exist minimizing angles along this path. Their current tends to 4/5
and the absolute error tends to the positive number 4/5 − 1/√2. -/
theorem finite_rate_path :
    let b := fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)
    let c := fun n : ℕ => (12 / 5 : ℝ) * ((n : ℝ) + 1)
    let s := fun n => π - (b n - 1)
    ∃ u v : ℕ → ℝ, (∀ n, IsGlobalMinimizer (reducedPotential 1 (b n) (c n) (s n)) (u n) (v n)) ∧
      Tendsto (fun n => sin (u n)) atTop (𝓝 (4/5)) ∧
      Tendsto (fun n => |sin (u n) - largeLambdaSineFormula 1 (b n) (s n)|) atTop
        (𝓝 (4/5 - 1/√2)) ∧ 0 < (4/5 : ℝ) - 1/√2 := by
  intro b c s
  choose u v huv using (fun n : ℕ => attained 1 (b n) (c n) (s n))
  have hm (n : ℕ) : IsGlobalMinimizer (reducedPotential 1 (b n) (c n)
      (π - 1 * (b n - 1))) (u n) (v n) := by simpa [s] using huv n
  have hb (n : ℕ) : 1 < b n := lt_add_of_pos_right _ (by positivity)
  have hl : Tendsto b atTop (𝓝 1) := by
    simpa [b] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hc : Tendsto c atTop atTop := ht.const_mul_atTop (by norm_num : (0 : ℝ) < 12/5)
  have hp : Tendsto (fun n => c n * (b n - 1)) atTop (𝓝 (12/5)) := by
    apply tendsto_const_nhds.congr
    intro n
    dsimp [b, c]
    field_simp
    ring
  have hr : JointRoot 1 1 (12/5) (4/5) := by
    norm_num [JointRoot, Real.sqrt_div]
  have hcur := joint_finite zero_lt_one zero_lt_one (by norm_num) hr hb hl hc hp hm
  have herr := (joint_error zero_lt_one zero_lt_one hb hl hc hm).2
    (12/5) (4/5) (by norm_num) hr hp
  refine ⟨u, v, huv, by simpa using hcur, ?_⟩
  simpa [printedLimit, s, show (1 : ℝ) + 1 = 2 by norm_num] using herr

end LeanHEP.Topics.StrongCP.Audits.R001_134
