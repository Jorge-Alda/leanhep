import LeanHEP.Topics.StrongCP.Extensions.T001_141

/-!
Independent review of the massless fixed-sector ratio in Ai:2020ptm#EQ-02.
In a Hausdorff complex algebra with continuous scalar multiplication, a nonzero
limit of the mass times the ratio rules out a finite limit of the ratio. The example uses the sector of index one in an algebra with
the indiscrete topology. Its denominator is nonzero at every positive mass.

@arossia94 | gpt-6.2-astra | ultra
-/

open Filter Topology LeanHEP
open LeanHEP.Topics.StrongCP.Extensions.T001_97
open LeanHEP.Topics.StrongCP.Extensions.T001_102
open LeanHEP.Topics.StrongCP.Extensions.T001_141

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_141

/-- With continuous scalar multiplication in a Hausdorff algebra, a finite right-hand
limit of the ratio at zero forces its mass-scaled limit to vanish. -/
theorem finite_limit_forces_zero_residue {R : Type*} [Ring R] [Algebra ℂ R]
    [TopologicalSpace R] [T2Space R] [ContinuousSMul ℂ R] {f : ℝ → R} {a b : R}
    (hscaled : Tendsto (fun m : ℝ => (m : ℂ) • f m) (𝓝[>] 0) (𝓝 a))
    (hfinite : Tendsto f (𝓝[>] 0) (𝓝 b)) : a = 0 := by
  have hm : Tendsto (fun m : ℝ => (m : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hscaled (by simpa using hm.smul hfinite)

/-- Take c = V = H = d = G = 1, S = α = θ = 0, and y = m. -/
def ratio (R : Type*) [Ring R] [Algebra ℂ R] (m : ℝ) : R :=
  (sectorZ (m : ℂ) 1 0 0 1)⁻¹ • sectorCorr (1 : R) 1 0 (m : ℂ) 1 m 0 0 1

theorem denominator_ne_zero {m : ℝ} (hm : 0 < m) : sectorZ (m : ℂ) 1 0 0 1 ≠ 0 := by
  have harg : 2 * ((m : ℂ) * 1) = ((2 * m : ℝ) : ℂ) := by push_cast; ring
  rw [sectorZ, harg, besselIC_ofReal]
  exact mul_ne_zero (zpow_ne_zero _ (twist_ne_zero 0 0))
    (Complex.ofReal_ne_zero.mpr (besselI_pos_of_pos (mul_pos two_pos hm) 1).ne')

section Example

abbrev ExampleAlgebra : Type := ULift ℂ
local instance : TopologicalSpace ExampleAlgebra := ⊤
local instance : ContinuousAdd ExampleAlgebra := ⟨continuous_top⟩
local instance : ContinuousSMul ℂ ExampleAlgebra := ⟨continuous_top⟩

/-- The nonzero residue equals one. In this topology the same unscaled sector
ratio tends to every element of the algebra as the positive mass tends to zero. -/
theorem nonzero_residue_with_finite_limit :
    (1 : ExampleAlgebra) ≠ 0 ∧ projR (1 : ExampleAlgebra) = 1 ∧
    Tendsto (fun m : ℝ => (m : ℂ) • ratio ExampleAlgebra m) (𝓝[>] 0) (𝓝 (1 : ExampleAlgebra)) ∧
    ∀ b : ExampleAlgebra, Tendsto (ratio ExampleAlgebra) (𝓝[>] 0) (𝓝 b) := by
  have hproj : projR (1 : ExampleAlgebra) = 1 := by
    simpa [projL] using (projL_add_projR (1 : ExampleAlgebra))
  refine ⟨one_ne_zero, hproj, ?_, ?_⟩
  · simpa [ratio, hproj] using (fixedSectorRatio_pos_residue
      (1 : ExampleAlgebra) 1 0 (c := 1) (V := 1) zero_lt_one zero_lt_one 0 0 (d := 1) (by decide))
  · intro b
    rw [_root_.nhds_top (a := b)]
    exact le_top

end Example

def nonzero_residue_with_finite_limit_provenance : ProvenanceRecord :=
  { fixedSectorRatio_pos_residue_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Audits.R001_141.nonzero_residue_with_finite_limit"
    signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩ }

end LeanHEP.Topics.StrongCP.Audits.R001_141
