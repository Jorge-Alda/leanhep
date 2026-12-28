import LeanHEP.Topics.StrongCP.Extensions.T001_185

/-!
# Witnesses for the two-angle window models

R001-185. Concrete instances of the cutoff-root hypotheses in both models, the
interior densities found with three prescriptions at one uniform angle, and the
uniform-angle comparison of the local connected susceptibility in the dilute gas.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_185

open Filter Topology MeasureTheory
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165
open LeanHEP.Topics.StrongCP.Extensions.T001_185

noncomputable section

lemma tan_root : Real.tan (2*Real.pi/3/2) = √3 := by
  rw [show 2*Real.pi/3/2 = Real.pi/3 by ring, Real.tan_pi_div_three]

/-- The phase sum over |q| ≤ 1 vanishes at the angle 2π/3. -/
lemma phase_root : phaseWindowSum (2*Real.pi/3) 1 = 0 := by
  rw [phaseWindowSum_eq_zero_iff_real]
  refine ⟨?_, 1, by push_cast; ring⟩
  rintro ⟨m, hm⟩
  have h : (1 : ℝ) = 3*m := by
    have := Real.pi_pos
    nlinarith [mul_right_cancel₀ this.ne' (show (1 : ℝ)*Real.pi = 3*m*Real.pi by linarith)]
  have : (1 : ℤ) = 3*m := by exact_mod_cast h
  omega

lemma dirichlet_root : dirichletKernel 1 (2*Real.pi/3) = 0 := by
  rw [Lattice.dirichlet_zero_iff]
  exact ⟨1, 0, le_rfl, by norm_num, by push_cast; ring⟩

/-- Interior mean charge density of the gas for κ, V > 0 with both angles equal to
2π/3, after the exterior limit. It is zero in every fixed sector, 4√3 κ i with the
cutoff |q| ≤ 1, and √3 κ i with all sectors summed first. -/
theorem uniform_densities {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V) (d : ℤ) :
    let h := 2*Real.pi/3
    Tendsto (fun W : ℝ => GasResponse.inserted (fun j => (j : ℂ)) (κ*V) (κ*W) h h d /
      GasSector.sector (κ*V) (κ*W) h h d / (V : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun W : ℝ => GasRootMoments.cutNumerator (κ*V) (κ*W) h h 1 1 /
      GasSector.window (κ*V) (κ*W) h h 1 / (V : ℂ)) atTop
        (𝓝 (((4*√3*κ : ℝ) : ℂ) * Complex.I)) ∧
    Tendsto (fun W : ℝ => GasFull.meanDensity κ V W h h) atTop
        (𝓝 (((√3*κ : ℝ) : ℂ) * Complex.I)) := by
  intro h
  have hW : Tendsto (fun W : ℝ => κ*W) atTop atTop := tendsto_id.const_mul_atTop hκ
  have hVc : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  refine ⟨?_, ?_, ?_⟩
  · have hreg : phaseWindowSum h 0 ≠ 0 := by simp [phaseWindowSum, sectorWindow]
    have H := ((GasResponse.first_limits (κ*V) h h d 0 hreg).1.comp hW).div_const (V : ℂ)
    simpa [Function.comp_def, GasRoot.linearMoment] using H
  · have hr : GasRoot.rootFactor (κ*V) h h ≠ 0 := by simp [GasRoot.rootFactor]
    have H := ((GasRootMoments.first_limit (κ*V) h h 1 phase_root hr).comp hW).div_const (V : ℂ)
    have hv : GasRootMoments.rootFirst (κ*V) h h / (V : ℂ) =
        ((4*√3*κ : ℝ) : ℂ) * Complex.I := by
      rw [GasRootMoments.rootFirst, show Real.tan (h/2) = √3 from tan_root]
      simp only [GasRoot.linearMoment, GasRoot.quadraticMoment, GasRoot.rootFactor, sub_self,
        Real.sin_zero, Real.cos_zero]
      push_cast
      field_simp
      ring
    rw [hv] at H
    exact H
  · have H := GasFull.exterior_mean κ h h hV
    have hs : Real.sin h = √3/2 := by
      rw [show h = Real.pi - Real.pi/3 by simp only [h]; ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rwa [hs, show 2*κ*(√3/2) = √3*κ by ring] at H

/-- For κ, V > 0 and one uniform angle a, the local connected susceptibility of the
gas tends to 2κ in a fixed sector and to 2κ cos a in the full sum as the exterior
grows. The two limits agree exactly when a is an integer multiple of 2π. -/
theorem uniform_local_orders {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V) (a : ℝ) (d : ℤ) :
    Tendsto (fun W : ℝ =>
      (GasResponse.inserted (fun j => (j : ℂ)^2) (κ*V) (κ*W) a a d /
          GasSector.sector (κ*V) (κ*W) a a d -
        (GasResponse.inserted (fun j => (j : ℂ)) (κ*V) (κ*W) a a d /
          GasSector.sector (κ*V) (κ*W) a a d)^2) / (V : ℂ)) atTop (𝓝 ((2*κ : ℝ) : ℂ)) ∧
    Tendsto (fun W : ℝ => GasFull.localConnected κ V W a a) atTop
      (𝓝 ((2*κ*Real.cos a : ℝ) : ℂ)) ∧
    (2*κ*Real.cos a = 2*κ ↔ ∃ k : ℤ, (k : ℝ)*(2*Real.pi) = a) := by
  have hW : Tendsto (fun W : ℝ => κ*W) atTop atTop := tendsto_id.const_mul_atTop hκ
  have hreg : phaseWindowSum a 0 ≠ 0 := by simp [phaseWindowSum, sectorWindow]
  refine ⟨?_, GasFull.exterior_connected κ a a hV, ?_⟩
  · have H1 := (GasResponse.first_limits (κ*V) a a d 0 hreg).1.comp hW
    have H2 := (GasResponse.second_limits (κ*V) a a d 0 hreg).1.comp hW
    have H := (H2.sub (H1.pow 2)).div_const (V : ℂ)
    rw [GasResponse.connected_density κ a a hV] at H
    simpa [Function.comp_def] using H
  · rw [← Real.cos_eq_one_iff]
    constructor
    · intro h
      exact mul_left_cancel₀ (show 2*κ ≠ 0 by positivity) (by linarith)
    · intro h
      rw [h, mul_one]

/-- Both cutoff-root cases occur in the gas at unit activity: the factor of the
first denominator coefficient is one at equal angles, and it vanishes for some
interior angle. At that angle every neighborhood of zero contains a source for which the
normalized ratio has no finite exterior limit. -/
theorem gas_root_cases :
    GasRoot.rootFactor 1 (2*Real.pi/3) (2*Real.pi/3) = 1 ∧
    ∃ a : ℝ, GasRoot.rootFactor 1 a (2*Real.pi/3) = 0 ∧
      ¬ (∀ᶠ s : ℝ in 𝓝 0, ∃ L : ℂ, Tendsto (fun B =>
        GasSector.window 1 B (a+s) (2*Real.pi/3) 1 /
          GasSector.window 1 B a (2*Real.pi/3) 1) atTop (𝓝 L)) := by
  refine ⟨by simp [GasRoot.rootFactor], 2*Real.pi/3 + Real.arcsin (1/(4*√3)), ?_, ?_⟩
  all_goals
    have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
    have hz : GasRoot.rootFactor 1 (2*Real.pi/3 + Real.arcsin (1/(4*√3))) (2*Real.pi/3) = 0 := by
      rw [GasRoot.rootFactor, tan_root, add_sub_cancel_left, Real.sin_arcsin]
      · field_simp
        ring
      · have : (0 : ℝ) ≤ 1/(4*√3) := by positivity
        linarith
      · rw [div_le_one (by positivity)]
        linarith
  · exact hz
  · exact GasRootMoments.tuned_no_source_neighborhood one_pos _ _ 1 phase_root hz

/-- Both cutoff-root cases also occur for one Gaussian plaquette at β = 1. The
corresponding factor is one at equal angles. At the offset 2π²/√3 it vanishes, and for no
nonzero real source does the normalized ratio have a finite exterior limit. -/
theorem lattice_root_cases :
    Lattice.rootWeight 1 (2*Real.pi/3) (localPhaseCoupling 1 0) = 1 ∧
    ∀ s : ℝ, s ≠ 0 → ¬ ∃ L, Tendsto (fun m => LatticeLocal.source 1 m 1 1
      (2*Real.pi/3 + 2*Real.pi^2/√3) (2*Real.pi/3) s) atTop (𝓝 L) := by
  constructor
  · rw [Lattice.rootWeight_phase]
    norm_num
  · intro s hs
    refine LatticeLocal.tuned_source_no_limit le_rfl one_pos dirichlet_root _ ?_ hs
    rw [Lattice.rootWeight_phase, tan_root, add_sub_cancel_left]
    have h3 : √3 ≠ 0 := by positivity
    have : (1 : ℝ) - ((1 : ℕ) : ℝ) * (2*Real.pi^2/√3) / (2*Real.pi^2*1) * √3 = 0 := by
      have := Real.pi_ne_zero
      push_cast
      field_simp
      ring
    rw [this, Complex.ofReal_zero]

/-- For n ≥ 1 and β > 0, the connected second moment of the total charge density at
the exterior angle π has a nonzero limit for every interior angle. -/
theorem crossing_connected_ne {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β) (a : ℝ) :
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun m =>
      deriv (deriv (Lattice.tiltedTotalSource n m β a Real.pi)) 0 -
        (deriv (Lattice.tiltedTotalSource n m β a Real.pi) 0)^2) atTop (𝓝 L) := by
  refine ⟨_, ?_, (Lattice.tilted_global_crossing hn hb a).2.2⟩
  have hu := pow_pos (villainMode_pos hb 0 a) n
  have hv := pow_pos (villainMode_pos hb 1 a) n
  have hs : (villainMode β 0 a : ℂ)^n + (villainMode β 1 a : ℂ)^n ≠ 0 := by
    exact_mod_cast (add_pos hu hv).ne'
  have hu' : (villainMode β 0 a : ℂ)^n ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (villainMode β 1 a : ℂ)^n ≠ 0 := by exact_mod_cast hv.ne'
  have hb' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have key (b u v : ℂ) (h : u+v ≠ 0) : b^2 - (b*(u-v)/(u+v))^2 = b^2*(4*u*v)/(u+v)^2 := by
    field_simp
    ring
  rw [key _ _ _ hs]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 (div_ne_zero Complex.I_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) hp) hb'))) (mul_ne_zero (mul_ne_zero (by norm_num) hu') hv'))
    (pow_ne_zero 2 hs)

/-- The cube [0,2]⁴. -/
def cube : Set Spacetime := Set.Icc 0 (fun _ => 2)

/-- The correlator with constant value one. -/
def unitCorrelator : Spacetime → Spacetime → ℂ := fun _ _ => 1

lemma cube_volume : volume cube = 16 := by
  simp only [cube, Real.volume_Icc_pi]
  norm_num

lemma cube_measurable : MeasurableSet cube := measurableSet_Icc

lemma cube_pos : 0 < volume cube := by rw [cube_volume]; norm_num

lemma cube_finite : volume cube ≠ ⊤ := by rw [cube_volume]; norm_num

lemma cube_real : (volume : Measure Spacetime).real cube = 16 := by
  simp [Measure.real, cube_volume]

lemma cube_const (c : ℂ) : IntegrableOn (fun _ : Spacetime => c) cube :=
  integrableOn_const cube_finite

lemma unit_inner (x : Spacetime) : ∫ y in cube, unitCorrelator x y = 16 := by
  simp [unitCorrelator, cube_real]

lemma unit_outer : IntegrableOn (fun x => ∫ y in cube, unitCorrelator x y) cube := by
  simp only [unit_inner]
  exact cube_const 16

/-- For the constant correlator one on the cube [0,2]⁴ both four-dimensional
definitions give 16/(16π²)². The global normalization divides out one volume. -/
theorem constant_correlator :
    localSusceptibility cube unitCorrelator (cube_const 1) =
      16/((16 : ℂ)*(Real.pi : ℂ)^2)^2 ∧
    globalSusceptibility cube cube_measurable cube_pos cube_finite unitCorrelator
      (fun _ _ => cube_const 1) unit_outer = 16/((16 : ℂ)*(Real.pi : ℂ)^2)^2 := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · simp [localSusceptibility, unitCorrelator, cube_real]
  · simp only [globalSusceptibility, unit_inner, setIntegral_const, cube_real, cube_volume]
    norm_num
    field_simp
    norm_num

end

end LeanHEP.Topics.StrongCP.Audits.R001_185
