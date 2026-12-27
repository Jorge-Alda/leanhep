import LeanHEP.Topics.StrongCP.Extensions.T001_177
import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Witnesses for the Bloch-angle selection rule on the one-band lattice

R001-177, Ai:2020ptm, CPlimits.tex L2096–2116 (CLAIM-06).
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_177

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace lp ComplexConjugate
open AngleObservables BlochBoundary.Extensions BlochBoundary.SobolevAndFloquet

noncomputable section

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

local notation "Θ" => AddCircle (2 * π)
local notation "μ" => (AddCircle.haarAddCircle : Measure Θ)

/-- The rotation by angle t, transported to the position lattice. -/
def rotation (t : ℝ) : Lattice →L[ℂ] Lattice :=
  floquet.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((Rotation.evolution t).toLinearIsometry.toContinuousLinearMap.comp
      floquet.toLinearIsometry.toContinuousLinearMap)

theorem rotation_pi : rotation π = halfTurnLattice := rfl

lemma floquet_rotation (t : ℝ) (x : Lattice) :
    floquet (rotation t x) = Rotation.evolution t (floquet x) := by
  simp [rotation]

/-- Rotation by t and translation by k sites commute up to the phase exp(ikt). -/
theorem rotation_shift (t : ℝ) (k : ℤ) (x : Lattice) :
    rotation t (shiftL2 k x) = fourier k (t : Θ) • shiftL2 k (rotation t x) := by
  apply floquet.injective
  rw [floquet_rotation, map_smul, floquet_shiftL2, floquet_shiftL2, floquet_rotation]
  apply Lp.ext
  have hshift := (measurePreserving_add_right μ (t : Θ)).quasiMeasurePreserving.ae
    (mulAng_ae (fourier k) (floquet x))
  filter_upwards [Rotation.evolution_ae t (mulAng (fourier k) (floquet x)), hshift,
    Lp.coeFn_smul (fourier k (t : Θ)) (mulAng (fourier k) (Rotation.evolution t (floquet x))),
    mulAng_ae (fourier k) (Rotation.evolution t (floquet x)),
    Rotation.evolution_ae t (floquet x)] with θ h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, h4, h5, smul_eq_mul]
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  ring

/-- The rotation commutes with the period shift exactly at integer multiples of 2π. -/
theorem rotation_commutes_iff (t : ℝ) :
    CommutesWithPeriod (rotation t) ↔ ∃ n : ℤ, n • (2 * π) = t := by
  rw [← AddCircle.coe_eq_zero_iff]
  constructor
  · intro h
    let x : Lattice := lp.single 2 (0 : ℤ) 1
    have hx : x ≠ 0 := by
      intro h0
      have := congrArg (fun y : Lattice => y 0) h0
      simp [x] at this
    have hy : shiftL2 1 (rotation t x) ≠ 0 := by
      intro h0
      apply hx
      have h1 : rotation t x = 0 := (shiftL2 1).injective (by simpa using h0)
      apply floquet.injective
      apply (Rotation.evolution t).injective
      rw [← floquet_rotation, h1]
      simp
    have he := (rotation_shift t 1 x).symm.trans (h x)
    have hone : fourier 1 (t : Θ) = (1 : ℂ) := by
      have : (fourier 1 (t : Θ) - 1 : ℂ) • shiftL2 1 (rotation t x) = 0 := by
        rw [sub_smul, he, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hy)
    apply AddCircle.injective_toCircle (T := 2 * π) (by positivity)
    apply Circle.ext
    simpa [fourier_one] using hone
  · intro h x
    rw [rotation_shift, h]
    simp

/-- The half-turn commutes with the shift by two sites. Commutation with that shift
therefore does not imply the selection rule, by `selection_contrast`. -/
theorem halfTurn_commutes_double_shift (x : Lattice) :
    halfTurnLattice (shiftL2 2 x) = shiftL2 2 (halfTurnLattice x) := by
  rw [← rotation_pi, rotation_shift]
  have h : fourier 2 ((π : ℝ) : Θ) = (1 : ℂ) := by
    rw [fourier_apply, two_zsmul, Rotation.two_half_turns]
    simp
  rw [h, one_smul]

/-- The band about zero is the open arc of angular radius π/2. -/
theorem nearZero_eq_ball : Rotation.nearZero = Metric.ball (0 : Θ) (π / 2) := by
  ext x
  obtain ⟨r, hr, rfl⟩ : x ∈ ((↑) : ℝ → Θ) '' Ioc (-π) (-π + 2 * π) := by
    rw [AddCircle.coe_image_Ioc_eq]
    trivial
  have hp : |2 * π| / 2 = π := by rw [abs_of_pos two_pi_pos]; ring
  have hn (s : ℝ) (hs : |s| ≤ π) : ‖(s : Θ)‖ = |s| :=
    (AddCircle.norm_coe_eq_abs_iff (2 * π) (by positivity)).mpr (hs.trans_eq hp.symm)
  have hr1 := hr.1
  have hr2 := hr.2
  have h1 : ‖(r : Θ)‖ = |r| := hn r (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h2 : ‖(r : Θ) + (π : Θ)‖ = π - |r| := by
    rcases le_or_gt r 0 with h | h
    · rw [← AddCircle.coe_add, hn _ (abs_le.mpr ⟨by linarith, by linarith⟩),
        abs_of_nonneg (by linarith), abs_of_nonpos h]
      ring
    · have : (r : Θ) + (π : Θ) = ((r - π : ℝ) : Θ) := by
        rw [← AddCircle.coe_add, ← AddCircle.coe_add_period (2 * π) (r - π)]
        congr 1
        ring
      rw [this, hn _ (abs_le.mpr ⟨by linarith, by linarith⟩),
        abs_of_nonpos (by linarith), abs_of_pos h]
      ring
  change ‖(r : Θ)‖ < ‖(r : Θ) + (π : Θ)‖ ↔ _
  rw [mem_ball_zero_iff, h1, h2]
  constructor <;> intro h <;> linarith

/-- The band about zero has half of the total Haar mass. -/
theorem nearZero_mass : (μ).real Rotation.nearZero = 1 / 2 := by
  have hv : (volume : Measure Θ) (Metric.ball (0 : Θ) (π / 2)) = ENNReal.ofReal π := by
    rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall]
    congr 1
    rw [min_eq_right] <;> linarith [pi_pos]
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul] at hv
  have h := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal pi_pos.le] at h
  rw [nearZero_eq_ball, Measure.real]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero)
  linarith

/-- The indicator of a measurable band as a packet in Bloch angle. -/
def band (s : Set Θ) (hs : MeasurableSet s) : Angular :=
  indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)

lemma band_ae (s : Set Θ) (hs : MeasurableSet s) :
    band s hs =ᵐ[μ] s.indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn

/-- All matrix elements between packets in disjoint measurable bands vanish. -/
def DecouplesBands (A : Lattice →L[ℂ] Lattice) : Prop :=
  ∀ s t : Set Θ, MeasurableSet s → MeasurableSet t → Disjoint s t →
    ∀ x y : Lattice, (∀ᵐ θ ∂μ, θ ∉ s → floquet x θ = 0) →
      (∀ᵐ θ ∂μ, θ ∉ t → floquet y θ = 0) → ⟪x, A y⟫_ℂ = 0

/-- An operator without matrix elements between disjoint bands maps the indicator
of a band to a packet that vanishes outside the band. -/
lemma band_invariant {A : Lattice →L[ℂ] Lattice} (h : DecouplesBands A)
    (s : Set Θ) (hs : MeasurableSet s) :
    ∀ᵐ θ ∂μ, θ ∉ s → inAngle A (band s hs) θ = 0 := by
  let F := inAngle A (band s hs)
  let P : Angular := ((Lp.memLp F).indicator hs.compl.nullMeasurableSet).toLp _
  have hP : P =ᵐ[μ] sᶜ.indicator F := MemLp.coeFn_toLp _
  have h0 : ⟪P, F⟫_ℂ = 0 := by
    have h1 := h sᶜ s hs.compl hs disjoint_compl_left (floquet.symm P) (floquet.symm (band s hs))
      (by
        filter_upwards [hP] with θ hθ hmem
        rw [LinearIsometryEquiv.apply_symm_apply, hθ, indicator_of_notMem hmem])
      (by
        filter_upwards [band_ae s hs] with θ hθ hmem
        rw [LinearIsometryEquiv.apply_symm_apply, hθ, indicator_of_notMem hmem])
    rw [← floquet.inner_map_map, LinearIsometryEquiv.apply_symm_apply] at h1
    exact h1
  have hPP : ⟪P, P⟫_ℂ = 0 := by
    rw [← h0, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP] with θ hθ
    by_cases hmem : θ ∈ sᶜ
    · rw [hθ, indicator_of_mem hmem]
    · simp [hθ, indicator_of_notMem hmem]
  have hz : P =ᵐ[μ] fun _ => (0 : ℂ) := by
    rw [inner_self_eq_zero.mp hPP]
    exact Lp.coeFn_zero ℂ 2 μ
  filter_upwards [hP, hz] with θ h1 h2 hmem
  rw [h1, indicator_of_mem (show θ ∈ sᶜ from hmem)] at h2
  exact h2

/-- On the indicator of a band such an operator acts by multiplication by its symbol. -/
lemma symbol_on_band {A : Lattice →L[ℂ] Lattice} (h : DecouplesBands A)
    (s : Set Θ) (hs : MeasurableSet s) :
    inAngle A (band s hs) =ᵐ[μ] fun θ => symbol A θ * band s hs θ := by
  have hone : floquet (lp.single 2 (0 : ℤ) 1) = band s hs + band sᶜ hs.compl := by
    apply Lp.ext
    filter_upwards [single_mode 0, Lp.coeFn_add (band s hs) (band sᶜ hs.compl),
      band_ae s hs, band_ae sᶜ hs.compl] with θ h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hmem : θ ∈ s <;> simp [hmem]
  have hsymbol : symbol A = inAngle A (band s hs) + inAngle A (band sᶜ hs.compl) := by
    rw [← map_add, ← hone]
    simp [symbol, inAngle]
  filter_upwards [band_invariant h s hs, band_invariant h sᶜ hs.compl, band_ae s hs,
    Lp.coeFn_add (inAngle A (band s hs)) (inAngle A (band sᶜ hs.compl))] with θ h1 h2 h3 h4
  rw [hsymbol, h4, Pi.add_apply, h3]
  by_cases hmem : θ ∈ s
  · simp [hmem, h2 (by simpa using hmem)]
  · simp [hmem, h1 hmem]

/-- Commutation with the period shift is also necessary for the selection rule:
a bounded operator commutes with the shift exactly when all of its matrix elements
between disjoint measurable bands vanish. -/
theorem commutes_iff_selection (A : Lattice →L[ℂ] Lattice) :
    CommutesWithPeriod A ↔ DecouplesBands A := by
  constructor
  · intro h s t _ _ hst x y hx hy
    exact superselection_of_commutation {A} (by simpa using h) hst hx hy A rfl
  · intro h
    let M := (ContinuousLinearMap.mul ℂ ℂ).holderL μ 2 2 1
    let u : Angular := Lp.const 2 μ 1
    have hu : u =ᵐ[μ] fun _ => (1 : ℂ) := Lp.coeFn_const ..
    have hM (a b : Angular) : M a b =ᵐ[μ] fun θ => a θ * b θ :=
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder a b
    have key (f : Angular) : M u (inAngle A f) = M (symbol A) f := by
      induction f using Lp.induction (p := 2) ENNReal.ofNat_ne_top with
      | indicatorConst c hs hfin =>
        rename_i s
        have hc : (Lp.simpleFunc.indicatorConst 2 hs hfin.ne c : Angular) = c • band s hs := by
          rw [Lp.simpleFunc.coe_indicatorConst]
          apply Lp.ext
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hfin.ne) (c := c),
            Lp.coeFn_smul c (band s hs), band_ae s hs] with θ h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3]
          by_cases hmem : θ ∈ s <;> simp [hmem]
        rw [hc, map_smul, map_smul, map_smul]
        congr 1
        apply Lp.ext
        filter_upwards [hM u (inAngle A (band s hs)), hM (symbol A) (band s hs), hu,
          symbol_on_band h s hs] with θ h1 h2 h3 h4
        rw [h1, h2, h3, one_mul, h4]
      | add hf hg _ hf' hg' => rw [map_add, map_add, map_add, hf', hg']
      | isClosed =>
        exact isClosed_eq ((M u).continuous.comp (inAngle A).continuous) (M (symbol A)).continuous
    refine commutes_of_symbol (g := symbol A) fun x => ?_
    have hx : inAngle A (floquet x) = floquet (A x) := by simp [inAngle]
    filter_upwards [hM u (inAngle A (floquet x)), hM (symbol A) (floquet x), hu]
      with θ h1 h2 h3
    rw [key, h2, h3, one_mul, hx] at h1
    exact h1.symm

/-- Between the same two nonzero packets the shift by one site, which is not a multiple
of the identity, has matrix element zero, whereas the half-turn has matrix element 1/2. -/
theorem selection_contrast :
    let x := floquet.symm Rotation.oppositePacket
    let y := floquet.symm Rotation.initialPacket
    let S : Lattice →L[ℂ] Lattice := (shiftL2 1).toLinearIsometry.toContinuousLinearMap
    x ≠ 0 ∧ y ≠ 0 ∧ CommutesWithPeriod S ∧ (¬ ∃ c : ℂ, ∀ z, S z = c • z) ∧
      ⟪x, S y⟫_ℂ = 0 ∧ ⟪x, halfTurnLattice y⟫_ℂ = 1 / 2 := by
  intro x y S
  have hS : CommutesWithPeriod S := fun _ => rfl
  have hnorm : ‖Rotation.initialPacket‖ ^ 2 = 1 / 2 := by
    rw [Rotation.initialPacket, norm_indicatorConstLp (by norm_num) (by norm_num),
      nearZero_mass, norm_one, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hval : ⟪x, halfTurnLattice y⟫_ℂ = 1 / 2 := by
    have h1 : floquet (halfTurnLattice y) = Rotation.oppositePacket := by
      rw [← rotation_pi, floquet_rotation, LinearIsometryEquiv.apply_symm_apply,
        Rotation.evolution_pi_packet]
    rw [← floquet.inner_map_map, h1, LinearIsometryEquiv.apply_symm_apply,
      ← Rotation.evolution_pi_packet, (Rotation.evolution π).inner_map_map,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hnorm]
    norm_num
  have hy : y ≠ 0 := by
    intro h0
    apply Rotation.initialPacket_ne_zero
    rw [← floquet.apply_symm_apply Rotation.initialPacket]
    change floquet y = 0
    rw [h0, map_zero]
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hval
    norm_num at hval
  refine ⟨hx, hy, hS, ?_, ?_, hval⟩
  · rintro ⟨c, hc⟩
    have h1 := congrArg (fun z : Lattice => z 1) (hc (lp.single 2 (0 : ℤ) 1))
    change shiftL2 1 (lp.single 2 (0 : ℤ) 1) 1 = (c • lp.single 2 (0 : ℤ) (1 : ℂ) : Lattice) 1 at h1
    rw [shiftL2_single] at h1
    simp [lp.single_apply] at h1
  · exact superselection_of_commutation {S} (by simpa using hS) Rotation.disjoint_bands.symm
      (by simpa [x] using Rotation.oppositePacket_support)
      (by simpa [y] using Rotation.initialPacket_support) S rfl

end

end LeanHEP.Topics.StrongCP.Audits.R001_177
