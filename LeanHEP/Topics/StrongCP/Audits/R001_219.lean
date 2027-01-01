import LeanHEP.Topics.StrongCP.Extensions.T001_219

/-!
# Adversarial Review Witness for `R001-219` (`T001-219`)

Non-vacuity, denominator non-vanishing, precondition sharpness, and boundary/radius
checks for the four-dimensional SU(2) Wilson-clover strong-coupling response
formalized in `LeanHEP.Topics.StrongCP.Extensions.T001_219`.

All results below are `sorry`-free and use only standard Lean axioms.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_219
noncomputable section

open LeanHEP.Topics.StrongCP.Extensions.T001_192
open LeanHEP.Topics.StrongCP.Extensions.T001_219
open MeasureTheory MeasureTheory.Measure Filter Topology Metric
open scoped Quaternion

local instance : MeasurableSpace (Metric.sphere (0 : Quaternion ℝ) 1) := borel _
local instance : BorelSpace (Metric.sphere (0 : Quaternion ℝ) 1) := ⟨rfl⟩

/-! ## 1. Non-vacuity and non-degeneracy witness at nonzero coupling and angle -/

/-- At strictly positive coupling `β = cloverRadius / 2` and nonzero complex angle
`z = cloverRadius / 2`, the hypotheses of `clover_partition_ne_zero` and
`clover_bulk_response` hold simultaneously, giving nonvanishing finite-box
denominators at `(β, z)` for all boundary modes, box radii, and exterior
configurations, a holomorphic limit `F` on `Metric.ball 0 cloverRadius` shared
across all `w ∈ Metric.ball 0 cloverRadius` and arbitrary boundary mode and
exterior sequences, and convergence of `i * openConnected` to `deriv (fun t : ℝ => F t) 0`. -/
theorem cloverRadius_half_witness :
    let β : ℝ := cloverRadius / 2
    let z : ℂ := (cloverRadius / 2 : ℝ)
    0 < β ∧ |β| ≤ cloverRadius ∧ z ≠ 0 ∧ z ∈ Metric.ball (0 : ℂ) cloverRadius ∧
      (∀ (b : CubeBoundary) (n : ℕ) (e : CubeSite 4 → Spin),
        let T := (base β).angleTable cloverInsertion z
        (T.localSystem b n e).partition (T.activeLabels n) ≠ 0) ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 cloverRadius) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) cloverRadius, ∀ (mode : ℕ → CubeBoundary)
          (e : ℕ → CubeSite 4 → Spin),
          Tendsto (fun n => ((base β).angleTable cloverInsertion w).cubeExpectation (mode n) n (e n))
            atTop (𝓝 (F w))) ∧
        Tendsto (fun n => Complex.I * (base β).openConnected cloverInsertion n)
          atTop (𝓝 (deriv (fun t : ℝ => F t) 0)) := by
  have hpos : 0 < cloverRadius := cloverRadius_pos
  have hβ_pos : 0 < cloverRadius / 2 := half_pos hpos
  have hβ_le : |cloverRadius / 2| ≤ cloverRadius := by
    rw [abs_of_pos hβ_pos]
    linarith
  have hz_ne : ((cloverRadius / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hβ_pos
  have hz_ball : ((cloverRadius / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) cloverRadius := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ_pos]
    linarith
  have hz_le : ‖((cloverRadius / 2 : ℝ) : ℂ)‖ ≤ cloverRadius := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ_pos]
    linarith
  refine ⟨hβ_pos, hβ_le, hz_ne, hz_ball, ?_, clover_bulk_response hβ_le⟩
  intro b n e
  exact clover_partition_ne_zero hβ_le hz_le b n e

/-! ## 2. Unconditional denominator non-vanishing for `openConnected` -/

/-- The open-box base weight `(base β).openBaseWeight n a` equals the complex cast
of `Real.exp S` (where `S` is the open-box real Wilson sum), bounded below uniformly
by `Real.exp (-(((base β).activeLabels n).card * (|β| * 6)))`. -/
lemma openBaseWeight_re_pos (β : ℝ) (n : ℕ) (a : cubeSites 4 n → Spin) :
    let S : ℝ := ∑ u ∈ (base β).activeLabels n,
      (base β).openTerm n u (fun _ x => β * wilson x) a
    (base β).openBaseWeight n a = (Real.exp S : ℂ) ∧
      Real.exp (-(( (base β).activeLabels n).card * (|β| * 6))) ≤ Real.exp S := by
  intro S
  have hsum :
      (∑ u ∈ (base β).activeLabels n, (base β).openTerm n u (base β).formula a) = (S : ℂ) := by
    push_cast [S]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold CubeInteractionTable.openTerm
    split_ifs <;> simp [base]
  constructor
  · unfold CubeInteractionTable.openBaseWeight
    rw [hsum, Complex.ofReal_exp]
  · apply Real.exp_le_exp.mpr
    have hterm : ∀ u ∈ (base β).activeLabels n,
        -(|β| * 6) ≤ (base β).openTerm n u (fun _ x => β * wilson x) a := by
      intro u _
      unfold CubeInteractionTable.openTerm
      split_ifs with h
      · have hw : |β * wilson (fun i => a ⟨u.1 + (base β).offset u.2 i, mem_cubeSites.mpr (h i)⟩)| ≤
            |β| * 6 := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_wilson_le_six _) (abs_nonneg β)
        linarith [(abs_le.mp hw).1]
      · have : 0 ≤ |β| * 6 := mul_nonneg (abs_nonneg β) (by norm_num)
        linarith
    calc
      -(( (base β).activeLabels n).card * (|β| * 6))
          = ∑ _u ∈ (base β).activeLabels n, -(|β| * 6) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S := Finset.sum_le_sum hterm

/-- For every `β : ℝ` (not only `|β| ≤ cloverRadius`) and every box radius `n : ℕ`,
the squared denominator `(∫ W ∂μ)^2` appearing in `(base β).openConnected cloverInsertion n`
is strictly nonzero, ruling out Lean's `a / 0 = 0` fallback across all real couplings and radii. -/
theorem openBaseWeight_integral_sq_ne_zero (β : ℝ) (n : ℕ) :
    let μ := Measure.pi (fun _ : cubeSites 4 n => (base β).reference)
    (∫ a, (base β).openBaseWeight n a ∂μ) ^ 2 ≠ 0 := by
  intro μ
  have : IsProbabilityMeasure (base β).reference := (base β).probability
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let c : ℝ := Real.exp (-(((base β).activeLabels n).card * (|β| * 6)))
  have hc_pos : 0 < c := Real.exp_pos _
  let fR : (cubeSites 4 n → Spin) → ℝ := fun a =>
    Real.exp (∑ u ∈ (base β).activeLabels n,
      (base β).openTerm n u (fun _ x => β * wilson x) a)
  have hEq : (fun a => (base β).openBaseWeight n a) = fun a => (fR a : ℂ) := by
    funext a
    exact (openBaseWeight_re_pos β n a).1
  have hfR_le_upper : ∀ a, |fR a| ≤ Real.exp (((base β).activeLabels n).card * (|β| * 6)) := by
    intro a
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hterm : ∀ u ∈ (base β).activeLabels n,
        (base β).openTerm n u (fun _ x => β * wilson x) a ≤ |β| * 6 := by
      intro u _
      unfold CubeInteractionTable.openTerm
      split_ifs with h
      · have hw : |β * wilson (fun i => a ⟨u.1 + (base β).offset u.2 i, mem_cubeSites.mpr (h i)⟩)| ≤
            |β| * 6 := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_wilson_le_six _) (abs_nonneg β)
        exact (abs_le.mp hw).2
      · exact mul_nonneg (abs_nonneg β) (by norm_num)
    calc
      ∑ u ∈ (base β).activeLabels n, (base β).openTerm n u (fun _ x => β * wilson x) a
          ≤ ∑ _u ∈ (base β).activeLabels n, (|β| * 6) := Finset.sum_le_sum hterm
      _ = ((base β).activeLabels n).card * (|β| * 6) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hfR_meas : Measurable fR := by
    refine Real.continuous_exp.measurable.comp ?_
    refine Finset.measurable_sum _ fun u _ => ?_
    unfold CubeInteractionTable.openTerm
    split_ifs with h
    · exact measurable_const.mul (continuous_wilson.measurable.comp
        (measurable_pi_iff.mpr fun i => measurable_pi_apply _))
    · exact measurable_const
  have hfR_int : Integrable fR μ :=
    Integrable.of_bound hfR_meas.aestronglyMeasurable
      (Real.exp (((base β).activeLabels n).card * (|β| * 6)))
      (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hfR_le_upper a)
  have hlow : c ≤ ∫ a, fR a ∂μ := by
    have hconst : Integrable (fun _ : cubeSites 4 n → Spin => c) μ := integrable_const c
    have hle := integral_mono hconst hfR_int (fun a => (openBaseWeight_re_pos β n a).2)
    simpa [integral_const, measure_univ] using hle
  have hint_pos : 0 < ∫ a, fR a ∂μ := lt_of_lt_of_le hc_pos hlow
  have hcomplex : (∫ a, (base β).openBaseWeight n a ∂μ) = ((∫ a, fR a ∂μ : ℝ) : ℂ) := by
    rw [hEq]
    exact Complex.ofRealCLM.integral_comp_comm hfR_int
  rw [hcomplex]
  exact pow_ne_zero 2 (by exact_mod_cast ne_of_gt hint_pos)

/-! ## 3. Sharpness of `μ ≠ ν` in `clover_reverse`, `leaf_reverse`, and `facePair_swap` -/

/-- Inverse of `witnessLink` on the unit quaternion sphere (`-i`). -/
def negWitnessLink : sphere (0 : ℍ) 1 := witnessLink⁻¹

/-- Single-stencil witness with `U_0(+e_0) = -i`, `U_0(-e_0) = i`, and all other links `1`. -/
def diagWitness (s : Slot) (μ : Fin 4) : sphere (0 : ℍ) 1 :=
  if μ = 0 ∧ s = atAxis 0 2 then negWitnessLink
  else if μ = 0 ∧ s = atAxis 0 0 then witnessLink
  else 1

lemma diagWitness_leaves :
    leaf 0 0 0 diagWitness = 1 ∧
      leaf 0 0 1 diagWitness = witnessLink ∧
      leaf 0 0 2 diagWitness = 1 ∧
      leaf 0 0 3 diagWitness = witnessLink := by
  have hne20 : atAxis 0 2 ≠ atAxis 0 0 := by decide
  have hne01 : origin ≠ atAxis 0 2 := by decide
  have hne02 : origin ≠ atAxis 0 0 := by decide
  have hp1 : atPair 0 0 0 2 = atAxis 0 2 := by decide
  have hp2 : atPair 0 0 0 0 = atAxis 0 0 := by decide
  have hp3 : atPair 0 2 0 0 = atAxis 0 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [leaf, edge, diagWitness, hne01, hne02, negWitnessLink]
  · simp [leaf, edge, diagWitness, hp1, hne01, hne02, hne20.symm, negWitnessLink]
  · simp [leaf, edge, diagWitness, hp2, hne20.symm]
  · simp [leaf, edge, diagWitness, hp3, hne01, hne02, hne20.symm]

/-- At `μ = ν = 0`, `atPair 0 0 0 2 ≠ atPair 0 2 0 0`,
`leaf 0 0 1 diagWitness ≠ (leaf 0 0 3 diagWitness)⁻¹`,
`clover 0 0 diagWitness = (1 / 2 : ℝ) • (witnessLink : ℍ)`, and
`clover 0 0 diagWitness ≠ -clover 0 0 diagWitness`, demonstrating that the
distinct-axis hypothesis `h : μ ≠ ν` in `facePair_swap`, `leaf_reverse`, and
`clover_reverse` is strictly necessary (whereas `faceScalar 0 0 u = 1` for all `u`). -/
theorem clover_diag_precondition_sharp :
    atPair 0 0 0 2 ≠ atPair 0 2 0 0 ∧
      leaf 0 0 1 diagWitness ≠ (leaf 0 0 3 diagWitness)⁻¹ ∧
      clover 0 0 diagWitness = (1 / 2 : ℝ) • (witnessLink : ℍ) ∧
      clover 0 0 diagWitness ≠ -clover 0 0 diagWitness ∧
      ∀ u : Slot → Spin, faceScalar 0 0 u = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := diagWitness_leaves
  have hclov : clover 0 0 diagWitness = (1 / 2 : ℝ) • (witnessLink : ℍ) := by
    unfold clover
    simp only [Fin.sum_univ_four, h0, h1, h2, h3]
    ext <;> norm_num [witnessLink]
  refine ⟨by decide, ?_, hclov, ?_, ?_⟩
  · rw [h1, h3]
    intro heq
    have him := congrArg (fun q : sphere (0 : ℍ) 1 => (q : ℍ).imI) heq
    have hinv : ((witnessLink⁻¹ : sphere (0 : ℍ) 1) : ℍ).imI = -(witnessLink : ℍ).imI := by
      have hi := imag_unit_inv witnessLink
      simpa using congrArg (fun q : ℍ => q.imI) hi
    rw [hinv] at him
    norm_num [witnessLink] at him
  · rw [hclov]
    intro heq
    have him := congrArg (fun q : ℍ => q.imI) heq
    norm_num [witnessLink] at him
  · intro u
    unfold faceScalar leaf
    simp

/-! ## 4. Boundary collapse at box radius `n = 0` -/

lemma not_all_slots_in_zero_box (x : CubeSite 4) :
    ¬ ∀ i : Slot, InCenteredCube 0 (x + offset i) := by
  intro h
  have h0 := (h (fun _ => 0) 0).1
  have h2 := (h (fun _ => 2) 0).2
  change -(0 : ℤ) ≤ x 0 + (0 - 1) at h0
  change x 0 + (2 - 1) ≤ (0 : ℤ) at h2
  omega

/-- At box radius `n = 0`, no radius-one stencil fits inside the single-site box `[-0, 0]^4`.
Consequently all open-boundary quantities (`openCharge`, `openObservable`, `openConnected`,
and `cubeExpectation .openBoundary`) vanish identically while `openBaseWeight 0 a = 1`. -/
theorem radius_zero_open_degeneracy (β : ℝ) (z : ℂ) (e : CubeSite 4 → Spin)
    (a : cubeSites 4 0 → Spin) :
    (base β).openCharge cloverInsertion 0 a = 0 ∧
      (base β).openBaseWeight 0 a = 1 ∧
      (base β).openObservable cloverInsertion 0 a = 0 ∧
      (base β).openConnected cloverInsertion 0 = 0 ∧
      ((base β).angleTable cloverInsertion z).cubeExpectation .openBoundary 0 e = 0 := by
  have hterm : ∀ {Y : Type} [Zero Y] (u : CubeSite 4 × Bool) (f : Bool → (Slot → Spin) → Y),
      (base β).openTerm 0 u f a = 0 := by
    intro Y _ u f
    unfold CubeInteractionTable.openTerm
    have hno : ¬ ∀ i : Slot, InCenteredCube 0 (u.1 + (base β).offset u.2 i) :=
      not_all_slots_in_zero_box u.1
    simp [hno]
  have hQ : (base β).openCharge cloverInsertion 0 a = 0 := by
    unfold CubeInteractionTable.openCharge
    exact Finset.sum_eq_zero fun u _ => hterm u _
  have hW : (base β).openBaseWeight 0 a = 1 := by
    unfold CubeInteractionTable.openBaseWeight
    have : (∑ u ∈ (base β).activeLabels 0, (base β).openTerm 0 u (base β).formula a) = 0 :=
      Finset.sum_eq_zero fun u _ => hterm u _
    rw [this, Complex.exp_zero]
  have hO : (base β).openObservable cloverInsertion 0 a = 0 := by
    unfold CubeInteractionTable.openObservable
    simp [hterm]
  have hConn : (base β).openConnected cloverInsertion 0 = 0 := by
    unfold CubeInteractionTable.openConnected
    have hO0 : ∀ a' : cubeSites 4 0 → Spin, (base β).openObservable cloverInsertion 0 a' = 0 := by
      intro a'
      unfold CubeInteractionTable.openObservable CubeInteractionTable.openTerm
      have hno : ¬ ∀ i : Slot, InCenteredCube 0 ((0 : CubeSite 4) + (base β).offset (base β).marker i) :=
        not_all_slots_in_zero_box 0
      rw [dite_eq_right hno]
      simp
    simp [hO0]
  have hExp : ((base β).angleTable cloverInsertion z).cubeExpectation .openBoundary 0 e = 0 := by
    unfold CubeInteractionTable.cubeExpectation markedExpectation
    have hobs : ∀ u,
        (((base β).angleTable cloverInsertion z).localSystem .openBoundary 0 e).eval
          (0, ((base β).angleTable cloverInsertion z).marker) u = 0 := by
      intro u
      unfold LocalProductSystem.eval CubeInteractionTable.localSystem cubeMayerFactor
      have hno : ¬ ∀ i : Slot, InCenteredCube 0 (0 + offset i) := not_all_slots_in_zero_box 0
      simp only [base, CubeInteractionTable.angleTable, hno, ↓reduceIte]
      exact ite_self 0
    simp only [hobs, zero_mul, integral_zero, zero_div]
  exact ⟨hQ, hW, hO, hConn, hExp⟩

/-! ## 5. Exact shift classification of `witnessField`: cancellation at `n ≥ 2` and non-integrality for all `n ≥ 1` -/

/-- The cancelling partner site `e_0 + e_2 = (1, 0, 1, 0)` of `witnessField`. -/
def partnerSite : CubeSite 4 := fun k => if k = 0 ∨ k = 2 then 1 else 0

lemma clover_of_all_leaves_one {μ ν : Fin 4} {u : Slot → Spin}
    (h : ∀ k : Fin 4, leaf μ ν k u = 1) : clover μ ν u = 0 := by
  unfold clover
  have hone : ((1 : sphere (0 : ℍ) 1) : ℍ).im = 0 := by ext <;> rfl
  simp only [Fin.sum_univ_four, h, Quaternion.im_smul, Quaternion.im_add, hone, add_zero, smul_zero]

lemma witnessField_dir_zero (y : CubeSite 4) : witnessField y 0 = 1 := by
  unfold witnessField witnessMark
  simp

lemma witnessField_dir_two (y : CubeSite 4) : witnessField y 2 = 1 := by
  unfold witnessField witnessMark
  simp

lemma clover_02_witnessField_shift (x : CubeSite 4) :
    clover 0 2 (fun s => witnessField (x + offset s)) = 0 := by
  apply clover_of_all_leaves_one
  intro k
  fin_cases k <;> simp [leaf, edge, witnessField_dir_zero, witnessField_dir_two]

lemma witnessField_dir_one_eq_one {y : CubeSite 4} (h : y 2 ≠ 0 ∨ y 3 ≠ 0) :
    witnessField y 1 = 1 := by
  unfold witnessField witnessMark
  have hne : y ≠ Function.update (fun _ : Fin 4 => (0 : ℤ)) 0 1 := by
    intro hy
    rcases h with h2 | h3
    · exact h2 (by simpa using congrFun hy 2)
    · exact h3 (by simpa using congrFun hy 3)
  simp [hne]

lemma witnessField_dir_one_eq_one_of_03 {y : CubeSite 4} (h : y 0 ≠ 1 ∨ y 3 ≠ 0) :
    witnessField y 1 = 1 := by
  unfold witnessField witnessMark
  have hne : y ≠ Function.update (fun _ : Fin 4 => (0 : ℤ)) 0 1 := by
    intro hy
    rcases h with h0 | h3
    · exact h0 (by simpa using congrFun hy 0)
    · exact h3 (by simpa using congrFun hy 3)
  simp [hne]

lemma witnessField_dir_three_eq_one {y : CubeSite 4} (h : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    witnessField y 3 = 1 := by
  unfold witnessField witnessMark
  have hne : y ≠ Function.update (fun _ : Fin 4 => (0 : ℤ)) 2 1 := by
    intro hy
    rcases h with h0 | h1
    · exact h0 (by simpa using congrFun hy 0)
    · exact h1 (by simpa using congrFun hy 1)
  simp [hne]

lemma witnessField_dir_three_eq_one_of_12 {y : CubeSite 4} (h : y 1 ≠ 0 ∨ y 2 ≠ 1) :
    witnessField y 3 = 1 := by
  unfold witnessField witnessMark
  have hne : y ≠ Function.update (fun _ : Fin 4 => (0 : ℤ)) 2 1 := by
    intro hy
    rcases h with h1 | h2
    · exact h1 (by simpa using congrFun hy 1)
    · exact h2 (by simpa using congrFun hy 2)
  simp [hne]

lemma clover_01_witnessField_shift_eq_zero {x : CubeSite 4} (h : x 2 ≠ 0 ∨ x 3 ≠ 0) :
    clover 0 1 (fun s => witnessField (x + offset s)) = 0 := by
  have h1 : ∀ s : Slot, offset s 2 = 0 → offset s 3 = 0 →
      witnessField (x + offset s) 1 = 1 := by
    intro s hs2 hs3
    apply witnessField_dir_one_eq_one
    rcases h with h2 | h3
    · left; simpa [hs2] using h2
    · right; simpa [hs3] using h3
  apply clover_of_all_leaves_one
  intro k
  fin_cases k <;>
    simp [leaf, edge, witnessField_dir_zero,
      h1 origin (by decide) (by decide),
      h1 (atAxis 0 2) (by decide) (by decide),
      h1 (atAxis 0 0) (by decide) (by decide),
      h1 (atAxis 1 0) (by decide) (by decide),
      h1 (atPair 0 0 1 0) (by decide) (by decide),
      h1 (atPair 0 2 1 0) (by decide) (by decide)]

lemma clover_23_witnessField_shift_eq_zero {x : CubeSite 4} (h : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    clover 2 3 (fun s => witnessField (x + offset s)) = 0 := by
  have h3 : ∀ s : Slot, offset s 0 = 0 → offset s 1 = 0 →
      witnessField (x + offset s) 3 = 1 := by
    intro s hs0 hs1
    apply witnessField_dir_three_eq_one
    rcases h with h0 | h1
    · left; simpa [hs0] using h0
    · right; simpa [hs1] using h1
  apply clover_of_all_leaves_one
  intro k
  fin_cases k <;>
    simp [leaf, edge, witnessField_dir_two,
      h3 origin (by decide) (by decide),
      h3 (atAxis 2 2) (by decide) (by decide),
      h3 (atAxis 2 0) (by decide) (by decide),
      h3 (atAxis 3 0) (by decide) (by decide),
      h3 (atPair 2 0 3 0) (by decide) (by decide),
      h3 (atPair 2 2 3 0) (by decide) (by decide)]

lemma clover_03_witnessField_shift_eq_zero {x : CubeSite 4} (h : x 1 ≠ 0 ∨ x 2 ≠ 1) :
    clover 0 3 (fun s => witnessField (x + offset s)) = 0 := by
  have h3 : ∀ s : Slot, offset s 1 = 0 → offset s 2 = 0 →
      witnessField (x + offset s) 3 = 1 := by
    intro s hs1 hs2
    apply witnessField_dir_three_eq_one_of_12
    rcases h with h1 | h2
    · left; simpa [hs1] using h1
    · right; simpa [hs2] using h2
  apply clover_of_all_leaves_one
  intro k
  fin_cases k <;>
    simp [leaf, edge, witnessField_dir_zero,
      h3 origin (by decide) (by decide),
      h3 (atAxis 0 2) (by decide) (by decide),
      h3 (atAxis 0 0) (by decide) (by decide),
      h3 (atAxis 3 0) (by decide) (by decide),
      h3 (atPair 0 0 3 0) (by decide) (by decide),
      h3 (atPair 0 2 3 0) (by decide) (by decide)]

lemma clover_12_witnessField_shift_eq_zero {x : CubeSite 4} (h : x 0 ≠ 1 ∨ x 3 ≠ 0) :
    clover 1 2 (fun s => witnessField (x + offset s)) = 0 := by
  have h1 : ∀ s : Slot, offset s 0 = 0 → offset s 3 = 0 →
      witnessField (x + offset s) 1 = 1 := by
    intro s hs0 hs3
    apply witnessField_dir_one_eq_one_of_03
    rcases h with h0 | h3
    · left; simpa [hs0] using h0
    · right; simpa [hs3] using h3
  apply clover_of_all_leaves_one
  intro k
  fin_cases k <;>
    simp [leaf, edge, witnessField_dir_two,
      h1 origin (by decide) (by decide),
      h1 (atAxis 2 2) (by decide) (by decide),
      h1 (atAxis 1 0) (by decide) (by decide),
      h1 (atAxis 2 0) (by decide) (by decide),
      h1 (atPair 1 0 2 2) (by decide) (by decide),
      h1 (atPair 1 0 2 0) (by decide) (by decide)]

def partnerLeafMark (μ ν k : Fin 4) : ℤ :=
  if (μ = 0 ∧ ν = 3 ∧ k = 1) then -1
  else if (μ = 1 ∧ ν = 2 ∧ k = 3) then 1
  else 0

lemma leaf_witness_partner (μ ν k : Fin 4) (h : μ < ν) :
    leaf μ ν k (fun s => witnessField (partnerSite + offset s)) =
      witnessLink ^ partnerLeafMark μ ν k := by
  fin_cases k <;> simp only [leaf, edge, witnessField, ← zpow_neg, ← zpow_add] <;>
    apply congrArg (fun z : ℤ => witnessLink ^ z) <;> revert μ ν <;> decide

lemma charge_witnessField_partner :
    charge (fun s => witnessField (partnerSite + offset s)) = -(1 / (32 * Real.pi ^ 2)) := by
  unfold charge pairing clover
  simp only [Fin.sum_univ_four]
  simp (disch := decide) only [leaf_witness_partner]
  simp only [partnerLeafMark, Fin.reduceEq, and_true, and_false, ↓reduceIte]
  have hinv : ((witnessLink ^ (-1 : ℤ) : sphere (0 : ℍ) 1) : ℍ) = ⟨0, -1, 0, 0⟩ := by
    rw [zpow_neg_one, Metric.unitSphere.coe_inv, Quaternion.inv_def,
      Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.mp witnessLink.property]
    ext <;> norm_num [witnessLink]
  have h3imI : (3 : ℍ).imI = 0 := by
    rw [show (3 : ℍ) = 1 + 1 + 1 by norm_num]
    simp
  rw [hinv]
  norm_num [witnessLink, Quaternion.re_mul, h3imI]
  ring

/-- Complete site-by-site classification of the local clover charge of `witnessField`:
`+1/(32 π²)` at `x = 0`, `-1/(32 π²)` at `x = partnerSite = (1, 0, 1, 0)`, and `0`
at every other site `x : CubeSite 4`. -/
theorem charge_witnessField_shift (x : CubeSite 4) :
    charge (fun s => witnessField (x + offset s)) =
      if x = 0 then 1 / (32 * Real.pi ^ 2)
      else if x = partnerSite then -(1 / (32 * Real.pi ^ 2))
      else 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [zero_add, ↓reduceIte]
    exact charge_witnessField
  · by_cases hxp : x = partnerSite
    · subst hxp
      simp only [hx0, ↓reduceIte]
      exact charge_witnessField_partner
    · simp only [hx0, hxp, ↓reduceIte]
      unfold charge pairing
      have hp0123 : (clover 0 1 (fun s => witnessField (x + offset s)) *
          clover 2 3 (fun s => witnessField (x + offset s))).re = 0 := by
        have hcoord : (x 0 ≠ 0 ∨ x 1 ≠ 0) ∨ (x 2 ≠ 0 ∨ x 3 ≠ 0) := by
          by_contra hc
          push Not at hc
          apply hx0
          funext j
          fin_cases j <;> simp [hc]
        rcases hcoord with h01 | h23
        · rw [clover_23_witnessField_shift_eq_zero h01, mul_zero]; rfl
        · rw [clover_01_witnessField_shift_eq_zero h23, zero_mul]; rfl
      have hp0213 : (clover 0 2 (fun s => witnessField (x + offset s)) *
          clover 1 3 (fun s => witnessField (x + offset s))).re = 0 := by
        rw [clover_02_witnessField_shift, zero_mul]; rfl
      have hp0312 : (clover 0 3 (fun s => witnessField (x + offset s)) *
          clover 1 2 (fun s => witnessField (x + offset s))).re = 0 := by
        have hcoord : (x 1 ≠ 0 ∨ x 2 ≠ 1) ∨ (x 0 ≠ 1 ∨ x 3 ≠ 0) := by
          by_contra hc
          push Not at hc
          apply hxp
          funext j
          fin_cases j <;> simp [partnerSite, hc]
        rcases hcoord with h12 | h03
        · rw [clover_03_witnessField_shift_eq_zero h12, zero_mul]; rfl
        · rw [clover_12_witnessField_shift_eq_zero h03, mul_zero]; rfl
      rw [hp0123, hp0213, hp0312]
      ring

/-- Directly restricting `T001_219.witnessField` to any open cube of radius `n ≥ 2`
yields total open charge `0` (an integer!), because both `x = 0` (`+1/(32 π²)`) and
`x = partnerSite` (`-1/(32 π²)`) lie in the open interior and cancel exactly.
Thus `open_total_noninteger`'s value `1/(32 π²)` relies on the `n = 1` open boundary
clipping `partnerSite`. -/
theorem witnessField_openCharge_zero_of_two_le (β : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    (base β).openCharge cloverInsertion n (fun x => witnessField x.1) = 0 := by
  unfold CubeInteractionTable.openCharge
  have hmem0 : ((0 : CubeSite 4), false) ∈ (base β).activeLabels n := by
    simp [CubeInteractionTable.activeLabels, base, mem_cubeSites, InCenteredCube]
  have hmemp : (partnerSite, false) ∈ (base β).activeLabels n := by
    rw [CubeInteractionTable.activeLabels, Finset.mem_filter, Finset.mem_product, mem_cubeSites]
    refine ⟨⟨?_, Finset.mem_univ _⟩, by simp [base]⟩
    intro j
    fin_cases j <;> simp [partnerSite] <;> omega
  have hne : ((0 : CubeSite 4), false) ≠ (partnerSite, false) := by
    intro h
    have h0 := congrFun (congrArg Prod.fst h) 0
    simp [partnerSite] at h0
  have hzero : ∀ u ∈ (base β).activeLabels n,
      u ≠ ((0 : CubeSite 4), false) → u ≠ (partnerSite, false) →
      (base β).openTerm n u cloverInsertion.value (fun x => witnessField x.1) = 0 := by
    intro ⟨x, k⟩ hk h0 hp
    rw [CubeInteractionTable.activeLabels, Finset.mem_filter] at hk
    have hk_false : k = false := by cases k <;> simp_all [base]
    subst hk_false
    have hx0 : x ≠ 0 := fun h => h0 (by simp [h])
    have hxp : x ≠ partnerSite := fun h => hp (by simp [h])
    unfold CubeInteractionTable.openTerm
    split_ifs with h
    · simpa [cloverInsertion, base, hx0, hxp] using charge_witnessField_shift x
    · rfl
  have hsum :
      ∑ u ∈ (base β).activeLabels n,
        (base β).openTerm n u cloverInsertion.value (fun x => witnessField x.1) =
      (base β).openTerm n ((0 : CubeSite 4), false) cloverInsertion.value (fun x => witnessField x.1) +
      (base β).openTerm n (partnerSite, false) cloverInsertion.value (fun x => witnessField x.1) := by
    rw [← Finset.sum_subset (s₁ := {((0 : CubeSite 4), false), (partnerSite, false)})]
    · rw [Finset.sum_pair hne]
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    · intro u hu hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hzero u hu hnot.1 hnot.2
  rw [hsum]
  have hin0 : ∀ i : Slot, InCenteredCube n ((0 : CubeSite 4) + (base β).offset false i) := by
    intro i j
    have h := hoff i j
    simp only [base, Pi.add_apply, Pi.zero_apply, zero_add] at h ⊢
    omega
  have hinp : ∀ i : Slot, InCenteredCube n (partnerSite + (base β).offset false i) := by
    intro i j
    fin_cases j
    · have h := hoff i 0; simp only [base, Pi.add_apply, partnerSite] at h ⊢; simp at h ⊢; omega
    · have h := hoff i 1; simp only [base, Pi.add_apply, partnerSite] at h ⊢; simp at h ⊢; omega
    · have h := hoff i 2; simp only [base, Pi.add_apply, partnerSite] at h ⊢; simp at h ⊢; omega
    · have h := hoff i 3; simp only [base, Pi.add_apply, partnerSite] at h ⊢; simp at h ⊢; omega
  unfold CubeInteractionTable.openTerm
  rw [dite_eq_left hin0, dite_eq_left hinp]
  have hc0 : cloverInsertion.value false
      (fun i => witnessField ((0 : CubeSite 4) + (base β).offset false i)) =
      1 / (32 * Real.pi ^ 2) := by
    simpa [cloverInsertion, base] using charge_witnessField
  have hcp : cloverInsertion.value false
      (fun i => witnessField (partnerSite + (base β).offset false i)) =
      -(1 / (32 * Real.pi ^ 2)) := by
    simpa [cloverInsertion, base] using charge_witnessField_partner
  rw [hc0, hcp]
  ring

/-- Corner anchor `(n - 1, 0, n - 1, 0)` used to realize non-integer open total charge
at every box radius `n ≥ 1`. -/
def cornerAnchor (n : ℕ) : CubeSite 4 :=
  fun k => if k = 0 ∨ k = 2 then (n : ℤ) - 1 else 0

/-- Extending `open_total_noninteger` from `n = 1` to every box radius `n ≥ 1`:
shifting `witnessField` to `cornerAnchor n = (n - 1, 0, n - 1, 0)` places the
`+1/(32 π²)` site inside the open interior while pushing its cancelling partner
`(n, 0, n, 0)` onto the boundary, yielding total open charge `1/(32 π²) ∉ ℤ` for
every `β : ℝ` and every `n ≥ 1`. -/
theorem open_total_noninteger_of_one_le (β : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ a : cubeSites 4 n → Spin,
      (base β).openCharge cloverInsertion n a = 1 / (32 * Real.pi ^ 2) ∧
      ∀ m : ℤ, (base β).openCharge cloverInsertion n a ≠ (m : ℝ) := by
  let c := cornerAnchor n
  let a : cubeSites 4 n → Spin := fun x => witnessField (x.1 - c)
  have hval : (base β).openCharge cloverInsertion n a = 1 / (32 * Real.pi ^ 2) := by
    unfold CubeInteractionTable.openCharge
    have hmemc : (c, false) ∈ (base β).activeLabels n := by
      rw [CubeInteractionTable.activeLabels, Finset.mem_filter, Finset.mem_product, mem_cubeSites]
      refine ⟨⟨?_, Finset.mem_univ _⟩, by simp [base]⟩
      intro j
      fin_cases j <;> simp [c, cornerAnchor] <;> omega
    rw [Finset.sum_eq_single (c, false)]
    · have hinc : ∀ i : Slot, InCenteredCube n (c + (base β).offset false i) := by
        intro i j
        fin_cases j
        · have h := hoff i 0; simp only [base, Pi.add_apply, c, cornerAnchor] at h ⊢; simp at h ⊢; omega
        · have h := hoff i 1; simp only [base, Pi.add_apply, c, cornerAnchor] at h ⊢; simp at h ⊢; omega
        · have h := hoff i 2; simp only [base, Pi.add_apply, c, cornerAnchor] at h ⊢; simp at h ⊢; omega
        · have h := hoff i 3; simp only [base, Pi.add_apply, c, cornerAnchor] at h ⊢; simp at h ⊢; omega
      unfold CubeInteractionTable.openTerm
      rw [dite_eq_left hinc]
      have hsub : (fun i : Slot => a ⟨c + (base β).offset false i, mem_cubeSites.mpr (hinc i)⟩) =
          fun i : Slot => witnessField (offset i) := by
        funext i
        simp [a, base]
      simpa [cloverInsertion, hsub] using charge_witnessField
    · rintro ⟨x, k⟩ hk hne
      rw [CubeInteractionTable.activeLabels, Finset.mem_filter] at hk
      have hk_false : k = false := by cases k <;> simp_all [base]
      subst hk_false
      have hxc : x ≠ c := fun h => hne (by simp [h])
      unfold CubeInteractionTable.openTerm
      split_ifs with h
      · have hnotp : x - c ≠ partnerSite := by
          intro hp
          have hx0 : x 0 = (n : ℤ) := by
            have h0 := congrFun hp 0
            simp only [Pi.sub_apply, c, cornerAnchor, partnerSite, true_or, ↓reduceIte] at h0
            omega
          have hhi := (h (fun _ => 2) 0).2
          simp only [base, Pi.add_apply, offset, Fin.val_two, hx0] at hhi
          omega
        have hnot0 : x - c ≠ 0 := sub_ne_zero.mpr hxc
        have hshift :
            (fun i : Slot => a ⟨x + (base β).offset false i, mem_cubeSites.mpr (h i)⟩) =
            fun i : Slot => witnessField ((x - c) + offset i) := by
          funext i
          apply congrArg witnessField
          funext j
          simp only [Pi.sub_apply, Pi.add_apply, base]
          ring
        simpa [cloverInsertion, hshift, hnot0, hnotp] using charge_witnessField_shift (x - c)
      · rfl
    · intro hnot
      exact (hnot hmemc).elim
  exact ⟨a, hval, fun m hm => charge_witnessField_ne_int m (charge_witnessField.trans (hval ▸ hm))⟩

end
end LeanHEP.Topics.StrongCP.Audits.R001_219
