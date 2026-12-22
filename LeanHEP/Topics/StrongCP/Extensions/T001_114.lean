import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_38
import Mathlib

/-!
# Phase characters and winding

Ai:2024vfa, torus.tex L526–531 and L546. A phase takes values in
the circle. We separate abstract group characters from continuous
ones and distinguish an orbit with a chosen basepoint from the full
configuration space. No gauge-group model is assumed.

@philip-soerensen-physics | GPT-6.3-Astra | Ultra
-/

open Matrix LeanHEP
open scoped ComplexConjugate
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_114

section PhaseCriterion
open scoped commutatorElement

/-- Embed the rational circle in the real circle by preserving its period. -/
def rationalPhaseMap : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ))
    (AddSubgroup.zmultiples (1 : ℝ)) (Rat.castHom ℝ).toAddMonoidHom (by
      intro q hq
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
      apply AddSubgroup.mem_zmultiples_iff.mpr
      exact ⟨n, by simp⟩)

theorem rationalPhaseMap_reflects_zero (x : AddCircle (1 : ℚ))
    (h : rationalPhaseMap x = 0) : x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ q =>
    change ((q : ℝ) : AddCircle (1 : ℝ)) = 0 at h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h
    refine (AddCircle.coe_eq_zero_iff _).mpr ⟨n, ?_⟩
    apply Rat.cast_injective (α := ℝ)
    simpa using hn

variable {G : Type*} [Group G]

theorem phase_commutator (χ : G →* Circle) (g h : G) : χ ⁅g, h⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

theorem phase_kills_derived (χ : G →* Circle) : commutator G ≤ χ.ker :=
  Subgroup.commutator_le.mpr fun g _ h _ => MonoidHom.mem_ker.mpr (phase_commutator χ g h)

/-- An abstract character of the abelianization with values in ℚ/ℤ gives
a phase character, with no topology on the group required. -/
def liftRationalPhase (c : CharacterModule (Additive (Group.Abelianization G))) :
    G →* Circle where
  toFun g := (rationalPhaseMap (c (Additive.ofMul (Group.Abelianization.of g)))).toCircle
  map_one' := by
    rw [map_one]
    change (rationalPhaseMap (c 0)).toCircle = 1
    rw [map_zero, map_zero, AddCircle.toCircle_zero]
  map_mul' x y := by
    rw [map_mul]
    change (rationalPhaseMap (c (Additive.ofMul (Group.Abelianization.of x) +
      Additive.ofMul (Group.Abelianization.of y)))).toCircle = _
    rw [map_add, map_add, AddCircle.toCircle_add]

/-- Every element outside the derived group is detected by a phase.
The separation argument on the abelian quotient uses the injectivity of ℚ/ℤ. -/
theorem phase_kernel_iff (g : G) :
    (∀ χ : G →* Circle, χ g = 1) ↔ g ∈ commutator G := by
  refine ⟨fun h => ?_, fun hg χ => MonoidHom.mem_ker.mp (phase_kills_derived χ hg)⟩
  rw [← Group.Abelianization.ker_of G, MonoidHom.mem_ker]
  change Additive.ofMul (Group.Abelianization.of g) = (0 : Additive (Group.Abelianization G))
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  apply rationalPhaseMap_reflects_zero
  apply AddCircle.injective_toCircle one_ne_zero
  rw [AddCircle.toCircle_zero]
  exact h (liftRationalPhase c)

theorem abstract_phase_iff_perfect (G : Type*) [Group G] :
    (∀ χ : G →* Circle, χ = 1) ↔ commutator G = ⊤ := by
  rw [Subgroup.eq_top_iff']
  constructor
  · intro h g
    exact (phase_kernel_iff g).mp fun χ => by rw [h χ]; rfl
  · intro h χ
    exact MonoidHom.ext fun g => (phase_kernel_iff g).mpr (h g) χ

/-- For continuous characters, density of the derived subgroup suffices. -/
theorem continuous_phase_of_dense [TopologicalSpace G]
    (hd : Dense (commutator G : Set G)) (χ : G →* Circle) (hc : Continuous χ) :
    χ = 1 := by
  refine MonoidHom.ext fun g => ?_
  have h : (commutator G : Set G) ⊆ χ ⁻¹' ({1} : Set Circle) := fun _ hg =>
    MonoidHom.mem_ker.mp (phase_kills_derived χ hg)
  exact closure_minimal h (isClosed_singleton.preimage hc) (hd g)

end PhaseCriterion
section SUtwo

abbrev SUtwoGroup := specialUnitaryGroup (Fin 2) ℂ

theorem suRow (U : SUtwoGroup) :
    U.val 1 1 = conj (U.val 0 0) ∧ U.val 1 0 = -conj (U.val 0 1) ∧
    ‖U.val 0 0‖ ^ 2 + ‖U.val 0 1‖ ^ 2 = 1 := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.mp U.property
  have ha : star U.val = U.val.adjugate :=
    left_inv_eq_right_inv (mem_unitaryGroup_iff'.mp hu) (by rw [mul_adjugate, hd, one_smul])
  rw [Matrix.star_eq_conjTranspose, adjugate_fin_two] at ha
  have h₀ := congrArg (fun M => M 0 0) ha
  have h₁ := congrArg (fun M => M 1 0) ha
  have h₂ := congrArg (fun M => M 0 0) (mem_unitaryGroup_iff.mp hu)
  simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] at h₀ h₁ h₂
  exact ⟨h₀.symm, by rw [h₁, neg_neg], by exact_mod_cast h₂⟩

theorem suRow_ext {U V : SUtwoGroup} (ha : U.val 0 0 = V.val 0 0)
    (hb : U.val 0 1 = V.val 0 1) : U = V := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ha, hb, (suRow U).1, (suRow V).1, (suRow U).2.1, (suRow V).2.1]

def suPair (a b : ℂ) (h : a * conj a + b * conj b = 1) : SUtwoGroup :=
  ⟨!![a, b; -conj b, conj a], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
    have hd : (!![a, b; -conj b, conj a]).det = 1 := by simpa [det_fin_two] using h
    refine ⟨?_, hd⟩
    have hs : star !![a, b; -conj b, conj a] = (!![a, b; -conj b, conj a]).adjugate := by
      rw [Matrix.star_eq_conjTranspose, adjugate_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hs, adjugate_mul, hd, one_smul]⟩

def suD (t : ℝ) : SUtwoGroup :=
  suPair (Complex.exp (t * Complex.I)) 0 (by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I])

def suR (t : ℝ) : SUtwoGroup :=
  suPair (Real.cos t) (Real.sin t) (by
    simp only [Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      add_comm (Real.cos t ^ 2), Real.sin_sq_add_cos_sq, Complex.ofReal_one])

theorem suD_add (s t : ℝ) : suD (s+t) = suD s * suD t := by
  apply suRow_ext <;>
    simp [suD, suPair, add_mul, Complex.exp_add]

theorem suR_add (s t : ℝ) : suR (s+t) = suR s * suR t := by
  apply suRow_ext <;>
    simp [suR, suPair, Real.cos_add, Real.sin_add, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

theorem suD_sandwich (t : ℝ) :
    suD t * suR (Real.pi / 2) * suD t = suR (Real.pi / 2) := by
  apply suRow_ext <;>
    simp [suR, suD, suPair, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem suR_sandwich (t : ℝ) :
    suR t * suD (Real.pi / 2) * suR t = suD (Real.pi / 2) := by
  have h : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  apply suRow_ext <;>
    simp [suR, suD, suPair, Complex.exp_pi_div_two_mul_I, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination Complex.I * h
  · ring

theorem suCharacter_path (χ : SUtwoGroup →* Circle) (X : ℝ → SUtwoGroup) (J : SUtwoGroup)
    (add : ∀ s t, X (s+t) = X s * X t) (hs : ∀ t, X t * J * X t = J) (t : ℝ) :
    χ (X t) = 1 := by
  have hh := congrArg χ (hs (t/2))
  rw [map_mul, map_mul, mul_right_comm] at hh
  rw [← add_halves t, add, map_mul]
  exact mul_right_cancel (hh.trans (one_mul _).symm)

theorem suEuler (U : SUtwoGroup) :
    ∃ r s t : ℝ, U = suD r * suR s * suD t := by
  let a := U.val 0 0
  let b := U.val 0 1
  let r := (a.arg + b.arg) / 2
  let s := Real.arccos ‖a‖
  let t := (a.arg - b.arg) / 2
  have hn : ‖a‖^2 + ‖b‖^2 = 1 := (suRow U).2.2
  have hc : Real.cos s = ‖a‖ :=
    Real.cos_arccos (by linarith [norm_nonneg a]) (by nlinarith [sq_nonneg ‖b‖])
  have hs : Real.sin s = ‖b‖ := by
    rw [show s = Real.arccos ‖a‖ from rfl, Real.sin_arccos,
      show 1 - ‖a‖^2 = ‖b‖^2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  have he : Complex.exp (↑r * Complex.I) * Complex.exp (↑t * Complex.I) =
      Complex.exp (↑a.arg * Complex.I) := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, show r+t = a.arg by unfold r t; ring]
  have hf : Complex.exp (↑r * Complex.I) * conj (Complex.exp (↑t * Complex.I)) =
      Complex.exp (↑b.arg * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, mul_neg, ← sub_eq_add_neg, ← sub_mul, ← Complex.ofReal_sub,
      show r-t = b.arg by unfold r t; ring]
  refine ⟨r,s,t,suRow_ext ?_ ?_⟩
  · simp [suD, suR, suPair, hc, hs, -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [mul_comm _ (‖a‖ : ℂ), mul_assoc, he, Complex.norm_mul_exp_arg_mul_I]
  · simp [suD, suR, suPair, hc, hs, -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [mul_comm _ (‖b‖ : ℂ), mul_assoc, hf, Complex.norm_mul_exp_arg_mul_I]

/-- Every phase character of SU(2) is trivial, without a continuity hypothesis. -/
theorem suTwo_trivial (χ : specialUnitaryGroup (Fin 2) ℂ →* Circle) : χ = 1 := by
  ext U
  obtain ⟨r,s,t,rfl⟩ := suEuler U
  simp [suCharacter_path χ suD _ suD_add suD_sandwich,
    suCharacter_path χ suR _ suR_add suR_sandwich]

end SUtwo
section Counterexamples

/-- The sign homomorphism, embedded into the circle. -/
def s3Phase : Equiv.Perm (Fin 3) →* Circle where
  toFun σ := ⟨((Equiv.Perm.sign σ : ℤ) : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]⟩
  map_one' := by
    apply Circle.ext
    change ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℤ) : ℂ) = 1
    simp
  map_mul' σ τ := by
    apply Circle.ext
    change ((Equiv.Perm.sign (σ * τ) : ℤ) : ℂ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)
    simp

theorem s3Phase_swap (i j : Fin 3) (h : i ≠ j) :
    s3Phase (Equiv.swap i j) = -1 := by
  apply Circle.ext
  change ((Equiv.Perm.sign (Equiv.swap i j) : ℤ) : ℂ) = -1
  simp [Equiv.Perm.sign_swap h]

theorem s3_counterexample :
    ∃ σ τ : Equiv.Perm (Fin 3), σ * τ ≠ τ * σ ∧ s3Phase σ ≠ 1 ∧ s3Phase τ ≠ 1 := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide, ?_, ?_⟩
  · rw [s3Phase_swap _ _ (by decide)]
    exact Circle.neg_ne_self _
  · rw [s3Phase_swap _ _ (by decide)]
    exact Circle.neg_ne_self _

theorem s3Phase_continuous :
    letI : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    Continuous s3Phase := by
  let : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  let : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  exact continuous_of_discreteTopology

/-- The determinant takes values in the unit circle on U(2). -/
def detPhase : Matrix.unitaryGroup (Fin 2) ℂ →* Circle where
  toFun A := ⟨A.val.det, by
    apply mem_sphere_zero_iff_norm.mpr
    have hu := congrArg (fun z : ℂ => ‖z‖) (det_of_mem_unitary A.property).1
    rw [norm_mul, norm_star, norm_one] at hu
    nlinarith [norm_nonneg A.val.det]⟩
  map_one' := Circle.ext (Matrix.det_one : (1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
  map_mul' A B := Circle.ext (Matrix.det_mul A.val B.val)

theorem detPhase_continuous : Continuous detPhase := by
  exact (continuous_subtypeVal.matrix_det).subtype_mk _

def phaseDiagonal (z : Circle) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![(z : ℂ), 0; 0, 1], by
    have h : (z : ℂ) * star (z : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    rw [Complex.star_def] at h
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, h]⟩

theorem detPhase_diagonal (z : Circle) : detPhase (phaseDiagonal z) = z := by
  apply Circle.ext
  change (!![(z : ℂ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = (z : ℂ)
  simp [Matrix.det_fin_two]

theorem detPhase_surjective : Function.Surjective detPhase :=
  fun z => ⟨phaseDiagonal z, detPhase_diagonal z⟩

def flipUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem u2_counterexample :
    ∃ A B : Matrix.unitaryGroup (Fin 2) ℂ, A * B ≠ B * A ∧ detPhase A ≠ 1 ∧ detPhase B ≠ 1 := by
  refine ⟨phaseDiagonal (-1), flipUnitary, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun A : Matrix.unitaryGroup (Fin 2) ℂ => A.val 0 1) h
    norm_num [phaseDiagonal, flipUnitary, Matrix.mul_apply, Fin.sum_univ_two] at he
  · rw [detPhase_diagonal]
    exact Circle.neg_ne_self _
  · have hb : detPhase flipUnitary = -1 := by
      apply Circle.ext
      change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).det = -1
      simp [Matrix.det_fin_two]
    rw [hb]
    exact Circle.neg_ne_self _

theorem phaseDiagonal_continuous : Continuous phaseDiagonal := by
  have hc : Continuous (fun z : Circle => (!![(z : ℂ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)) := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      first | exact continuous_const | exact continuous_subtypeVal
  exact hc.subtype_mk _

theorem phaseDiagonal_one : phaseDiagonal 1 = 1 := by
  apply Subtype.ext
  change (!![((1 : Circle) : ℂ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem phaseDiagonal_component (z : Circle) : phaseDiagonal z ∈ connectedComponent 1 :=
  (isPreconnected_range phaseDiagonal_continuous).subset_connectedComponent
    ⟨1, phaseDiagonal_one⟩ ⟨z, rfl⟩

theorem detPhase_identity_component :
    ∀ z : Circle, ∃ A : Matrix.unitaryGroup (Fin 2) ℂ,
      A ∈ connectedComponent 1 ∧ detPhase A = z :=
  fun z => ⟨phaseDiagonal z, phaseDiagonal_component z, detPhase_diagonal z⟩

def framePath (t : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![(Real.cos t : ℂ), (Real.sin t : ℂ); -(Real.sin t : ℂ), (Real.cos t : ℂ)], by
    have h : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq t
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Matrix.star_eq_conjTranspose,
        Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h
    · ring
    · ring
    · linear_combination h⟩

theorem framePath_component (t : ℝ) : framePath t ∈ connectedComponent 1 := by
  have hc : Continuous framePath := by
    have hc' : Continuous (fun t : ℝ =>
        (!![(Real.cos t : ℂ), (Real.sin t : ℂ); -(Real.sin t : ℂ), (Real.cos t : ℂ)] :
          Matrix (Fin 2) (Fin 2) ℂ)) := by
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    exact hc'.subtype_mk _
  have h1 : (1 : Matrix.unitaryGroup (Fin 2) ℂ) ∈ Set.range framePath := by
    refine ⟨0, Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [framePath]
  exact (isPreconnected_range hc).subset_connectedComponent h1 ⟨t, rfl⟩

theorem u2_component_counterexample :
    ∃ A B : Matrix.unitaryGroup (Fin 2) ℂ, A ∈ connectedComponent 1 ∧ B ∈ connectedComponent 1 ∧
      A * B ≠ B * A ∧ detPhase A ≠ 1 := by
  refine ⟨phaseDiagonal (-1), framePath (Real.pi / 2), phaseDiagonal_component _,
    framePath_component _, ?_, ?_⟩
  · intro h
    have he := congrArg (fun A : Matrix.unitaryGroup (Fin 2) ℂ => A.val 0 1) h
    norm_num [phaseDiagonal, framePath, Matrix.mul_apply, Fin.sum_univ_two] at he
  · rw [detPhase_diagonal]
    exact Circle.neg_ne_self _

end Counterexamples

section Winding
variable {G X : Type*} [Group G]
  (n : G → ℤ) (hn : ∀ g h, n (g*h) = n g + n h)

include hn in
theorem winding_one : n 1 = 0 := by
  simpa using hn 1 1

include hn in
theorem winding_inv (g : G) : n g⁻¹ = -n g := by
  have hh := hn g⁻¹ g
  rw [inv_mul_cancel, winding_one n hn] at hh
  omega

include hn in
theorem winding_pow (g : G) (k : ℤ) : n (g^k) = k * n g := by
  have ha (m : ℕ) : n (g^m) = m * n g := by
    induction m with
    | zero => simp [winding_one n hn]
    | succ m ih => rw [pow_succ, hn, ih, Nat.cast_succ]; ring
  cases k with
  | ofNat m => simpa using ha m
  | negSucc m =>
    rw [zpow_negSucc, winding_inv n hn, ha, Int.negSucc_eq, neg_mul, Nat.cast_succ]

def windingPhase (n : G → ℤ) (hn : ∀ g h, n (g*h) = n g + n h) (z : Circle) : G →* Circle where
  toFun g := z ^ n g
  map_one' := by rw [winding_one n hn, zpow_zero]
  map_mul' g h := by rw [hn, _root_.zpow_add]

theorem winding_kernel (z : Circle) (g : G) (h : n g = 0) :
    windingPhase n hn z g = 1 := by
  change z ^ n g = 1
  rw [h, zpow_zero]

theorem factor_iff (hs : Function.Surjective n) (χ : G →* Circle) :
    (∃ z, χ = windingPhase n hn z) ↔ ∀ g, n g = 0 → χ g = 1 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact winding_kernel n hn z
  · intro h
    obtain ⟨u, hu⟩ := hs 1
    refine ⟨χ u, ?_⟩
    ext1 g
    have hh := h (g * (u ^ n g)⁻¹) (by rw [hn, winding_inv n hn, winding_pow n hn, hu]; ring)
    rw [map_mul, map_inv, map_zpow, mul_inv_eq_one] at hh
    exact hh

theorem winding_unique (hs : Function.Surjective n) (z w : Circle) :
    windingPhase n hn z = windingPhase n hn w ↔ z = w := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  obtain ⟨u, hu⟩ := hs 1
  have he : z ^ n u = w ^ n u := DFunLike.congr_fun h u
  simpa [hu] using he

theorem bloch_factor (z : Circle) (g : G) :
    (windingPhase n hn z g : ℂ) =
      Complex.exp (Complex.I * (n g : ℂ) * (z : ℂ).arg) := by
  change ((z ^ n g : Circle) : ℂ) = _
  rw [Circle.coe_zpow, show Complex.I * (n g : ℂ) * (z : ℂ).arg =
    (n g : ℂ) * ((z : ℂ).arg * Complex.I) by ring, Complex.exp_intCast_mul,
    ← Circle.coe_exp, Circle.exp_arg]

variable [MulAction G X]

theorem shift_additive (W : X → ℝ) (hw : ∀ (g : G) x, W (g • x) = W x + n g) (x : X) (g h : G) :
    n (g*h) = n g + n h := by
  have ht := hw (g*h) x
  rw [mul_smul, hw, hw] at ht
  exact_mod_cast (show (n (g*h) : ℝ) = (n g : ℝ) + n h by linarith)

/-- The rephasing in T001-38 works simultaneously on all components
with the specified shift law. -/
theorem orbit_bloch (W : X → ℝ) (hw : ∀ (g : G) x, W (g • x) = W x + n g)
    (θ : ℝ) (Ψ : X → ℂ) :
    (∀ (g : G) x, Ψ (g • x) = Complex.exp (Complex.I * (n g : ℂ) * θ) * Ψ x) ↔
      ∀ (g : G) x, Complex.exp (-(Complex.I * θ * W (g • x))) * Ψ (g • x) =
        Complex.exp (-(Complex.I * θ * W x)) * Ψ x := by
  have hc (g : G) (x : X) :
      Complex.exp (-(Complex.I * θ * W (g • x))) *
        Complex.exp (Complex.I * (n g : ℂ) * θ) = Complex.exp (-(Complex.I * θ * W x)) := by
    rw [← Complex.exp_add, hw]
    push_cast
    congr 1
    ring
  constructor
  · intro h g x
    rw [h, ← mul_assoc, hc]
  · intro h g x
    apply mul_left_cancel₀ (Complex.exp_ne_zero (-(Complex.I * θ * W (g • x))))
    rw [h, ← mul_assoc, hc]

/-- Multiplicativity at a fixed basepoint gives a character. -/
def orbitPhase (F : X → Circle) (x : X)
    (h : ∀ g k : G, F ((g*k) • x) = F (g • x) * F (k • x)) : G →* Circle where
  toFun g := F (g • x)
  map_one' := by
    have he := h 1 1
    rw [one_mul] at he
    exact (mul_left_cancel (show F ((1:G) • x) * F ((1:G) • x) = F ((1:G) • x) * 1 by
      rw [mul_one, ← he]))
  map_mul' := h

theorem orbit_trivial (hG : commutator G = ⊤) (F : X → Circle) (x : X)
    (h : ∀ g k : G, F ((g*k) • x) = F (g • x) * F (k • x)) (g : G) :
    F (g • x) = 1 :=
  DFunLike.congr_fun ((abstract_phase_iff_perfect G).mpr hG (orbitPhase F x h)) g

theorem orbit_stabilizer (F : X → Circle) (x : X)
    (h : ∀ g k : G, F ((g*k) • x) = F (g • x) * F (k • x))
    (g : G) (hg : g • x = x) : F (g • x) = 1 := by
  have he : F ((1:G) • x) = 1 := map_one (orbitPhase F x h)
  rw [hg, ← one_smul G x]
  exact he

end Winding

def abstract_phase_iff_perfect_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_114.abstract_phase_iff_perfect"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 526
    lineEnd := 531
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def continuous_phase_of_dense_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_114.continuous_phase_of_dense"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 526
    lineEnd := 531
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def suTwo_trivial_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_114.suTwo_trivial"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 526
    lineEnd := 531
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def s3_counterexample_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_114.s3_counterexample"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 526
    lineEnd := 531
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def u2_counterexample_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_114.u2_counterexample"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 526
    lineEnd := 531
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def orbit_trivial_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_114.orbit_trivial"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 526
    lineEnd := 531
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def u2_component_counterexample_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_114.u2_component_counterexample"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 546
    lineEnd := 546
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def factor_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_114.factor_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 546
    lineEnd := 546
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def bloch_factor_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_114.bloch_factor"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 546
    lineEnd := 546
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def orbit_bloch_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_114.orbit_bloch"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 546
    lineEnd := 546
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩
end LeanHEP.Topics.StrongCP.Extensions.T001_114
