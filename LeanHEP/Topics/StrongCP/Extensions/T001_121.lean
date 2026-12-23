import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_73
import LeanHEP.Topics.StrongCP.Extensions.T001_114
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

/-!
# Phase characters on matrix and mapping groups

Ai:2024vfa, arXiv:2403.00747v1, proposes a multiplicative law for the exponential
of a real functional along a fixed orbit (torus.tex L526–531, ASSUMP-10).
For the left action of permutation matrices on real 3×3 matrices, we take
φ(A) = (π/2)(1 − det A). The phase exp(iφ) gives the sign character on the
orbit of the identity matrix. For the transpositions (01) and (12), φ takes
the value π/2 on the difference of the two product configurations, giving phase i.

Fix n ≥ 2. Each element of SU(n) is one commutator. Every abstract circle
character of U(n) factors uniquely through the determinant, and continuity
selects the integer powers. Both groups are path connected (torus.tex L546,
LIMIT-04). We also consider the full pointwise function group with values
in SU(n), and a two-point domain with the product topology for U(n) and S₃.
Applications to field-theory gauge groups with boundary conditions or smoothness
constraints would require an explicit model of those groups.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_121

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

section ConfigurationDifferences

abbrev Permutation3 := Equiv.Perm (Fin 3)
abbrev Configuration3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Left multiplication by the matrix of the inverse permutation gives a left action. -/
def permutationRepresentation : Permutation3 →* Configuration3 := Matrix.permMatrixHom

def permutationAct (g : Permutation3) (A : Configuration3) : Configuration3 :=
  permutationRepresentation g * A

theorem permutationAct_one (A : Configuration3) : permutationAct 1 A = A := by
  simp [permutationAct]

theorem permutationAct_mul (g k : Permutation3) (A : Configuration3) :
    permutationAct (g * k) A = permutationAct g (permutationAct k A) := by
  simp [permutationAct, mul_assoc]

theorem permutationAct_identity (g : Permutation3) :
    permutationAct g 1 = permutationRepresentation g := by
  simp [permutationAct]

theorem permutationRepresentation_injective : Function.Injective permutationRepresentation := by
  intro g k h
  have hp : (g⁻¹).toPEquiv = (k⁻¹).toPEquiv := PEquiv.toMatrix_injective (α := ℝ) h
  apply inv_injective
  apply Equiv.ext
  intro i
  have he := congrArg (fun e : PEquiv (Fin 3) (Fin 3) => e i) hp
  simpa only [Equiv.toPEquiv_apply, Option.some.injEq] using he

/-- A real functional on all configurations. Its value at a permutation
matrix is zero or π according to its determinant. -/
def permutationAngle (A : Configuration3) : ℝ := Real.pi / 2 * (1 - A.det)

theorem permutationAngle_on_orbit (g : Permutation3) :
    Circle.exp (permutationAngle (permutationAct g 1)) = T001_114.s3Phase g := by
  rw [permutationAct_identity]
  have hd : (permutationRepresentation g).det = (Equiv.Perm.sign g : ℤ) := by
    change ((g⁻¹).permMatrix ℝ).det = _
    rw [Matrix.det_permutation, Equiv.Perm.sign_inv]
  apply Circle.ext
  change (Circle.exp (permutationAngle (permutationRepresentation g)) : ℂ) =
    ((Equiv.Perm.sign g : ℤ) : ℂ)
  rw [permutationAngle, hd]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
  · simp [h]
  · have hs : ((Equiv.Perm.sign g : ℤ) : ℝ) = -1 := by simp [h]
    rw [hs, show Real.pi / 2 * (1 - (-1 : ℝ)) = Real.pi by ring]
    simp [h, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem permutationAngle_orbit_mul (g k : Permutation3) :
    Circle.exp (permutationAngle (permutationAct (g*k) 1)) =
      Circle.exp (permutationAngle (permutationAct g 1)) *
        Circle.exp (permutationAngle (permutationAct k 1)) := by
  simp only [permutationAngle_on_orbit, map_mul]

/-- Every permutation fixes the constant-one vector, so the difference
of any two orbit matrices is singular. -/
theorem permutationDifference_det (g k : Permutation3) :
    (permutationAct g 1 - permutationAct k 1).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨(1 : Fin 3 → ℝ), one_ne_zero, ?_⟩
  rw [Matrix.sub_mulVec, permutationAct_identity, permutationAct_identity]
  change ((g⁻¹).permMatrix ℝ *ᵥ (1 : Fin 3 → ℝ)) -
    ((k⁻¹).permMatrix ℝ *ᵥ (1 : Fin 3 → ℝ)) = 0
  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  exact sub_self _

theorem permutationDifference_off_orbit (g k l : Permutation3) :
    permutationAct g 1 - permutationAct k 1 ≠ permutationAct l 1 := by
  intro h
  have he := congrArg Matrix.det h
  rw [permutationDifference_det, permutationAct_identity] at he
  change (0 : ℝ) = ((l⁻¹).permMatrix ℝ).det at he
  rw [Matrix.det_permutation] at he
  rcases Int.units_eq_one_or (Equiv.Perm.sign l⁻¹) with hs | hs <;> simp [hs] at he

theorem permutationAngle_difference (g k : Permutation3) :
    permutationAngle (permutationAct g 1 - permutationAct k 1) = Real.pi / 2 := by
  simp [permutationAngle, permutationDifference_det]

/-- The two product configurations differ, although their exponential phases agree.
The exponential of the real functional on their difference equals i. -/
theorem permutation_difference_counterexample :
    ∃ g k : Permutation3,
      g*k ≠ k*g ∧ permutationAct (g*k) 1 ≠ permutationAct (k*g) 1 ∧
      Circle.exp (permutationAngle (permutationAct (g*k) 1)) =
        Circle.exp (permutationAngle (permutationAct (k*g) 1)) ∧
      (Circle.exp (permutationAngle
        (permutationAct (g*k) 1 - permutationAct (k*g) 1)) : ℂ) = Complex.I ∧
      Circle.exp (permutationAngle
        (permutationAct (g*k) 1 - permutationAct (k*g) 1)) ≠ 1 := by
  let g : Permutation3 := Equiv.swap 0 1
  let k : Permutation3 := Equiv.swap 1 2
  have hn : g*k ≠ k*g := by decide
  have hi (a b : Permutation3) :
      (Circle.exp (permutationAngle (permutationAct a 1 - permutationAct b 1)) : ℂ) =
        Complex.I := by
    rw [permutationAngle_difference, Circle.coe_exp, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  refine ⟨g, k, hn, ?_, ?_, hi _ _, ?_⟩
  · simpa only [permutationAct_identity] using permutationRepresentation_injective.ne hn
  · rw [permutationAngle_orbit_mul, permutationAngle_orbit_mul, mul_comm]
  · intro h
    have hc := hi (g*k) (k*g)
    rw [h, Circle.coe_one] at hc
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg Complex.re hc)

/-- Assume the exponential phase is multiplicative on the orbit. If φ respects subtraction
on the two product configurations, their difference has unit exponential phase. -/
theorem difference_phase_of_subtraction {G X : Type*} [Group G] [AddGroup X]
    (orbit : G → X) (φ : X → ℝ)
    (hm : ∀ g k, Circle.exp (φ (orbit (g*k))) =
      Circle.exp (φ (orbit g)) * Circle.exp (φ (orbit k)))
    (g k : G)
    (hs : φ (orbit (g*k) - orbit (k*g)) = φ (orbit (g*k)) - φ (orbit (k*g))) :
    Circle.exp (φ (orbit (g*k) - orbit (k*g))) = 1 := by
  rw [hs, Circle.exp_sub, hm, hm, mul_comm (Circle.exp (φ (orbit g)))]
  simp

end ConfigurationDifferences

section UnitarySpectrum
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every finite complex unitary matrix is the exponential of a skew-Hermitian matrix. -/
theorem unitary_has_hermitian_angle (U : unitaryGroup ι ℂ) :
    ∃ H : Matrix ι ι ℂ, H.IsHermitian ∧ U.val = NormedSpace.exp (Complex.I • H) := by
  let f : ℂ → ℂ := fun z => (z.arg : ℂ)
  have hU : IsStarNormal U.val := isStarNormal_of_mem_unitary U.property
  have hf : ContinuousOn f (spectrum ℂ U.val) := U.val.finite_spectrum.continuousOn _
  have hif : ContinuousOn (fun z => Complex.I • f z) (spectrum ℂ U.val) :=
    U.val.finite_spectrum.continuousOn _
  refine ⟨cfc f U.val, ?_, ?_⟩
  · change star (cfc f U.val) = cfc f U.val
    rw [← cfc_star]
    apply cfc_congr
    intro z _
    simp [f]
  · have heq : (spectrum ℂ U.val).EqOn id (fun z => Complex.exp (Complex.I • f z)) := by
      intro z hz
      have hu := spectrum_subset_unitary_of_mem_unitary U.property hz
      have hz1 : ‖z‖ = 1 := by
        have hnorm := congrArg norm hu.1
        rw [norm_mul, norm_star, norm_one] at hnorm
        nlinarith [norm_nonneg z]
      simpa [f, smul_eq_mul, mul_comm, hz1] using (Complex.norm_mul_exp_arg_mul_I z).symm
    calc U.val = cfc id U.val := (cfc_id ℂ U.val hU).symm
      _ = cfc (fun z => Complex.exp (Complex.I • f z)) U.val := cfc_congr heq
      _ = cfc Complex.exp (cfc (fun z => Complex.I • f z) U.val) :=
        cfc_comp Complex.exp _ U.val hU (by fun_prop) hif
      _ = NormedSpace.exp (Complex.I • cfc f U.val) := by
        rw [cfc_smul _ _ _ hf, CFC.complex_exp_eq_normedSpace_exp]

/-- A unitary matrix admits a diagonal form in an orthonormal basis. -/
theorem unitary_spectral_form (U : unitaryGroup ι ℂ) :
    ∃ (V : unitaryGroup ι ℂ) (d : ι → ℂ),
      U.val = Unitary.conjStarAlgAut ℂ _ V (diagonal d) := by
  obtain ⟨H, hH, hexp⟩ := unitary_has_hermitian_angle U
  let V := hH.eigenvectorUnitary
  let l : ι → ℂ := RCLike.ofReal ∘ hH.eigenvalues
  refine ⟨V, NormedSpace.exp (Complex.I • l), ?_⟩
  have hdiag : H = Unitary.conjStarAlgAut ℂ _ V (diagonal l) := hH.spectral_theorem
  have hangle : Complex.I • H = Unitary.conjStarAlgAut ℂ _ V (diagonal (Complex.I • l)) := by
    rw [Matrix.diagonal_smul, map_smul, ← hdiag]
  rw [hexp, hangle, Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
  simpa only [Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply, UnitaryGroup.inv_val, Matrix.exp_diagonal] using
    Matrix.exp_units_conj (Unitary.toUnits V) (diagonal (Complex.I • l))

/-- Conjugation by a unitary matrix preserves special unitarity, including determinant one. -/
theorem unitary_conj_mem_special (V : unitaryGroup ι ℂ) {A : Matrix ι ι ℂ}
    (hA : A ∈ specialUnitaryGroup ι ℂ) :
    Unitary.conjStarAlgAut ℂ _ V A ∈ specialUnitaryGroup ι ℂ := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.mp hA
  refine mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff] at hu ⊢
    rw [← map_star, ← map_mul, hu, map_one]
  · have hdet := Matrix.det_units_conj (Unitary.toUnits V) A
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.val_toUnits_apply,
      Unitary.val_inv_toUnits_apply, UnitaryGroup.inv_val, hd] using hdet

/-- Change unitary basis inside the special unitary group. -/
def specialUnitaryConj (V : unitaryGroup ι ℂ) :
    specialUnitaryGroup ι ℂ →* specialUnitaryGroup ι ℂ where
  toFun A := ⟨Unitary.conjStarAlgAut ℂ _ V A.val, unitary_conj_mem_special V A.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' A B := Subtype.ext (map_mul _ A.val B.val)

end UnitarySpectrum

section Cycle
variable {G : Type*} [CommGroup G]
/-- In a commutative group, a tuple with product one on a finite cycle is the ratio of successive partial products. -/
theorem cyclic_partial_products {n : ℕ} (d : Fin (n+1) → G) (hd : ∏ i, d i = 1) :
    ∃ b : Fin (n+1) → G, ∀ i, b (finRotate (n+1) i) = d i * b i := by
  let g : ℕ → G := fun j => if hj : j < n+1 then d ⟨j,hj⟩ else 1
  let b : ℕ → G := fun j => ∏ k ∈ Finset.range j, g k
  have hg (i : Fin (n+1)) : g i = d i := dite_eq_left i.isLt
  have htotal : b (n+1) = 1 := by
    rw [show b (n+1) = ∏ i : Fin (n+1), g i from (Fin.prod_univ_eq_prod_range g _).symm]
    simpa only [hg] using hd
  refine ⟨fun i => b i, fun i => ?_⟩
  have hstep : b (i.val+1) = d i * b i := by
    simp only [b, Finset.prod_range_succ, hg, mul_comm (d i)]
  change b (finRotate (n+1) i).val = d i * b i.val
  by_cases hi : i = Fin.last n
  · subst i
    simpa [finRotate_last, b] using htotal.symm.trans hstep
  · rw [coe_finRotate_of_ne_last hi]
    exact hstep
end Cycle

open scoped commutatorElement

/-- For each U in U(n) with n > 0, some scalar z of unit modulus makes z • U special unitary. -/
theorem exists_normalized_special {n : ℕ} (hn : 0 < n) (U : unitaryGroup (Fin n) ℂ) :
    ∃ (z : ℂ) (V : specialUnitaryGroup (Fin n) ℂ), ‖z‖ = 1 ∧ V.val = z • U.val := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq U.val.det⁻¹ hn
  have hd : ‖U.val.det‖ = 1 := by
    have hu := congrArg norm (det_of_mem_unitary U.property).1
    rw [norm_mul, norm_star, norm_one] at hu
    nlinarith [norm_nonneg U.val.det]
  have hnorm : ‖z‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp
    rw [← norm_pow, hz, norm_inv, hd, inv_one]
  have hzunit : z ∈ unitary ℂ := by
    rw [Unitary.mem_iff_star_mul_self, mul_comm, Complex.star_def, Complex.mul_conj',
      hnorm]
    norm_num
  have hdet : (z • U.val).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hz, inv_mul_cancel₀ (Matrix.UnitaryGroup.det_isUnit U).ne_zero]
  exact ⟨z, ⟨z • U.val, mem_specialUnitaryGroup_iff.mpr
    ⟨Unitary.smul_mem_of_mem hzunit U.property, hdet⟩⟩, hnorm, rfl⟩

/-- For n ≥ 2, if A B = D B A for unitary A, B and special unitary D, rescaling A and B
represents D as the commutator of two special unitary matrices. -/
theorem special_commutator_of_unitary_commutation {n : ℕ} (hn : 2 ≤ n)
    (D : specialUnitaryGroup (Fin n) ℂ) (A B : unitaryGroup (Fin n) ℂ)
    (he : A.val * B.val = D.val * B.val * A.val) :
    ∃ X Y : specialUnitaryGroup (Fin n) ℂ, D = ⁅X,Y⁆ := by
  obtain ⟨x, X, _, hX⟩ := exists_normalized_special (by omega : 0 < n) A
  obtain ⟨y, Y, _, hY⟩ := exists_normalized_special (by omega : 0 < n) B
  have hxy : X * Y = D * Y * X := by
    apply Subtype.ext
    change X.val * Y.val = D.val * Y.val * X.val
    rw [hX, hY]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, mul_comm x y]
  refine ⟨X, Y, ?_⟩
  rw [commutatorElement_def]
  calc D = (D * Y * X) * X⁻¹ * Y⁻¹ := by group
    _ = X * Y * X⁻¹ * Y⁻¹ := by rw [← hxy]

section DiagonalCommutation

/-- Left multiplication by a permutation matrix transports the entries of a
diagonal matrix along the corresponding permutation. -/
theorem permutation_times_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Equiv.Perm ι) (b : ι → ℂ) :
    p.permMatrix ℂ * diagonal b = diagonal (b ∘ p) * p.permMatrix ℂ := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : j = p i
  · subst j
    exact mul_comm _ _
  · have hz : p.permMatrix ℂ i j = 0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm h]
    rw [hz, zero_mul, mul_zero]

/-- Every permutation matrix is unitary. -/
theorem permutation_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Equiv.Perm ι) : p.permMatrix ℂ ∈ unitaryGroup ι ℂ := by
  change star (p.permMatrix ℂ) * p.permMatrix ℂ = 1 ∧
    p.permMatrix ℂ * star (p.permMatrix ℂ) = 1
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, mul_inv_cancel, inv_mul_cancel, Matrix.permMatrix_one, and_self]

/-- For n ≥ 2 and a diagonal D in SU(n), the construction takes a cyclic permutation
matrix A and a unitary diagonal matrix B satisfying A B = D B A. -/
theorem diagonal_unitary_commutation {n : ℕ} (hn : 2 ≤ n)
    (D : specialUnitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) (hD : D.val = diagonal d) :
    ∃ A B : unitaryGroup (Fin n) ℂ, A.val * B.val = D.val * B.val * A.val := by
  cases n with
  | zero => omega
  | succ n =>
    have hd : ∀ i, d i ∈ unitary ℂ := by
      apply Pi.mem_unitary_iff.mp
      apply Matrix.diagonal_mem_unitary.mp
      rw [← hD]
      exact D.property.1
    let u : Fin (n+1) → unitary ℂ := fun i => ⟨d i, hd i⟩
    have hu : ∏ i, u i = 1 := by
      apply Subtype.ext
      change ((∏ i, u i : unitary ℂ) : ℂ) = 1
      rw [Submonoid.coe_finsetProd]
      change ∏ i, d i = 1
      rw [← Matrix.det_diagonal, ← hD]
      exact D.property.2
    obtain ⟨b, hb⟩ := cyclic_partial_products u hu
    let p := finRotate (n+1)
    let A : unitaryGroup (Fin (n+1)) ℂ := ⟨p.permMatrix ℂ, permutation_mem_unitary p⟩
    let B : unitaryGroup (Fin (n+1)) ℂ := ⟨diagonal (fun i => (b i : ℂ)),
      Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i => (b i).property)⟩
    refine ⟨A, B, ?_⟩
    change p.permMatrix ℂ * diagonal _ = D.val * diagonal _ * p.permMatrix ℂ
    rw [permutation_times_diagonal, hD, diagonal_mul_diagonal]
    congr 2
    funext i
    exact congrArg (fun z : unitary ℂ => (z : ℂ)) (hb i)

/-- For n ≥ 2, each diagonal matrix in SU(n) is a single commutator in SU(n). -/
theorem diagonal_special_commutator {n : ℕ} (hn : 2 ≤ n)
    (D : specialUnitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) (hD : D.val = diagonal d) :
    ∃ X Y : specialUnitaryGroup (Fin n) ℂ, D = ⁅X,Y⁆ := by
  obtain ⟨A, B, he⟩ := diagonal_unitary_commutation hn D d hD
  exact special_commutator_of_unitary_commutation hn D A B he

end DiagonalCommutation

open scoped commutatorElement

/-- Fix n ≥ 2. Each element of SU(n) is one commutator of elements of SU(n). -/
theorem special_unitary_single_commutator {n : ℕ} (hn : 2 ≤ n)
    (A : specialUnitaryGroup (Fin n) ℂ) :
    ∃ X Y : specialUnitaryGroup (Fin n) ℂ, A = ⁅X,Y⁆ := by
  let U : unitaryGroup (Fin n) ℂ := ⟨A.val, A.property.1⟩
  obtain ⟨V, d, hV⟩ := unitary_spectral_form U
  let D := specialUnitaryConj (star V) A
  have hD : D.val = diagonal d := by
    change Unitary.conjStarAlgAut ℂ _ (star V) U.val = diagonal d
    rw [hV, ← Unitary.conjStarAlgAut_mul_apply]
    simp
  obtain ⟨X, Y, hxy⟩ := diagonal_special_commutator hn D d hD
  refine ⟨specialUnitaryConj V X, specialUnitaryConj V Y, ?_⟩
  calc A = specialUnitaryConj V D := by
         apply Subtype.ext
         change U.val = Unitary.conjStarAlgAut ℂ _ V D.val
         exact hV.trans (congrArg _ hD.symm)
       _ = ⁅specialUnitaryConj V X, specialUnitaryConj V Y⁆ := by
         rw [hxy, map_commutatorElement]

/-- For n ≥ 2 and any type X, each element of the full group of functions X → SU(n)
with pointwise multiplication is one commutator. -/
theorem pointwise_special_unitary_single_commutator (X : Type*) {n : ℕ} (hn : 2 ≤ n)
    (a : X → specialUnitaryGroup (Fin n) ℂ) :
    ∃ b c : X → specialUnitaryGroup (Fin n) ℂ, a = ⁅b,c⁆ := by
  choose b c h using fun x => special_unitary_single_commutator hn (a x)
  exact ⟨b, c, funext h⟩

/-- For n ≥ 2 and any type X, all abstract circle characters of the full group of
functions X → SU(n) with pointwise multiplication are trivial. -/
theorem pointwise_special_unitary_character (X : Type*) {n : ℕ} (hn : 2 ≤ n)
    (χ : (X → specialUnitaryGroup (Fin n) ℂ) →* Circle) : χ = 1 := by
  apply MonoidHom.ext
  intro a
  obtain ⟨b, c, rfl⟩ := pointwise_special_unitary_single_commutator X hn a
  exact T001_114.phase_commutator χ b c

section Determinants

/-- Two distinct integer powers can be distinguished on the circle. -/
theorem circle_zpow_injective {k l : ℤ} (h : ∀ z : Circle, z ^ k = z ^ l) : k = l := by
  by_contra hkl
  have hn : (↑(k - l) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hkl
  let t := Real.pi / (k - l : ℤ)
  have he : Circle.exp t ^ (k - l) = 1 := by simp [_root_.zpow_sub, h]
  rw [← Circle.exp_intCast_mul] at he
  have ht : (↑(k - l) : ℝ) * t = Real.pi := by dsimp [t]; field_simp
  exact Circle.exp_pi_ne_one (ht ▸ he)

/-- A continuous circle endomorphism is an integer power, with unique exponent. -/
theorem circle_character_power (φ : Circle →* Circle) (hc : Continuous φ) :
    ∃! k : ℤ, ∀ z : Circle, φ z = z ^ k := by
  let f : ℝ → ℂ := fun t => (φ (Circle.exp t) : ℂ)
  have hf : ClusterCancellation.Charges.Character f := by
    exact ⟨by simp [f], fun x y => by simp [f]⟩
  have hfc : Continuous f :=
    continuous_subtypeVal.comp (hc.comp Circle.exp.continuous)
  obtain ⟨θ, hθ⟩ := ClusterCancellation.Charges.phase hf
    (fun x => Circle.norm_coe _) hfc.continuousAt
  have hlift (t : ℝ) : φ (Circle.exp t) = Circle.exp (θ * t) := Circle.ext (hθ t)
  have hper : Circle.exp (θ * (2 * Real.pi)) = 1 := by
    rw [← hlift, Circle.exp_two_pi, map_one]
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hper
  have hθk : θ = (k : ℝ) := mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hk
  have hpower (z : Circle) : φ z = z ^ k := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hlift, hθk, Circle.exp_intCast_mul]
  exact ⟨k, hpower, fun l hl => circle_zpow_injective fun z => (hl z).symm.trans (hpower z)⟩

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Determinant as a circle-valued character of the unitary group. -/
def unitaryDet : Matrix.unitaryGroup ι ℂ →* Circle where
  toFun A := ⟨A.val.det, by
    apply mem_sphere_zero_iff_norm.mpr
    have hu := congrArg (fun z : ℂ => ‖z‖) (det_of_mem_unitary A.property).1
    rw [norm_mul, norm_star, norm_one] at hu
    nlinarith [norm_nonneg A.val.det]⟩
  map_one' := Circle.ext Matrix.det_one
  map_mul' A B := Circle.ext (Matrix.det_mul A.val B.val)

theorem unitaryDet_continuous : Continuous (unitaryDet ι) :=
  (continuous_subtypeVal.matrix_det).subtype_mk _

variable [Nonempty ι]

/-- For a nonempty finite index type, put the phase in one diagonal position,
one in the remaining diagonal positions, and zero off the diagonal. -/
def unitaryDetSection : Circle →* Matrix.unitaryGroup ι ℂ where
  toFun z := ⟨diagonal (fun i => if i = Classical.choice (inferInstance : Nonempty ι)
      then (z : ℂ) else 1), by
    apply Matrix.diagonal_mem_unitary.mpr
    apply Pi.mem_unitary_iff.mpr
    intro i
    split_ifs
    · have h : (z : ℂ) * star (z : ℂ) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
      exact ⟨(mul_comm ..).trans h, h⟩
    · exact one_mem _⟩
  map_one' := Subtype.ext (by simp)
  map_mul' z w := by
    apply Subtype.ext
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp

@[simp] theorem unitaryDet_section (z : Circle) : unitaryDet ι (unitaryDetSection ι z) = z := by
  apply Circle.ext
  change (diagonal _).det = (z : ℂ)
  simp [Matrix.det_diagonal]

theorem unitaryDet_surjective : Function.Surjective (unitaryDet ι) :=
  fun z => ⟨unitaryDetSection ι z, unitaryDet_section ι z⟩

theorem unitaryDetSection_continuous : Continuous (unitaryDetSection ι) := by
  apply Continuous.subtype_mk
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  by_cases h : i = Classical.choice (inferInstance : Nonempty ι)
  · simp only [h, ite_true]
    exact continuous_subtypeVal
  · simp only [h, ite_false]
    exact continuous_const

theorem unitaryDetSection_connectedComponent (z : Circle) :
    unitaryDetSection ι z ∈ connectedComponent 1 :=
  (isPreconnected_range (unitaryDetSection_continuous ι)).subset_connectedComponent
    ⟨1, map_one _⟩ ⟨z, rfl⟩

/-- For a nonempty finite index type, every circle value occurs as the determinant
of a unitary matrix in the identity component. -/
theorem unitaryDet_identity_component (z : Circle) :
    ∃ A ∈ connectedComponent (1 : Matrix.unitaryGroup ι ℂ), unitaryDet ι A = z :=
  ⟨_, unitaryDetSection_connectedComponent ι z, unitaryDet_section ι z⟩

/-- For a nonempty finite index type, the section at −1 has nontrivial determinant
and lies in the identity component of the unitary group. -/
theorem unitaryDet_nontrivial_on_component :
    ∃ A ∈ connectedComponent (1 : Matrix.unitaryGroup ι ℂ), unitaryDet ι A ≠ 1 :=
  ⟨_, unitaryDetSection_connectedComponent ι (-1), by
    rw [unitaryDet_section]
    exact Circle.neg_ne_self 1⟩

/-- The inclusion of the special unitary group into the unitary group allows a character to be restricted. -/
def specialUnitaryInclusion : Matrix.specialUnitaryGroup ι ℂ →* Matrix.unitaryGroup ι ℂ where
  toFun S := ⟨S.val, S.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- For a nonempty finite index type, a character trivial on the determinant-one subgroup
factors uniquely through the determinant. -/
theorem unitaryDet_factor (χ : Matrix.unitaryGroup ι ℂ →* Circle)
    (hχ : χ.comp (specialUnitaryInclusion ι) = 1) :
    ∃! φ : Circle →* Circle, χ = φ.comp (unitaryDet ι) := by
  let φ := χ.comp (unitaryDetSection ι)
  have hfac (A : Matrix.unitaryGroup ι ℂ) : χ A = φ (unitaryDet ι A) := by
    let B := A * (unitaryDetSection ι (unitaryDet ι A))⁻¹
    have hd : unitaryDet ι B = 1 := by simp [B]
    have hB : B.val.det = 1 := congrArg (fun z : Circle => (z : ℂ)) hd
    let S : Matrix.specialUnitaryGroup ι ℂ := ⟨B.val, B.property, hB⟩
    have hk : χ B = 1 := DFunLike.congr_fun hχ S
    apply mul_inv_eq_one.mp
    simpa [B, φ] using hk
  refine ⟨φ, MonoidHom.ext hfac, ?_⟩
  intro ψ hψ
  apply MonoidHom.ext
  intro z
  have h := DFunLike.congr_fun hψ (unitaryDetSection ι z)
  simpa [φ] using h.symm

/-- For a nonempty finite index type, a character trivial on the determinant-one subgroup
is continuous exactly when it is an integer power of the determinant, with unique exponent. -/
theorem unitaryDet_continuous_iff (χ : Matrix.unitaryGroup ι ℂ →* Circle)
    (hχ : χ.comp (specialUnitaryInclusion ι) = 1) :
    Continuous χ ↔ ∃! k : ℤ, ∀ A, χ A = unitaryDet ι A ^ k := by
  constructor
  · intro hc
    obtain ⟨φ, hf, _⟩ := unitaryDet_factor ι χ hχ
    have he : (fun z => χ (unitaryDetSection ι z)) = φ := by
      funext z
      simp [hf]
    have hφ : Continuous φ := he ▸ hc.comp (unitaryDetSection_continuous ι)
    obtain ⟨k, hk, _⟩ := circle_character_power φ hφ
    refine ⟨k, fun A => (DFunLike.congr_fun hf A).trans (hk _), ?_⟩
    intro l hl
    apply circle_zpow_injective
    intro z
    simpa [hf, hk] using (hl (unitaryDetSection ι z)).symm
  · rintro ⟨k, hk, _⟩
    rw [show (χ : _ → _) = fun A => unitaryDet ι A ^ k from funext hk]
    exact (unitaryDet_continuous ι).zpow k

omit [Nonempty ι] in
/-- Writing a finite complex unitary matrix as exp(iH) with H Hermitian gives a path from the identity to it. -/
theorem unitary_joined_one (A : Matrix.unitaryGroup ι ℂ) : Joined 1 A := by
  obtain ⟨H, hH, he⟩ := unitary_has_hermitian_angle A
  let h : selfAdjoint (Matrix ι ι ℂ) := ⟨H, hH⟩
  have hex : selfAdjoint.expUnitary h = A := Subtype.ext he.symm
  exact hex ▸ selfAdjoint.joined_one_expUnitary h

omit [Nonempty ι] in
/-- The finite-dimensional unitary group is path connected. -/
theorem unitary_pathConnectedSpace : PathConnectedSpace (Matrix.unitaryGroup ι ℂ) :=
  ⟨inferInstance, fun A B => (unitary_joined_one ι A).symm.trans (unitary_joined_one ι B)⟩

omit [Nonempty ι] in
theorem unitary_connectedComponent_eq_univ :
    connectedComponent (1 : Matrix.unitaryGroup ι ℂ) = Set.univ := by
  let := unitary_pathConnectedSpace ι
  exact PreconnectedSpace.connectedComponent_eq_univ _

/-- Project to the determinant-one matrices along the chosen diagonal section. -/
def specialUnitaryRetraction (A : Matrix.unitaryGroup ι ℂ) : Matrix.specialUnitaryGroup ι ℂ :=
  let B := A * (unitaryDetSection ι (unitaryDet ι A))⁻¹
  ⟨B.val, B.property, show B.val.det = 1 from
    congrArg (fun z : Circle => (z : ℂ)) (show unitaryDet ι B = 1 by simp [B])⟩

theorem specialUnitary_pathConnectedSpace : PathConnectedSpace (Matrix.specialUnitaryGroup ι ℂ) := by
  let := unitary_pathConnectedSpace ι
  apply Function.Surjective.pathConnectedSpace (f := specialUnitaryRetraction ι)
  · intro S
    refine ⟨specialUnitaryInclusion ι S, ?_⟩
    have hd : unitaryDet ι (specialUnitaryInclusion ι S) = 1 := Circle.ext S.property.2
    apply Subtype.ext
    change ((specialUnitaryInclusion ι S) * (unitaryDetSection ι _)⁻¹).val = S.val
    rw [hd, map_one, inv_one, mul_one]
    rfl
  · apply Continuous.subtype_mk
    exact continuous_subtypeVal.comp <| continuous_id.mul <|
      ((unitaryDetSection_continuous ι).comp (unitaryDet_continuous ι)).inv

theorem specialUnitary_connectedComponent_eq_univ :
    connectedComponent (1 : Matrix.specialUnitaryGroup ι ℂ) = Set.univ := by
  let := specialUnitary_pathConnectedSpace ι
  exact PreconnectedSpace.connectedComponent_eq_univ _

end Determinants

open T001_114

section TwoSites

variable {H : Type*} [Group H]

/-- At each of the two sites the other coordinate is set to the group identity. -/
def siteRestriction (χ : (Bool → H) →* Circle) (i : Bool) : H →* Circle :=
  χ.comp (MonoidHom.mulSingle (fun _ : Bool => H) i)

/-- A circle character on the two-point mapping group is the product of its two restrictions
evaluated at the respective coordinates. -/
theorem twoSite_factor (χ : (Bool → H) →* Circle) (f : Bool → H) :
    χ f = siteRestriction χ false (f false) * siteRestriction χ true (f true) := by
  change χ f = χ (Pi.mulSingle false (f false)) * χ (Pi.mulSingle true (f true))
  rw [← map_mul]
  congr 1
  funext i
  cases i <;> simp

/-- A two-site circle character is continuous exactly when both coordinate restrictions are. -/
theorem twoSite_continuous_iff [TopologicalSpace H] (χ : (Bool → H) →* Circle) :
    Continuous χ ↔ ∀ i, Continuous (siteRestriction χ i) := by
  constructor
  · intro h i
    apply h.comp
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j
      simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
      fun_prop
    · simpa [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj] using
        (continuous_const : Continuous (fun _ : H => (1 : H)))
  · intro h
    have he : (χ : (Bool → H) → Circle) =
        fun f => siteRestriction χ false (f false) * siteRestriction χ true (f true) :=
      funext (twoSite_factor χ)
    rw [he]
    exact ((h false).comp (continuous_apply false)).mul ((h true).comp (continuous_apply true))

/-- If all circle characters on the value group are trivial, the same holds at two sites. -/
theorem twoSite_trivial (hH : ∀ ψ : H →* Circle, ψ = 1) (χ : (Bool → H) →* Circle) :
    χ = 1 := by
  ext f
  simp [twoSite_factor χ f, hH (siteRestriction χ false), hH (siteRestriction χ true)]

/-- Evaluation at one site pulls a circle character back to the two-site mapping group. -/
def sitePhase (i : Bool) (ψ : H →* Circle) : (Bool → H) →* Circle :=
  ψ.comp (Pi.evalMonoidHom (fun _ : Bool => H) i)

theorem sitePhase_continuous [TopologicalSpace H] (i : Bool) (ψ : H →* Circle)
    (hψ : Continuous ψ) : Continuous (sitePhase i ψ) :=
  hψ.comp (continuous_apply i)

theorem sitePhase_nontrivial (i : Bool) {ψ : H →* Circle} (hψ : ψ ≠ 1) :
    sitePhase i ψ ≠ 1 := by
  intro h
  apply hψ
  apply MonoidHom.ext
  intro x
  exact DFunLike.congr_fun h (fun _ => x)

/-- A nonzero integer-valued homomorphism gives a phase taking the value exp(iπ).
The chosen rotation compensates for the integer value at the specified element. -/
theorem windingPhase_at_witness (n : H → ℤ) (hn : ∀ g h, n (g*h) = n g + n h)
    (g : H) (hg : n g ≠ 0) :
    windingPhase n hn (Circle.exp (Real.pi / (n g : ℝ))) g = Circle.exp Real.pi := by
  change (Circle.exp (Real.pi / (n g : ℝ))) ^ (n g) = _
  rw [← Circle.exp_intCast_mul]
  congr 1
  field_simp [show (n g : ℝ) ≠ 0 by exact_mod_cast hg]

theorem integer_image_phase (n : H → ℤ) (hn : ∀ g h, n (g*h) = n g + n h)
    (g : H) (hg : n g ≠ 0) : ∃ χ : H →* Circle, χ ≠ 1 := by
  refine ⟨windingPhase n hn (Circle.exp (Real.pi / (n g : ℝ))), fun he => Circle.exp_pi_ne_one ?_⟩
  rw [← windingPhase_at_witness n hn g hg, he]
  rfl

/-- Continuity of the integer homomorphism ensures continuity of the induced phase. -/
theorem integer_image_continuous_phase [TopologicalSpace H] (n : H → ℤ)
    (hn : ∀ g h, n (g*h) = n g + n h) (hc : Continuous n) (g : H) (hg : n g ≠ 0) :
    ∃ χ : H →* Circle, χ ≠ 1 ∧ Continuous χ ∧ ∀ x ∈ connectedComponent 1, χ x = 1 := by
  let z := Circle.exp (Real.pi / (n g : ℝ))
  refine ⟨windingPhase n hn z, ?_, ?_, ?_⟩
  · intro he
    have hh := DFunLike.congr_fun he g
    rw [show windingPhase n hn z g = Circle.exp Real.pi from windingPhase_at_witness n hn g hg] at hh
    exact Circle.exp_pi_ne_one hh
  · exact (continuous_of_discreteTopology : Continuous (fun k : ℤ => z ^ k)).comp hc
  · intro x hx
    apply winding_kernel
    have him := hc.mapsTo_connectedComponent 1 hx
    simpa [winding_one n hn] using him

end TwoSites

section Characters

/-- For n ≥ 2, every abstract circle character of SU(n) is trivial. -/
theorem specialUnitary_character {n : ℕ} (hn : 2 ≤ n)
    (χ : specialUnitaryGroup (Fin n) ℂ →* Circle) : χ = 1 := by
  apply MonoidHom.ext
  intro A
  obtain ⟨X, Y, rfl⟩ := special_unitary_single_commutator hn A
  exact T001_114.phase_commutator χ X Y

/-- For n ≥ 2, every abstract circle character of U(n) factors uniquely through the determinant. -/
theorem unitary_character {n : ℕ} (hn : 2 ≤ n) (χ : unitaryGroup (Fin n) ℂ →* Circle) :
    ∃! ψ : Circle →* Circle, χ = ψ.comp (unitaryDet (Fin n)) := by
  let _ : NeZero n := ⟨by omega⟩
  exact unitaryDet_factor _ χ (specialUnitary_character hn _)

/-- For n ≥ 2, continuity of a circle character of U(n) is equivalent to being an integer
power of the determinant, with unique exponent. -/
theorem unitary_character_continuous_iff {n : ℕ} (hn : 2 ≤ n)
    (χ : unitaryGroup (Fin n) ℂ →* Circle) :
    Continuous χ ↔ ∃! k : ℤ, ∀ A, χ A = unitaryDet (Fin n) A ^ k := by
  let _ : NeZero n := ⟨by omega⟩
  exact unitaryDet_continuous_iff _ χ (specialUnitary_character hn _)

end Characters

section MappingCharacters

/-- For n ≥ 2, every abstract circle character of the two-site U(n) group is a product
of two circle endomorphisms applied to the corresponding determinants. -/
theorem twoSite_unitary_character {n : ℕ} (hn : 2 ≤ n)
    (χ : (Bool → unitaryGroup (Fin n) ℂ) →* Circle) :
    ∃ ψ₀ ψ₁ : Circle →* Circle, ∀ f,
      χ f = ψ₀ (unitaryDet (Fin n) (f false)) * ψ₁ (unitaryDet (Fin n) (f true)) := by
  obtain ⟨ψ₀, h₀, _⟩ := unitary_character hn (siteRestriction χ false)
  obtain ⟨ψ₁, h₁, _⟩ := unitary_character hn (siteRestriction χ true)
  exact ⟨ψ₀, ψ₁, fun f => by rw [twoSite_factor χ f, h₀, h₁]; rfl⟩

/-- For n ≥ 2 and the product topology, a two-site U(n) character is continuous exactly when
it is a product of integer powers of the two determinants. -/
theorem twoSite_unitary_continuous_iff {n : ℕ} (hn : 2 ≤ n)
    (χ : (Bool → unitaryGroup (Fin n) ℂ) →* Circle) :
    Continuous χ ↔ ∃ a b : ℤ, ∀ f,
      χ f = unitaryDet (Fin n) (f false) ^ a * unitaryDet (Fin n) (f true) ^ b := by
  constructor
  · intro hc
    have hr := (twoSite_continuous_iff χ).mp hc
    obtain ⟨a, ha, _⟩ := (unitary_character_continuous_iff hn _).mp (hr false)
    obtain ⟨b, hb, _⟩ := (unitary_character_continuous_iff hn _).mp (hr true)
    exact ⟨a, b, fun f => by rw [twoSite_factor χ f, ha, hb]⟩
  · rintro ⟨a, b, he⟩
    rw [show (χ : _ → _) = _ from funext he]
    exact (((unitaryDet_continuous _).comp (continuous_apply false)).zpow a).mul
      (((unitaryDet_continuous _).comp (continuous_apply true)).zpow b)

theorem twoSite_unitary_nontrivial {n : ℕ} (hn : 2 ≤ n) :
    ∃ χ : (Bool → unitaryGroup (Fin n) ℂ) →* Circle, Continuous χ ∧ χ ≠ 1 := by
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨sitePhase false (unitaryDet _), sitePhase_continuous _ _ (unitaryDet_continuous _),
    sitePhase_nontrivial _ ?_⟩
  intro he
  obtain ⟨A, hA⟩ := unitaryDet_surjective (Fin n) (-1)
  exact Circle.neg_ne_self _ (hA.symm.trans (DFunLike.congr_fun he A))

end MappingCharacters

/-- All transpositions are conjugate, so one transposition determines a
circle character of the three-point permutation group. -/
theorem s3_character_ext (χ ψ : Equiv.Perm (Fin 3) →* Circle)
    (h : χ (Equiv.swap 0 1) = ψ (Equiv.swap 0 1)) : χ = ψ := by
  apply MonoidHom.ext
  intro σ
  refine Equiv.Perm.swap_induction_on σ (by simp) ?_
  intro τ i j hij hτ
  have hc := Equiv.Perm.isConj_swap hij (by decide : (0 : Fin 3) ≠ 1)
  have he := (isConj_iff_eq.mp (χ.map_isConj hc)).trans
    (h.trans (isConj_iff_eq.mp (ψ.map_isConj hc)).symm)
  simp only [map_mul, he, hτ]

/-- Every abstract circle character of the three-point permutation group
is the trivial character or the sign character. -/
theorem s3_character_classification (χ : Equiv.Perm (Fin 3) →* Circle) :
    χ = 1 ∨ χ = T001_114.s3Phase := by
  let z := χ (Equiv.swap 0 1)
  have hsq : z ^ 2 = 1 := by
    rw [sq, ← map_mul, Equiv.swap_mul_self, map_one]
  have hc : (z : ℂ) ^ 2 = 1 := congrArg (fun z : Circle => (z : ℂ)) hsq
  rcases sq_eq_one_iff.mp hc with hp | hm
  · exact Or.inl (s3_character_ext χ 1 (Circle.ext hp))
  · apply Or.inr
    apply s3_character_ext
    rw [T001_114.s3Phase_swap _ _ (by decide)]
    exact Circle.ext hm

/-- Choose the trivial character or the sign character at one site. -/
def s3SignChoice : Bool → (Equiv.Perm (Fin 3) →* Circle)
  | false => 1
  | true => T001_114.s3Phase

theorem s3SignChoice_injective : Function.Injective s3SignChoice := by
  have hn : (1 : Equiv.Perm (Fin 3) →* Circle) ≠ T001_114.s3Phase := by
    intro he
    have hv := DFunLike.congr_fun he (Equiv.swap (0 : Fin 3) 1)
    rw [T001_114.s3Phase_swap _ _ (by decide)] at hv
    exact Circle.neg_ne_self _ hv.symm
  intro i j h
  cases i <;> cases j <;> first | rfl | exact False.elim (hn h) | exact False.elim (hn h.symm)

/-- The Boolean pair records exactly the sites at which the sign occurs. -/
def twoSiteSign (p : Bool × Bool) : (Bool → Equiv.Perm (Fin 3)) →* Circle :=
  sitePhase false (s3SignChoice p.1) * sitePhase true (s3SignChoice p.2)

/-- The four Boolean pairs label all two-site circle characters without duplication. -/
theorem twoSite_S3_classification : Function.Bijective twoSiteSign := by
  constructor
  · intro p q hpq
    apply Prod.ext
    · apply s3SignChoice_injective
      apply MonoidHom.ext
      intro σ
      simpa [twoSiteSign, sitePhase] using DFunLike.congr_fun hpq (Pi.mulSingle false σ)
    · apply s3SignChoice_injective
      apply MonoidHom.ext
      intro σ
      simpa [twoSiteSign, sitePhase] using DFunLike.congr_fun hpq (Pi.mulSingle true σ)
  · intro χ
    have hc (i : Bool) : ∃ b, siteRestriction χ i = s3SignChoice b := by
      rcases s3_character_classification (siteRestriction χ i) with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨b, hb⟩ := hc false
    obtain ⟨c, hc⟩ := hc true
    refine ⟨(b,c), MonoidHom.ext fun f => ?_⟩
    simpa [twoSiteSign, sitePhase, hb, hc] using (twoSite_factor χ f).symm

/-- With the discrete topology on each permutation group, all four characters
are continuous for the product topology. -/
theorem twoSite_S3_all_continuous :
    letI : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    ∀ χ : (Bool → Equiv.Perm (Fin 3)) →* Circle, Continuous χ := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  intro χ
  exact continuous_of_discreteTopology

def permutationAngle_orbit_mul_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.permutationAngle_orbit_mul"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 526, lineEnd := 531 }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def permutation_difference_counterexample_provenance : ProvenanceRecord :=
  { permutationAngle_orbit_mul_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.permutation_difference_counterexample" }

def difference_phase_of_subtraction_provenance : ProvenanceRecord :=
  { permutationAngle_orbit_mul_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.difference_phase_of_subtraction" }

def special_unitary_single_commutator_provenance : ProvenanceRecord :=
  { permutationAngle_orbit_mul_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.special_unitary_single_commutator" }

def specialUnitary_character_provenance : ProvenanceRecord :=
  { permutationAngle_orbit_mul_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.specialUnitary_character" }

def unitary_character_provenance : ProvenanceRecord :=
  { permutationAngle_orbit_mul_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.unitary_character" }

def unitary_character_continuous_iff_provenance : ProvenanceRecord :=
  { permutationAngle_orbit_mul_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.unitary_character_continuous_iff" }

def pointwise_special_unitary_character_provenance : ProvenanceRecord :=
  { permutationAngle_orbit_mul_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.pointwise_special_unitary_character" }

def twoSite_unitary_continuous_iff_provenance : ProvenanceRecord :=
  { permutationAngle_orbit_mul_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.twoSite_unitary_continuous_iff" }

def twoSite_S3_classification_provenance : ProvenanceRecord :=
  { permutationAngle_orbit_mul_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.twoSite_S3_classification" }

def unitary_connectedComponent_eq_univ_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.unitary_connectedComponent_eq_univ"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 546, lineEnd := 546 }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def specialUnitary_connectedComponent_eq_univ_provenance : ProvenanceRecord :=
  { unitary_connectedComponent_eq_univ_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.specialUnitary_connectedComponent_eq_univ" }

def unitaryDet_nontrivial_on_component_provenance : ProvenanceRecord :=
  { unitary_connectedComponent_eq_univ_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.unitaryDet_nontrivial_on_component" }

def integer_image_continuous_phase_provenance : ProvenanceRecord :=
  { unitary_connectedComponent_eq_univ_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_121.integer_image_continuous_phase" }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_121
