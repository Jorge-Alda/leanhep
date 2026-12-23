import LeanHEP.Topics.StrongCP.Extensions.T001_121

/-!
# How much does an orbit character determine?

In the permutation model of T001-121, continuous odd angles can agree on
the whole orbit and take arbitrary values on one fixed nonzero difference.
This tests the inference from L528 to L530 in Ai:2024vfa, `torus.tex`, using
only the product law at a fixed basepoint. See `reports/T001-114.md` for the
working-copy correction. Applying the test to a field theory would require
specifying its gauge group and the admissible functionals.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_121

open Matrix LeanHEP.Topics.StrongCP.Extensions.T001_121

noncomputable section

/-- The first row sums to one on the orbit and to zero on differences. -/
def rowSum (A : Configuration3) : ℝ := (A *ᵥ (1 : Fin 3 → ℝ)) 0

def angle (t : ℝ) (A : Configuration3) : ℝ :=
  Real.pi / 2 * (rowSum A - A.det) + t * (1 - rowSum A ^ 2) * A 0 2

theorem angle_regular (t : ℝ) :
    Continuous (angle t) ∧ angle t 0 = 0 ∧ ∀ A, angle t (-A) = -angle t A := by
  refine ⟨?_, ?_, ?_⟩
  · have hs : Continuous rowSum :=
      (continuous_apply 0).comp
        (continuous_id.matrix_mulVec (continuous_const (y := (1 : Fin 3 → ℝ))))
    unfold angle
    fun_prop
  · simp [angle, rowSum]
  · intro A
    simp only [angle, rowSum, neg_mulVec, Pi.neg_apply, det_neg, Fintype.card_fin, Matrix.neg_apply]
    ring

theorem angle_on_orbit (t : ℝ) (g : Permutation3) :
    angle t (permutationAct g 1) = permutationAngle (permutationAct g 1) := by
  have hs : rowSum (permutationAct g 1) = 1 := by
    rw [rowSum, permutationAct_identity, permutationRepresentation, permMatrixHom_apply,
      permMatrix_mulVec]
    rfl
  simp [angle, hs, permutationAngle]

/-- Every member of the family obeys the same product law at the identity matrix. -/
theorem angle_mul (t : ℝ) (g k : Permutation3) :
    Circle.exp (angle t (permutationAct (g * k) 1)) =
      Circle.exp (angle t (permutationAct g 1)) * Circle.exp (angle t (permutationAct k 1)) := by
  simp only [angle_on_orbit, permutationAngle_orbit_mul]

/-- For g = (01), k = (12), the first row of P(gk) − P(kg) is (0, −1, 1). -/
def delta : Configuration3 :=
  let g : Permutation3 := Equiv.swap 0 1
  let k : Permutation3 := Equiv.swap 1 2
  permutationAct (g * k) 1 - permutationAct (k * g) 1

theorem delta_entry : delta 0 2 = 1 := by
  let g : Permutation3 := Equiv.swap 0 1
  let k : Permutation3 := Equiv.swap 1 2
  change (permutationAct (g * k) 1 - permutationAct (k * g) 1) 0 2 = 1
  rw [permutationAct_identity, permutationAct_identity]
  change ((g * k)⁻¹).permMatrix ℝ 0 2 - ((k * g)⁻¹).permMatrix ℝ 0 2 = 1
  have hp : (2 : Fin 3) ∈ ((g * k)⁻¹).toPEquiv 0 := by decide
  have hq : (2 : Fin 3) ∉ ((k * g)⁻¹).toPEquiv 0 := by decide
  rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, PEquiv.toMatrix_apply,
    ite_eq_left hp, ite_eq_right hq, sub_zero]

theorem angle_delta (t : ℝ) : angle t delta = t := by
  have hd : delta.det = 0 := permutationDifference_det _ _
  have hs : rowSum delta = 0 := by
    simp only [delta, rowSum, sub_mulVec, permutationAct_identity, permutationRepresentation,
      permMatrixHom_apply, permMatrix_mulVec, Pi.sub_apply, Function.comp_apply, Pi.one_apply,
      sub_self]
  simp [angle, hd, hs, delta_entry]

/-- Prescribe the phase on a nonzero difference while keeping the sign character
on the entire orbit and the angle zero at the origin. -/
theorem prescribed_difference_phase (z : Circle) :
    delta ≠ 0 ∧ ∃ φ : Configuration3 → ℝ,
      Continuous φ ∧ φ 0 = 0 ∧ (∀ A, φ (-A) = -φ A) ∧
      (∀ g, Circle.exp (φ (permutationAct g 1)) =
        LeanHEP.Topics.StrongCP.Extensions.T001_114.s3Phase g) ∧
      Circle.exp (φ delta) = z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨hc, h₀, ho⟩ := angle_regular t
  refine ⟨?_, angle t, hc, h₀, ho, ?_, congrArg Circle.exp (angle_delta t)⟩
  · intro h
    simpa [h] using delta_entry
  · intro g
    rw [angle_on_orbit, permutationAngle_on_orbit]

open scoped commutatorElement

/-- At the lower bound n = 2 the commutator theorem reaches −I, distinct from I. -/
theorem minus_one_commutator :
    ∃ X Y : specialUnitaryGroup (Fin 2) ℂ,
      (⁅X, Y⁆).val = -1 ∧ ⁅X, Y⁆ ≠ 1 := by
  have hm : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
    refine mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
    · change star (-1 : Matrix (Fin 2) (Fin 2) ℂ) * -1 = 1 ∧
        (-1 : Matrix (Fin 2) (Fin 2) ℂ) * star (-1) = 1
      simp
    · norm_num [det_neg]
  let D : specialUnitaryGroup (Fin 2) ℂ := ⟨-1, hm⟩
  obtain ⟨X, Y, he⟩ := special_unitary_single_commutator (by decide : 2 ≤ 2) D
  refine ⟨X, Y, ?_⟩
  rw [← he]
  refine ⟨rfl, ?_⟩
  intro h
  have h₀ : (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    congrArg (fun M : specialUnitaryGroup (Fin 2) ℂ => M.val 0 0) h
  norm_num [Matrix.neg_apply] at h₀

/-- Both coordinate restrictions can be constant one for a discontinuous map that
takes the value −1 at (−1, −1). The two-site tests require a character. -/
theorem axes_insufficient :
    ∃ F : (Bool → Circle) → Circle,
      (∀ i z, F (Pi.mulSingle i z) = 1) ∧ F (fun _ => -1) = -1 ∧ ¬ Continuous F := by
  classical
  let F : (Bool → Circle) → Circle := fun f => if f false = 1 then 1 else f true
  have hn := Circle.neg_ne_self 1
  refine ⟨F, ?_, by simp [F, hn], ?_⟩
  · intro i z
    cases i <;> simp [F]
  · intro hc
    let j : Circle → Bool → Circle := fun z i => if i then -1 else z
    have hj : Continuous j := by
      apply continuous_pi
      intro i
      cases i
      · exact continuous_id
      · exact continuous_const
    have hs : IsOpen ({1} : Set Circle) := by
      have he : (F ∘ j) ⁻¹' ({-1} : Set Circle)ᶜ = {1} := by
        ext z
        by_cases h : z = 1 <;> simp [F, j, h, Ne.symm hn]
      rw [← he]
      exact isClosed_singleton.isOpen_compl.preimage (hc.comp hj)
    have hu := IsClopen.eq_univ (s := ({1} : Set Circle))
      ⟨isClosed_singleton, hs⟩ (Set.singleton_nonempty _)
    exact hn (show (-1 : Circle) ∈ ({1} : Set Circle) from hu.symm ▸ Set.mem_univ _)

/-- On U(2)² the determinant ratio is one on constant pairs and attains every phase
with both matrices in the identity component. -/
theorem determinant_ratio :
    let U := unitaryGroup (Fin 2) ℂ
    let D := unitaryDet (Fin 2)
    ∃ χ : (Bool → U) →* Circle, Continuous χ ∧
      (∀ f, χ f = D (f false) * (D (f true))⁻¹) ∧
      (∀ A, χ (fun _ => A) = 1) ∧
      ∀ z, ∃ f, (∀ i, f i ∈ connectedComponent 1) ∧ χ f = z := by
  intro U D
  let χ := sitePhase false D * (sitePhase true D)⁻¹
  have hc : Continuous D := unitaryDet_continuous _
  refine ⟨χ, ?_, fun _ => rfl, ?_, ?_⟩
  · exact (sitePhase_continuous false D hc).mul (sitePhase_continuous true D hc).inv
  · intro A
    exact mul_inv_cancel (D A)
  · intro z
    refine ⟨(fun i => if i then 1 else unitaryDetSection (Fin 2) z), ?_, ?_⟩
    · intro i
      cases i
      · exact unitaryDetSection_connectedComponent _ z
      · exact mem_connectedComponent
    · change D (unitaryDetSection (Fin 2) z) * (D 1)⁻¹ = z
      simp [D]

/-- For n ≥ 2, the two determinant exponents on U(n)² are uniquely determined
by varying one site at a time. -/
theorem two_site_exponents_unique {n : ℕ} (hn : 2 ≤ n) {a b c d : ℤ}
    (h : ∀ f : Bool → unitaryGroup (Fin n) ℂ,
      unitaryDet (Fin n) (f false) ^ a * unitaryDet (Fin n) (f true) ^ b =
        unitaryDet (Fin n) (f false) ^ c * unitaryDet (Fin n) (f true) ^ d) :
    a = c ∧ b = d := by
  let _ : NeZero n := ⟨by omega⟩
  constructor
  · apply circle_zpow_injective
    intro z
    simpa using h (fun i => if i then 1 else unitaryDetSection (Fin n) z)
  · apply circle_zpow_injective
    intro z
    simpa using h (fun i => if i then unitaryDetSection (Fin n) z else 1)

def provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Audits.R001_121.prescribed_difference_phase"
  kind := .extension
  source := ⟨"Ai:2024vfa", "2403.00747v1", "torus.tex", 526, 531, none⟩
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end
end LeanHEP.Topics.StrongCP.Audits.R001_121
