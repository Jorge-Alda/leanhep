import LeanHEP.Topics.StrongCP.Extensions.T001_220
import LeanHEP.Topics.StrongCP.Audits.R001_221

/-!
# Adversarial Review Witness for `R001-220` (`T001-220`)

Non-vacuity, concrete `CharacterBasis` instantiation, boundary/degeneracy checks,
precondition sharpness, and totalized-`deriv` probe for the SU(2) link-chain
formalization in `LeanHEP.Topics.StrongCP.Extensions.T001_220`.

All results below are `sorry`-free and use only standard Lean axioms.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_220
noncomputable section

open LeanHEP.Topics.StrongCP.Extensions.T001_221
open LeanHEP.Topics.StrongCP.Extensions.T001_220
open LeanHEP.Topics.StrongCP.Audits.R001_221
open Polynomial Polynomial.Chebyshev

/-! ## 1. Non-vacuity and concrete positive-scale witness (`N = 2`, `κ = 1`, `n = 1`) -/

/-- `matrixSU2Equiv` and `matrixSU2Homeomorph` share the exact same underlying map,
and `halfTrace q` equals half the complex matrix trace of `matrixRep q.val`. -/
theorem matrixSU2_equiv_homeomorph_and_trace (q : UnitQuaternion) :
    matrixSU2Equiv q = matrixSU2Homeomorph q ∧
      ((halfTrace q).val : ℂ) = (1 / 2 : ℂ) * Matrix.trace (matrixRep q.val) := by
  refine ⟨rfl, ?_⟩
  simp only [halfTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two, matrixRep]
  apply Complex.ext <;> simp
  ring

/-- Non-vacuity and non-degeneracy witness at positive length `N = 2`, positive scale
`κ = 1`, and spin `j = 1 / 2` (`n = 1`, energy `3 / 2`) using the concrete
`CharacterBasis` instance `chebyshevCharacterBasis`:
- `ChainLevel 2 1 (3 / 2)` holds and is realized by a nonzero `f : ClassSpace` in
  `InDomain (2 * 1)` via `chain_level_iff_class_eigenfunction`;
- every `ClassSpace` eigenfunction at eigenvalue `energy (2 * 1) 1 = 3 / 2` is a
  scalar multiple of `chebyshevCharacterBasis.basis 1` (`chain_simple_level`);
- `intrinsicKinetic 1` scales the spin-`1 / 2` character by `3 / 2`, and that
  character is strictly nonzero at the identity chain (`= 2 ≠ 0`);
- `marked_block_dimension` at `s = 2`, `m = 1` equals `4`. -/
theorem su2_chain_nonvacuity_witness :
    let B : CharacterBasis := chebyshevCharacterBasis
    energy ((2 : ℕ) * (1 : ℝ)) 1 = 3 / 2 ∧
      ChainLevel 2 1 (3 / 2) ∧
      (∃ f : ClassSpace, f ≠ 0 ∧ InDomain ((2 : ℕ) * (1 : ℝ)) (B.basis.repr f) ∧
        ∀ n, hamiltonian ((2 : ℕ) * (1 : ℝ)) (B.basis.repr f) n =
          ((3 / 2 : ℝ) : ℂ) * B.basis.repr f n) ∧
      (∀ f : ClassSpace,
        (∀ n, hamiltonian ((2 : ℕ) * (1 : ℝ)) (B.basis.repr f) n =
          (energy ((2 : ℕ) * (1 : ℝ)) 1 : ℂ) * B.basis.repr f n) →
        f = (B.basis.repr f 1) • B.basis 1) ∧
      (∀ x : Links UnitQuaternion 2,
        intrinsicKinetic 1 (fun y => (character 1 (hol y).val.re : ℂ)) x =
          ((3 / 2 : ℝ) : ℂ) * (character 1 (hol x).val.re : ℂ)) ∧
      ((character 1 (hol (fun _ : Fin 2 => (1 : UnitQuaternion))).val.re : ℂ) = 2 ∧
        (character 1 (hol (fun _ : Fin 2 => (1 : UnitQuaternion))).val.re : ℂ) ≠ 0) ∧
      Module.finrank ℂ (markedSolutions ℂ 2 (energy 2 1)) = 4 := by
  intro B
  have hE : energy ((2 : ℕ) * (1 : ℝ)) 1 = 3 / 2 := by
    unfold energy
    norm_num
  have hL : ChainLevel 2 1 (3 / 2) := (chain_levels 2 1 (3 / 2)).2 ⟨1, by norm_num⟩
  have hClass := (chain_level_iff_class_eigenfunction B 2 1 (3 / 2)).1 hL
  have hSimple : ∀ f : ClassSpace,
      (∀ n, hamiltonian ((2 : ℕ) * (1 : ℝ)) (B.basis.repr f) n =
        (energy ((2 : ℕ) * (1 : ℝ)) 1 : ℂ) * B.basis.repr f n) →
      f = (B.basis.repr f 1) • B.basis 1 := fun f hf =>
    chain_simple_level B (by norm_num : 0 < 2) (by norm_num : (0 : ℝ) < 1) f 1 hf
  have hIntr : ∀ x : Links UnitQuaternion 2,
      intrinsicKinetic 1 (fun y => (character 1 (hol y).val.re : ℂ)) x =
        ((3 / 2 : ℝ) : ℂ) * (character 1 (hol x).val.re : ℂ) := by
    intro x
    have h1 := intrinsic_character_energy (N := 2) 1 1 x
    rw [hE] at h1
    exact h1
  have hVal : (character 1 (hol (fun _ : Fin 2 => (1 : UnitQuaternion))).val.re : ℂ) = 2 := by
    rw [hol_one]
    unfold character
    simp [Polynomial.Chebyshev.U_one]
  have hDim : Module.finrank ℂ (markedSolutions ℂ 2 (energy 2 1)) = 4 := by
    simpa using marked_block_dimension (s := 2) (by norm_num) 1
  exact ⟨hE, hL, hClass, hSimple, hIntr, ⟨hVal, by rw [hVal]; norm_num⟩, hDim⟩

/-! ## 2. Degeneracies at `N = 0` and `κ = 0` (`Framed 0`, `chain_zero_scale`, `chain_simple_level`) -/

/-- The central element `-1` in `UnitQuaternion`. -/
def negOneQuat : UnitQuaternion :=
  ⟨-1, (unitQuaternion_mem_iff _).2 (by simp [Quaternion.normSq_def'])⟩

/-- On an empty chain (`N = 0`), `(dressed, relative)` fails to be surjective onto
`UnitQuaternion × UnitQuaternion` because `dressed z = relative z` (`empty_chain`),
so `(1, -1)` is never attained (explaining why `T001_220`'s `factors_iff` proof of
`framed_tied_functions` uses `n + 1` to build a right-inverse section onto `G × G`,
since at `N = 0` the image of `(dressed, relative)` lies in the diagonal and no right
inverse exists onto `G × G` for nontrivial `G`).
Moreover, whenever `(N : ℝ) * κ = 0` (e.g., `N = 0` or `κ = 0`), `chain_zero_scale`
collapses the spectrum to `{0}` and `chain_simple_level` fails on `B.basis 1`. -/
theorem zero_length_and_zero_scale_degeneracies (N : ℕ) (κ : ℝ) (h0 : (N : ℝ) * κ = 0) :
    let B : CharacterBasis := chebyshevCharacterBasis
    (¬ ∃ z : Framed UnitQuaternion 0, (dressed z, relative z) = (1, negOneQuat)) ∧
      (∀ E : ℝ, ChainLevel N κ E ↔ E = 0) ∧
      ((∀ n, hamiltonian ((N : ℝ) * κ) (B.basis.repr (B.basis 1)) n =
        (energy ((N : ℝ) * κ) 0 : ℂ) * B.basis.repr (B.basis 1) n) ∧
        B.basis 1 ≠ (B.basis.repr (B.basis 1) 0) • B.basis 0) := by
  intro B
  refine ⟨?_, (chain_zero_scale N κ h0).2, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    have h1 : dressed z = 1 := congrArg Prod.fst hz
    have h2 : relative z = negOneQuat := congrArg Prod.snd hz
    have heq : (1 : UnitQuaternion) = negOneQuat := by
      rw [← h1, (empty_chain z.1 z.1 z).2.2, h2]
    have hre := congrArg (fun q : UnitQuaternion => q.val.re) heq
    norm_num [negOneQuat] at hre
  · intro n
    simp [hamiltonian, energy, h0]
  · have h01 : B.basis.repr (B.basis 1) 0 = 0 := by
      simp [B.basis.repr_self, lp.single_apply]
    rw [h01, zero_smul]
    intro hzero
    have h11 : B.basis.repr (B.basis 1) 1 = 1 := by
      simp [B.basis.repr_self, lp.single_apply]
    have h10 : B.basis.repr (B.basis 1) 1 = 0 := by
      rw [hzero, map_zero]
      rfl
    exact one_ne_zero (h11.symm.trans h10)

/-! ## 3. Sharpness of `0 < s` and `[Nontrivial V]` in the marked sequence model -/

/-- At `s = 0`, `markedSolutions ℂ 0 0 = ⊤` is infinite-dimensional, so:
1. the constant sequence `a ≡ 1` lies in `markedSolutions ℂ 0 (energy 0 0)` with
   `a 1 ≠ 0` and `¬ MarkedDomain 0 a` (refuting `markedSolution_support` and
   `markedSolutions_in_domain` at `s = 0`);
2. `Module.finrank ℂ (markedSolutions ℂ 0 (energy 0 0)) = 0 ≠ (0 + 1) ^ 2`
   (refuting `marked_block_dimension` at `s = 0`);
3. for `V = PUnit`, `[Nontrivial V]` fails and the biconditional of `marked_levels`
   fails at `s = 1, E = 0`. -/
theorem marked_zero_scale_and_trivial_space_sharp :
    let a : MarkedCoefficients ℂ := fun _ _ => 1
    (a ∈ markedSolutions ℂ 0 (energy 0 0) ∧ a 1 ≠ 0 ∧ ¬ MarkedDomain 0 a) ∧
      (markedSolutions ℂ 0 (energy 0 0) = ⊤ ∧
        ¬ Module.Finite ℂ (markedSolutions ℂ 0 (energy 0 0)) ∧
        Module.finrank ℂ (markedSolutions ℂ 0 (energy 0 0)) = 0 ∧
        Module.finrank ℂ (markedSolutions ℂ 0 (energy 0 0)) ≠ (0 + 1) ^ 2) ∧
      (¬ (∃ b : MarkedCoefficients PUnit,
          MarkedDomain 1 b ∧ b ≠ 0 ∧ b ∈ markedSolutions PUnit 1 0) ∧
        (∃ n : ℕ, (0 : ℝ) = energy 1 n)) := by
  intro a
  have ha_mem : a ∈ markedSolutions ℂ 0 (energy 0 0) := by
    intro n i
    simp [energy]
  have ha1 : a 1 ≠ 0 := by
    intro h
    have h0 := congrFun h (0, 0)
    simp [a] at h0
  have ha_not_dom : ¬ MarkedDomain 0 a := by
    intro hdom
    have hsum : Summable (fun n : ℕ => ∑ _i : MarkedEntry n, (1 : ℝ)) := by
      simpa [MarkedSummable, a] using hdom.1
    have htend : Filter.Tendsto (fun n : ℕ => ∑ _i : MarkedEntry n, (1 : ℝ))
        Filter.atTop (nhds 0) := hsum.tendsto_atTop_zero
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ ∑ _i : MarkedEntry n, (1 : ℝ) := by
      intro n
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, mul_one, MarkedEntry]
      have : (1 : ℕ) ≤ (n + 1) * (n + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' htend hge
    linarith
  have htop : markedSolutions ℂ 0 (energy 0 0) = ⊤ := by
    ext b
    simp only [Submodule.mem_top, iff_true]
    intro n i
    simp [energy]
  have hinf : ¬ Module.Finite ℂ (MarkedCoefficients ℂ) := by
    intro hfin
    have hli : LinearIndependent ℂ (fun m : ℕ =>
        (Pi.single m (fun _ : MarkedEntry m => (1 : ℂ)) : MarkedCoefficients ℂ)) := by
      rw [linearIndependent_iff']
      intro s g hsum m hm
      have hval := congrFun (congrFun hsum m) (0, 0)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hval
      rw [Finset.sum_eq_single m] at hval
      · simpa [Pi.single_eq_same] using hval
      · intro k _ hkm
        simp [Pi.single_eq_of_ne (Ne.symm hkm)]
      · intro hm'
        exact (hm' hm).elim
    have hle := hli.cardinal_le_rank
    have hlt := Module.rank_lt_aleph0 ℂ (MarkedCoefficients ℂ)
    rw [Cardinal.mk_nat] at hle
    exact not_lt_of_ge hle hlt
  have hinf_sol : ¬ Module.Finite ℂ (markedSolutions ℂ 0 (energy 0 0)) := by
    intro hfin
    rw [htop] at hfin
    exact hinf (Module.Finite.equiv (Submodule.topEquiv :
      (⊤ : Submodule ℂ (MarkedCoefficients ℂ)) ≃ₗ[ℂ] MarkedCoefficients ℂ))
  have hfinrank_top : Module.finrank ℂ (markedSolutions ℂ 0 (energy 0 0)) = 0 := by
    rw [htop]
    rw [LinearEquiv.finrank_eq (Submodule.topEquiv : (⊤ : Submodule ℂ (MarkedCoefficients ℂ)) ≃ₗ[ℂ] MarkedCoefficients ℂ)]
    exact Module.finrank_of_not_finite hinf
  refine ⟨⟨ha_mem, ha1, ha_not_dom⟩, ⟨htop, hinf_sol, hfinrank_top, by omega⟩, ?_, ⟨0, by simp [energy]⟩⟩
  rintro ⟨b, _, hne, _⟩
  exact hne (Subsingleton.elim b 0)

/-! ## 4. Negative scale `s = -1`: `energy (-1)` remains injective and unbounded below -/

/-- At negative scale `s = -1`, `energy (-1)` is strictly decreasing (`StrictAnti`),
so solutions in `markedSolutions ℂ (-1) (energy (-1) m)` are still supported on block
`m` alone (contrasting with the `s = 0` failure in `marked_zero_scale_and_trivial_space_sharp`:
at `s = -1`, injectivity and single-block support still hold, so `0 < s` is stronger
than needed for block support alone), and `marked_levels` yields negative eigenvalues
unbounded below. -/
theorem negative_scale_injective_and_unbounded_below :
    StrictAnti (energy (-1)) ∧
      (∀ (m : ℕ) (a : MarkedCoefficients ℂ),
        a ∈ markedSolutions ℂ (-1) (energy (-1) m) → ∀ n ≠ m, a n = 0) ∧
      (∀ M : ℝ, ∃ E : ℝ, E < M ∧
        ∃ a : MarkedCoefficients ℂ, MarkedDomain (-1) a ∧ a ≠ 0 ∧ a ∈ markedSolutions ℂ (-1) E) := by
  have hanti : StrictAnti (energy (-1)) := by
    intro m n hmn
    have hm : (m : ℝ) < n := Nat.cast_lt.mpr hmn
    unfold energy
    nlinarith
  refine ⟨hanti, ?_, ?_⟩
  · intro m a ha n hn
    funext i
    change a n i = 0
    by_contra h
    exact hn (hanti.injective (Complex.ofReal_inj.mp (smul_left_injective ℂ h (ha n i))))
  · intro M
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (-4 * M))
    refine ⟨energy (-1) n, ?_, (marked_levels (V := ℂ) (-1) (energy (-1) n)).2 ⟨n, rfl⟩⟩
    have hn1 : -4 * M < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
    unfold energy
    nlinarith

/-! ## 5. Sharpness of `hL : Quaternion.normSq L.prod = 1` in `chainKinetic_character` -/

/-- On the single-element non-unit list `L = [(2 : Quaternion ℝ)]` (`normSq L.prod = 4 ≠ 1`),
`chainKinetic 1` applied to `character 2` evaluates to `24`, whereas
`energy (L.length * 1) 2 * character 2 L.prod.re = 2 * 15 = 30 ≠ 24`. Thus the unit-norm
hypothesis (`hL : Quaternion.normSq L.prod = 1` in `chainKinetic_character` and
`chainKinetic_polynomial`, and `hab : Quaternion.normSq (a * b) = 1` in `cut_casimir`)
cannot be dropped from those universally quantified theorems. -/
theorem chainKinetic_character_normSq_sharp :
    let L : List (Quaternion ℝ) := [(2 : Quaternion ℝ)]
    Quaternion.normSq L.prod = 4 ∧
      chainKinetic 1 (fun M => character 2 M.prod.re) L = 24 ∧
      energy ((L.length : ℝ) * 1) 2 * character 2 L.prod.re = 30 ∧
      chainKinetic 1 (fun M => character 2 M.prod.re) L ≠
        energy ((L.length : ℝ) * 1) 2 * character 2 L.prod.re := by
  intro L
  have hLprod : L.prod = (2 : Quaternion ℝ) := by simp [L]
  have h2 : (2 : Quaternion ℝ) = ⟨2, 0, 0, 0⟩ := by
    rw [show (2 : Quaternion ℝ) = 1 + 1 by norm_num]
    ext <;> simp; norm_num
  have hnorm : Quaternion.normSq L.prod = 4 := by
    rw [hLprod, h2, Quaternion.normSq_def']
    norm_num
  have hU2 : (U ℝ (2 : ℤ) : ℝ[X]) = 4 * X ^ 2 - 1 := by
    simp [Polynomial.Chebyshev.U_two]
  have hval : chainKinetic 1 (fun M => character 2 M.prod.re) L = 24 := by
    unfold chainKinetic
    simp only [L, List.length_singleton, Fin.sum_univ_one, smul_eq_mul, Fin.sum_univ_three]
    have hmv : ∀ u : Fin 3, ∀ t : ℝ,
        (movedLinks [(2 : Quaternion ℝ)] 0 u t).prod =
          (1 : Quaternion ℝ) * axisRotation u t * (2 : Quaternion ℝ) := by
      intro u t
      simpa using movedLinks_prod [(2 : Quaternion ℝ)] 0 u t
    have hre : ∀ u : Fin 3, ∀ t : ℝ,
        (movedLinks [(2 : Quaternion ℝ)] 0 u t).prod.re =
          Real.cos (t / 2) * 2 - Real.sin (t / 2) * 0 := by
      intro u t
      rw [hmv u t, rotation_halftrace]
      have hba : ((2 : Quaternion ℝ) * 1).re = 2 := by rw [mul_one, h2]
      have hcomp : axisComponent ((2 : Quaternion ℝ) * 1) u = 0 := by
        rw [mul_one, h2]
        fin_cases u <;> simp [axisComponent]
      rw [hba, hcomp]
    have hderiv : ∀ u : Fin 3,
        deriv (deriv (fun t : ℝ => character 2 (movedLinks [(2 : Quaternion ℝ)] 0 u t).prod.re)) 0 = -8 := by
      intro u
      have hfun : (fun t : ℝ => character 2 (movedLinks [(2 : Quaternion ℝ)] 0 u t).prod.re) =
          fun t : ℝ => (U ℝ (2 : ℤ)).eval (Real.cos (t / 2) * 2 - Real.sin (t / 2) * 0) := by
        funext t
        rw [character, hre u t]
        rfl
      rw [hfun, polynomial_trig_second, hU2]
      have hd1 : (4 * X ^ 2 - 1 : ℝ[X]).derivative = 8 * X := by
        simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_ofNat, Polynomial.derivative_one, Polynomial.derivative_X,
          Nat.cast_ofNat, Polynomial.C_ofNat]
        norm_num
        ring
      have hd2 : (8 * X : ℝ[X]).derivative = 8 := by
        simp
      rw [hd1, hd2]
      norm_num
    rw [hderiv 0, hderiv 1, hderiv 2]
    norm_num
  have hrhs : energy ((L.length : ℝ) * 1) 2 * character 2 L.prod.re = 30 := by
    have hre2 : L.prod.re = 2 := by rw [hLprod, h2]
    have hchar2 : character 2 2 = 15 := by
      change (U ℝ (2 : ℤ)).eval 2 = 15
      rw [hU2]
      norm_num
    simp only [L, List.length_singleton, Nat.cast_one, energy, hre2, hchar2]
    norm_num
  exact ⟨hnorm, hval, hrhs, by rw [hval, hrhs]; norm_num⟩

/-! ## 6. Totalized `deriv` junk-value probe on non-smooth `TiedInvariant` functions -/

section DirichletProbe
open scoped Classical

/-- Dirichlet indicator of rational traces on `[-1, 1]`. -/
def dirichletTrace (s : TraceInterval) : ℂ :=
  if ∃ q : ℚ, (q : ℝ) = s.val then 1 else 0

/-- Non-constant, `TiedInvariant` function on `Links UnitQuaternion 1` factoring through
`dirichletTrace ∘ halfTrace ∘ hol`. -/
def dirichletChain (x : Links UnitQuaternion 1) : ℂ :=
  dirichletTrace (halfTrace (hol x))

lemma dirichlet_trig_not_differentiableAt {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (t₀ : ℝ) :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ => if ∃ q : ℚ, (q : ℝ) = Real.cos (t / 2) * a - Real.sin (t / 2) * b then (1 : ℂ) else 0)
      t₀ := by
  intro hdiff
  let s : ℝ → ℝ := fun t => Real.cos (t / 2) * a - Real.sin (t / 2) * b
  let g : ℝ → ℂ := fun t => if ∃ q : ℚ, (q : ℝ) = s t then (1 : ℂ) else 0
  have hcont : ContinuousAt g t₀ := hdiff.continuousAt
  have hs_cont : Continuous s := by
    unfold s
    fun_prop
  have hball := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  rcases hball with ⟨δ, hδ_pos, hδ⟩
  have hnonconst : ∃ t₁ ∈ Set.Ioo (t₀ - δ) (t₀ + δ), s t₁ ≠ s t₀ := by
    by_contra hall
    push Not at hall
    have hEqOn : Set.EqOn s (fun _ => s t₀) (Set.Ioo (t₀ - δ) (t₀ + δ)) := fun t ht => hall t ht
    have hnhds : s =ᶠ[nhds t₀] (fun _ => s t₀) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hEqOn
    have hr : ∀ t : ℝ, HasDerivAt (fun r : ℝ => r / 2) (1 / 2) t :=
      fun t => (hasDerivAt_id t).div_const 2
    have hv : ∀ t : ℝ, HasDerivAt s
        ((-Real.sin (t / 2) * (1 / 2)) * a - (Real.cos (t / 2) * (1 / 2)) * b) t :=
      fun t => (((hr t).cos).mul_const a).sub (((hr t).sin).mul_const b)
    have hd1 : deriv s t₀ = 0 := by
      rw [hnhds.deriv_eq, deriv_const]
    have hderiv_eq : deriv s = fun t =>
        (-Real.sin (t / 2) * (1 / 2)) * a - (Real.cos (t / 2) * (1 / 2)) * b := by
      funext t
      exact (hv t).deriv
    have hd1_val : (-Real.sin (t₀ / 2) * (1 / 2)) * a - (Real.cos (t₀ / 2) * (1 / 2)) * b = 0 := by
      simpa [hderiv_eq] using hd1
    have hnhds' : deriv s =ᶠ[nhds t₀] (fun _ => (0 : ℝ)) := by
      filter_upwards [Filter.EventuallyEq.deriv hnhds] with t ht
      simpa [deriv_const] using ht
    have hd2 : deriv (deriv s) t₀ = 0 := by
      rw [hnhds'.deriv_eq, deriv_const]
    have hv2 : HasDerivAt (deriv s)
        ((-(Real.cos (t₀ / 2) * (1 / 2)) * (1 / 2)) * a -
          (-(Real.sin (t₀ / 2) * (1 / 2)) * (1 / 2)) * b) t₀ := by
      rw [hderiv_eq]
      convert (((((hr t₀).sin).neg.mul_const (1 / 2)).mul_const a).sub
        ((((hr t₀).cos).mul_const (1 / 2)).mul_const b)) using 1
      ring
    have hd2_val : (-(Real.cos (t₀ / 2) * (1 / 2)) * (1 / 2)) * a -
        (-(Real.sin (t₀ / 2) * (1 / 2)) * (1 / 2)) * b = 0 := by
      rw [← hv2.deriv]
      exact hd2
    have hsc : Real.sin (t₀ / 2) ^ 2 + Real.cos (t₀ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hsq : a ^ 2 + b ^ 2 = 0 := by
      have h1 : Real.sin (t₀ / 2) * a + Real.cos (t₀ / 2) * b = 0 := by linarith
      have h2 : Real.cos (t₀ / 2) * a - Real.sin (t₀ / 2) * b = 0 := by linarith
      nlinarith [sq_nonneg (Real.sin (t₀ / 2) * a + Real.cos (t₀ / 2) * b),
        sq_nonneg (Real.cos (t₀ / 2) * a - Real.sin (t₀ / 2) * b)]
    rcases hab with ha | hb
    · exact ha (by nlinarith [sq_nonneg a, sq_nonneg b])
    · exact hb (by nlinarith [sq_nonneg a, sq_nonneg b])
  rcases hnonconst with ⟨t₁, ht₁_mem, hs_ne⟩
  have hdist_sub : ∀ t ∈ Set.uIcc t₀ t₁, dist t t₀ < δ := by
    intro t ht
    rw [Real.dist_eq, abs_lt]
    rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor <;> linarith [ht₁_mem.1, ht₁_mem.2]
    · constructor <;> linarith [ht₁_mem.1, ht₁_mem.2]
  have hrat_irrat : ∃ t_r ∈ Set.uIcc t₀ t₁, ∃ t_i ∈ Set.uIcc t₀ t₁,
      (∃ q : ℚ, (q : ℝ) = s t_r) ∧ ¬ (∃ q : ℚ, (q : ℝ) = s t_i) := by
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      obtain ⟨w, hw_irr, hw1, hw2⟩ := exists_irrational_btwn hlt
      have hIcc : Set.Icc (s t₁) (s t₀) ⊆ s '' Set.uIcc t₀ t₁ := by
        rw [Set.uIcc_comm]
        exact Set.Icc_subset_uIcc.trans (intermediate_value_uIcc hs_cont.continuousOn)
      obtain ⟨t_r, htr_mem, htr_eq⟩ := hIcc ⟨le_of_lt hq1, le_of_lt hq2⟩
      obtain ⟨t_i, hti_mem, hti_eq⟩ := hIcc ⟨le_of_lt hw1, le_of_lt hw2⟩
      refine ⟨t_r, htr_mem, t_i, hti_mem, ⟨q, htr_eq.symm⟩, ?_⟩
      rintro ⟨q', hq'⟩
      exact hw_irr ⟨q', hq'.trans hti_eq⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      obtain ⟨w, hw_irr, hw1, hw2⟩ := exists_irrational_btwn hgt
      have hIcc : Set.Icc (s t₀) (s t₁) ⊆ s '' Set.uIcc t₀ t₁ :=
        Set.Icc_subset_uIcc.trans (intermediate_value_uIcc hs_cont.continuousOn)
      obtain ⟨t_r, htr_mem, htr_eq⟩ := hIcc ⟨le_of_lt hq1, le_of_lt hq2⟩
      obtain ⟨t_i, hti_mem, hti_eq⟩ := hIcc ⟨le_of_lt hw1, le_of_lt hw2⟩
      refine ⟨t_r, htr_mem, t_i, hti_mem, ⟨q, htr_eq.symm⟩, ?_⟩
      rintro ⟨q', hq'⟩
      exact hw_irr ⟨q', hq'.trans hti_eq⟩
  rcases hrat_irrat with ⟨t_r, htr_mem, t_i, hti_mem, hrat, hirrat⟩
  have h1 : dist (g t_r) (g t₀) < 1 / 2 := hδ (hdist_sub t_r htr_mem)
  have h2 : dist (g t_i) (g t₀) < 1 / 2 := hδ (hdist_sub t_i hti_mem)
  have hgr : g t_r = 1 := ite_eq_left hrat
  have hgi : g t_i = 0 := ite_eq_right hirrat
  have htri : dist (g t_r) (g t_i) < 1 := by
    calc
      dist (g t_r) (g t_i) ≤ dist (g t_r) (g t₀) + dist (g t₀) (g t_i) := dist_triangle _ _ _
      _ = dist (g t_r) (g t₀) + dist (g t_i) (g t₀) := by rw [dist_comm (g t₀) (g t_i)]
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  rw [hgr, hgi, dist_zero_right, norm_one] at htri
  linarith

/-- Totalized `deriv` boundary probe: `dirichletChain` is `TiedInvariant` and non-constant
(taking values `1` at `hol = 1` and `0` at `halfTrace (hol) = 1 / √2`), yet satisfies
`intrinsicKinetic κ dirichletChain x = 0` for all `κ : ℝ` and all `x : Links UnitQuaternion 1`
because `intrinsicKinetic` uses Mathlib's totalized `deriv` (`0` on non-differentiable curves).
This confirms that regularity/differentiability along link-rotation paths or
character-basis/`InDomain` restriction is needed when interpreting the kernel of
`intrinsicKinetic` (`TiedInvariant` alone does not exclude totalized-`deriv` kernel artifacts;
`dirichletChain` is discontinuous, so excluding mere `Continuous` would require a separate
continuous nowhere-differentiable witness). -/
theorem totalized_deriv_nonsmooth_tied_invariant :
    TiedInvariant dirichletChain ∧
      (∃ x₀ x₁ : Links UnitQuaternion 1, dirichletChain x₀ = 1 ∧ dirichletChain x₁ = 0) ∧
      ∀ (κ : ℝ) (x : Links UnitQuaternion 1), intrinsicKinetic κ dirichletChain x = 0 := by
  have htied : TiedInvariant dirichletChain := by
    intro a ha x
    unfold dirichletChain
    have hconj : halfTrace (hol (act a x)) = halfTrace (hol x) := by
      rw [hol_act, ha]
      exact halfTrace_conj (a (Fin.last 1)) (hol x)
    rw [hconj]
  have hnonconst : ∃ x₀ x₁ : Links UnitQuaternion 1,
      dirichletChain x₀ = 1 ∧ dirichletChain x₁ = 0 := by
    have hs2_mem : (1 / Real.sqrt 2 : ℝ) ∈ TraceInterval := by
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      constructor
      · linarith [div_pos zero_lt_one hpos]
      · exact (div_le_one hpos).mpr hge1
    refine ⟨fun _ => 1, fun _ => halfTraceSection ⟨1 / Real.sqrt 2, hs2_mem⟩, ?_, ?_⟩
    · have h1 : (halfTrace (hol (fun _ : Fin 1 => (1 : UnitQuaternion)))).val = 1 := by
        rw [hol_one]
        rfl
      unfold dirichletChain dirichletTrace
      rw [h1]
      have : ∃ q : ℚ, (q : ℝ) = 1 := ⟨1, by norm_num⟩
      simp [this]
    · have h2 : (halfTrace (hol (fun _ : Fin 1 => halfTraceSection ⟨1 / Real.sqrt 2, hs2_mem⟩))).val =
          1 / Real.sqrt 2 := by
        have hhol : hol (fun _ : Fin 1 => halfTraceSection ⟨1 / Real.sqrt 2, hs2_mem⟩) =
            halfTraceSection ⟨1 / Real.sqrt 2, hs2_mem⟩ := by
          change halfTraceSection ⟨1 / Real.sqrt 2, hs2_mem⟩ * 1 = _
          exact mul_one _
        rw [hhol, halfTrace_section]
      unfold dirichletChain dirichletTrace
      rw [h2]
      have hirr : ¬ ∃ q : ℚ, (q : ℝ) = 1 / Real.sqrt 2 := by
        rintro ⟨q, hq⟩
        have hq' : (q : ℝ) * Real.sqrt 2 = 1 := by
          have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          field_simp [hne] at hq
          linarith
        have hqne : q ≠ 0 := by
          intro h0
          rw [h0] at hq'
          norm_num at hq'
        have hirr2 : Irrational (Real.sqrt 2) := irrational_sqrt_two
        apply hirr2
        refine ⟨q⁻¹, ?_⟩
        have hqneR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hqne
        rw [Rat.cast_inv]
        field_simp [hqneR]
        linarith
      exact ite_eq_right hirr
  refine ⟨htied, hnonconst, ?_⟩
  intro κ x
  unfold intrinsicKinetic
  simp only [Fin.sum_univ_one]
  have hzero : ∀ u : Fin 3, deriv (deriv (fun t : ℝ => dirichletChain (turnLink x 0 u t))) 0 = 0 := by
    intro u
    have hfun : (fun t : ℝ => dirichletChain (turnLink x 0 u t)) =
        fun t : ℝ => if ∃ q : ℚ, (q : ℝ) =
          Real.cos (t / 2) * (x 0).val.re - Real.sin (t / 2) * axisComponent (x 0).val u
        then (1 : ℂ) else 0 := by
      funext t
      unfold dirichletChain dirichletTrace halfTrace
      have hhol : (hol (turnLink x 0 u t)).val.re =
          Real.cos (t / 2) * (x 0).val.re - Real.sin (t / 2) * axisComponent (x 0).val u := by
        have h1 : (hol (turnLink x 0 u t)).val = (1 : Quaternion ℝ) * axisRotation u t * (x 0).val := by
          change (axisRotation u t * (x 0).val) * 1 = _
          simp
        rw [h1, rotation_halftrace, mul_one]
      simp only [hhol]
    rw [hfun]
    by_cases hab : (x 0).val.re ≠ 0 ∨ axisComponent (x 0).val u ≠ 0
    · have hd0 : deriv (fun t : ℝ => if ∃ q : ℚ, (q : ℝ) =
          Real.cos (t / 2) * (x 0).val.re - Real.sin (t / 2) * axisComponent (x 0).val u
          then (1 : ℂ) else 0) = fun _ => 0 := by
        funext t
        exact deriv_zero_of_not_differentiableAt (dirichlet_trig_not_differentiableAt hab t)
      rw [hd0]
      simp
    · push Not at hab
      simp only [hab.1, hab.2, mul_zero, sub_zero]
      simp
  simp [hzero]

end DirichletProbe

end
end LeanHEP.Topics.StrongCP.Audits.R001_220
