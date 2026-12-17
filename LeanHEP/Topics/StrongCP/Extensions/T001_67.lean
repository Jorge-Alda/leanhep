/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_38
import LeanHEP.Topics.StrongCP.Extensions.T001_59

/-!
# Winding reversal, ordinary parity and transported parity (T001-67)

Ai:2024cnp#CLAIM-07, arXiv:2404.16026v2, `reply_to_recents.tex`, L137–141.
We test the last inference of the argument in a discrete model. Winding reversal
means P U P = U⁻¹. It does not generally mean P U = −U P. An energy eigenstate
in a fixed sector is a joint eigenvector of H and U.

* P sends θ to −θ. Outside πℤ there is no ordinary parity eigenvector in that
  sector. If H commutes with P, each joint eigenvector has an orthogonal partner
  at the same energy in the opposite sector.
* At θ ∈ πℤ, for a simple joint eigenline, ordinary parity is equivalent to
  [H,P] vanishing on the state. If H commutes with P, a joint eigenspace
  contains a state of indefinite parity exactly when both signs occur in it.
* Removing a shift also transports the symmetry operator. We distinguish that
  operator from ordinary parity by its winding law and by its explicit phase
  on a winding orbit. Energy simplicity is sufficient for a commuting symmetry
  to act by a scalar. Degeneracy alone does not determine the answer.

The Hamiltonians here are symmetric linear maps defined on the whole space.
No four-dimensional gauge-orbit derivatives, physical domain, or identification
of the gauge and translation angles are derived.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: Ultra
-/

namespace LeanHEP.Topics.StrongCP.WindingParity

open CommonBlochAngle Complex
open scoped InnerProductSpace ComplexConjugate

noncomputable section

def phase (θ : ℝ) : ℂ := Complex.exp (θ * I)

lemma phase_ne (θ : ℝ) : phase θ ≠ 0 := Complex.exp_ne_zero _

lemma phase_neg (θ : ℝ) : phase (-θ) = (phase θ)⁻¹ := by
  simp [phase, Complex.exp_neg]

lemma phase_real_iff (θ : ℝ) :
    phase θ = phase (-θ) ↔ ∃ n : ℤ, θ = n * Real.pi := by
  simp only [phase, Complex.ofReal_neg, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, Complex.ofReal_injective ?_⟩
    push_cast
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination hn / 2
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {H U P Q : V →ₗ[ℂ] V} {v : V} {E : ℂ} {θ : ℝ}

/-- The reversal law is written without an inverse. It supplies both inverse
identities for U below, even without finite dimensionality. -/
structure Model (H U P : V →ₗ[ℂ] V) : Prop where
  symmetric : H.IsSymmetric
  shift : PreservesInner U
  parity : PreservesInner P
  invol : ∀ x, P (P x) = x
  reverse : ∀ x, U (P (U x)) = P x
  commute : ∀ x, H (U x) = U (H x)

theorem shift_inverse (m : Model H U P) (x : V) :
    P (U (P (U x))) = x ∧ U (P (U (P x))) = x := by
  simp only [m.reverse, m.invol, and_self]

def Definite (P : V →ₗ[ℂ] V) (x : V) : Prop := ∃ c : ℂ, P x = c • x

lemma sign_iff (hp : ∀ x, P (P x) = x) (hv : v ≠ 0) :
    Definite P v ↔ P v = v ∨ P v = -v := by
  constructor
  · rintro ⟨c, hc⟩
    have hc2 : c * c = 1 := by
      apply smul_left_injective ℂ hv
      dsimp only
      rw [mul_smul, ← hc, ← map_smul, ← hc, hp, one_smul]
    rcases mul_self_eq_one_iff.mp hc2 with rfl | rfl
    · exact .inl (by simpa using hc)
    · exact .inr (by simpa using hc)
  · rintro (h | h)
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩

lemma parity_ne (m : Model H U P) (hv : v ≠ 0) : P v ≠ 0 :=
  fun h => hv (by rw [← m.invol v, h, map_zero])

/-- Reversal pairs opposite phases whether or not parity preserves energy. -/
theorem opposite (m : Model H U P) (hu : U v = phase θ • v) :
    U (P v) = phase (-θ) • P v := by
  rw [phase_neg, eq_inv_smul_iff₀ (phase_ne θ), ← map_smul, ← map_smul, ← hu, m.reverse]

theorem necessary_angle (m : Model H U P) (hv : v ≠ 0) (hu : U v = phase θ • v)
    (hp : Definite P v) : ∃ n : ℤ, θ = n * Real.pi := by
  apply (phase_real_iff θ).mp
  apply smul_left_injective ℂ (parity_ne m hv)
  dsimp only
  rw [← opposite m hu]
  obtain ⟨c, hc⟩ := hp
  rw [hc, map_smul, hu, smul_comm]

/-- At generic angles commutation with parity forces a degeneracy across sectors.
Here it suffices to check the commutator on the vector under consideration. -/
theorem orthogonal_partner (m : Model H U P) (hv : v ≠ 0)
    (hH : H v = E • v) (hu : U v = phase θ • v) (hc : H (P v) = P (H v))
    (hθ : ¬ ∃ n : ℤ, θ = n * Real.pi) :
    ¬ Definite P v ∧ P v ≠ 0 ∧ H (P v) = E • P v ∧
    U (P v) = phase (-θ) • P v ∧ ⟪v, P v⟫_ℂ = 0 :=
  ⟨fun h => hθ (necessary_angle m hv hu h), parity_ne m hv, by rw [hc, hH, map_smul],
    opposite m hu, inner_eq_zero_of_phase_ne m.shift hu (opposite m hu)
      (mt (phase_real_iff θ).mp hθ)⟩

/-- Simplicity within the specified sector need not mean simplicity in the full space. -/
def SimpleAt (H U : V →ₗ[ℂ] V) (E : ℂ) (θ : ℝ) (v : V) : Prop :=
  ∀ w, H w = E • w → U w = phase θ • w → ∃ c : ℂ, w = c • v

/-- Exact criterion under joint simplicity. If H commutes with P everywhere,
only θ ∈ πℤ remains to be tested. -/
theorem simple_iff (m : Model H U P) (hv : v ≠ 0) (hH : H v = E • v)
    (hu : U v = phase θ • v) (hs : SimpleAt H U E θ v) :
    Definite P v ↔ (∃ n : ℤ, θ = n * Real.pi) ∧ H (P v) = P (H v) := by
  constructor
  · intro hp
    refine ⟨necessary_angle m hv hu hp, ?_⟩
    obtain ⟨c, hc⟩ := hp
    rw [hc, map_smul, hH, map_smul, hc, smul_comm]
  · rintro ⟨hθ, hc⟩
    apply hs (P v)
    · rw [hc, hH, map_smul]
    · rw [opposite m hu, ← (phase_real_iff θ).mpr hθ]

/-- At fixed energy and a self-inverse phase, indefinite parity is equivalent
to coexistence of both signs. The vectors v ± Pv need no normalization here. -/
theorem mixed_iff (m : Model H U P) (hc : ∀ x, H (P x) = P (H x))
    (hθ : ∃ n : ℤ, θ = n * Real.pi) (E : ℂ) :
    (∃ x : V, x ≠ 0 ∧ H x = E • x ∧ U x = phase θ • x ∧ ¬ Definite P x) ↔
    (∃ y : V, y ≠ 0 ∧ H y = E • y ∧ U y = phase θ • y ∧ P y = y) ∧
    (∃ z : V, z ≠ 0 ∧ H z = E • z ∧ U z = phase θ • z ∧ P z = -z) := by
  constructor
  · rintro ⟨x, hx, hH, hu, hp⟩
    have hup : U (P x) = phase θ • P x := by
      rw [opposite m hu, ← (phase_real_iff θ).mpr hθ]
    rw [sign_iff m.invol hx] at hp
    refine ⟨⟨x + P x, ?_, ?_, ?_, ?_⟩, ⟨x - P x, ?_, ?_, ?_, ?_⟩⟩
    · exact fun h => hp (.inr (eq_neg_of_add_eq_zero_right h))
    · rw [map_add, hc, hH, map_smul, smul_add]
    · rw [map_add, hu, hup, smul_add]
    · rw [map_add, m.invol, add_comm]
    · exact fun h => hp (.inl (sub_eq_zero.mp h).symm)
    · rw [map_sub, hc, hH, map_smul, smul_sub]
    · rw [map_sub, hu, hup, smul_sub]
    · rw [map_sub, m.invol, neg_sub]
  · rintro ⟨⟨y, hy, hHy, huy, hpy⟩, ⟨z, hz, hHz, huz, hpz⟩⟩
    have hy2 : y + y ≠ 0 := by
      rw [← two_smul ℂ]
      exact smul_ne_zero two_ne_zero hy
    have hz2 : z + z ≠ 0 := by
      rw [← two_smul ℂ]
      exact smul_ne_zero two_ne_zero hz
    have he : P (y + z) = y - z := by rw [map_add, hpy, hpz, sub_eq_add_neg]
    have hn : y + z ≠ 0 := by
      intro h
      rw [h, map_zero] at he
      exact hy2 (by rwa [← sub_eq_zero.mp he.symm] at h)
    refine ⟨y + z, hn, by rw [map_add, hHy, hHz, smul_add],
      by rw [map_add, huy, huz, smul_add], ?_⟩
    rw [sign_iff m.invol hn, he]
    rintro (h | h)
    · exact hz2 (by linear_combination (norm := module) -h)
    · exact hy2 (by linear_combination (norm := module) h)

/-- Remove the common sector phase from the shift. -/
def untwist (U : V →ₗ[ℂ] V) (θ : ℝ) : V →ₗ[ℂ] V := (phase θ)⁻¹ • U

lemma untwist_fixed : untwist U θ v = v ↔ U v = phase θ • v :=
  inv_smul_eq_iff₀ (phase_ne θ)

/-- Reversing the rephased shift gives a modified relation for the physical U. -/
theorem twisted_law :
    (∀ x, untwist U θ (Q (untwist U θ x)) = Q x) ↔
    (∀ x, U (Q (U x)) = phase θ ^ 2 • Q x) := by
  simp only [untwist, LinearMap.smul_apply, map_smul, inv_smul_eq_iff₀ (phase_ne θ),
    sq, mul_smul]

theorem twisted_sector (ht : Model H (untwist U θ) Q) (hu : U v = phase θ • v) :
    U (Q v) = phase θ • Q v := by
  apply untwist_fixed.mp
  have he := ht.reverse v
  rwa [untwist_fixed.mpr hu] at he

/-- Twisted rather than ordinary parity can be a symmetry inside a generic sector. -/
theorem twisted_simple_iff (ht : Model H (untwist U θ) Q) (hH : H v = E • v)
    (hu : U v = phase θ • v) (hs : SimpleAt H U E θ v) :
    Definite Q v ↔ H (Q v) = Q (H v) := by
  constructor
  · rintro ⟨c, hc⟩
    rw [hc, map_smul, hH, map_smul, hc, smul_comm]
  · intro hc
    exact hs (Q v) (by rw [hc, hH, map_smul]) (twisted_sector ht hu)

/-- Transport the reference symmetry under a unitary change of variables. -/
def transport (R : V ≃ₗᵢ[ℂ] V) (P : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  R.toLinearEquiv.toLinearMap.comp (P.comp R.symm.toLinearEquiv.toLinearMap)

lemma transport_apply (R : V ≃ₗᵢ[ℂ] V) (P : V →ₗ[ℂ] V) (x : V) :
    transport R P (R x) = R (P x) := by
  change R (P (R.symm (R x))) = _
  rw [R.symm_apply_apply]

theorem transport_definite (R : V ≃ₗᵢ[ℂ] V) (P : V →ₗ[ℂ] V) (x : V) :
    Definite (transport R P) (R x) ↔ Definite P x := by
  simp only [Definite, transport_apply, ← map_smul, R.injective.eq_iff]

/-- If R intertwines both the Hamiltonian and the phase-removed shift,
the transported parity is the one to which the zero-sector analysis applies. -/
theorem transport_model {H₀ U₀ : V →ₗ[ℂ] V} (m : Model H₀ U₀ P) (R : V ≃ₗᵢ[ℂ] V)
    (hH : ∀ x, H (R x) = R (H₀ x)) (hU : ∀ x, U (R x) = phase θ • R (U₀ x)) :
    Model H (untwist U θ) (transport R P) ∧
    ((∀ x, H (transport R P x) = transport R P (H x)) ↔ (∀ x, H₀ (P x) = P (H₀ x))) := by
  have h (x : V) : untwist U θ (R x) = R (U₀ x) := by
    rw [untwist, LinearMap.smul_apply, hU, inv_smul_smul₀ (phase_ne θ)]
  constructor
  · constructor
    · intro x y
      obtain ⟨x, rfl⟩ := R.surjective x
      obtain ⟨y, rfl⟩ := R.surjective y
      rw [hH, hH, R.inner_map_map, R.inner_map_map, m.symmetric x y]
    · intro x y
      obtain ⟨x, rfl⟩ := R.surjective x
      obtain ⟨y, rfl⟩ := R.surjective y
      rw [h, h, R.inner_map_map, R.inner_map_map, m.shift]
    · intro x y
      obtain ⟨x, rfl⟩ := R.surjective x
      obtain ⟨y, rfl⟩ := R.surjective y
      rw [transport_apply, transport_apply, R.inner_map_map, R.inner_map_map, m.parity]
    · intro x
      obtain ⟨x, rfl⟩ := R.surjective x
      rw [transport_apply, transport_apply, m.invol]
    · intro x
      obtain ⟨x, rfl⟩ := R.surjective x
      rw [h, transport_apply, h, m.reverse, transport_apply]
    · intro x
      obtain ⟨x, rfl⟩ := R.surjective x
      rw [h, hH, m.commute, hH, h]
  · constructor
    · intro hc x
      have he := hc (R x)
      rw [transport_apply, hH, hH, transport_apply] at he
      exact R.injective he
    · intro hc x
      obtain ⟨x, rfl⟩ := R.surjective x
      rw [transport_apply, hH, hc, hH, transport_apply]

end Abstract

section WindingOrbit

/-- The same coefficient θ removes the shift in T001-38 and untwists
the winding boundary condition. The algebra and orbit data are separate
inputs. Their identification in a continuum representation is not assumed. -/
theorem remove_both {A X : Type*} [CommRing A] [Algebra ℂ A]
    {D : Derivation ℂ A A} {W : A} {B : Aˣ} (θ : ℝ)
    (hB : MomentumShift.IsPhase D W θ B)
    (U : Equiv.Perm X) (w : X → ℝ) (hw : ∀ x, w (U x) = w x + 1) (ψ : X → ℂ) :
    (∀ a : A, (↑B⁻¹ : A) * MomentumShift.shiftedMomentum D W θ ((B : A) * a) =
      (-I) • D a) ∧
    ((∀ (n : ℤ) (x : X), ψ ((U ^ n) x) = Complex.exp (I * n * θ) * ψ x) ↔
      ∀ x, Complex.exp (-(I * θ * w (U x))) * ψ (U x) =
        Complex.exp (-(I * θ * w x)) * ψ x) := by
  refine ⟨fun a => ?_, MomentumShift.bloch_iff U w hw θ ψ⟩
  rw [MomentumShift.conj_shiftedMomentum hB, sub_self, MomentumShift.shiftedMomentum,
    zero_smul, sub_zero]

/-- For a reflection negating the winding coordinate, ordinary parity of
the untwisted function is twisted parity of the original function.
The extra phase is e^(+2 i θ w), with the sign fixed by the choice of untwisting. -/
theorem hidden_phase {X : Type*} (r : Equiv.Perm X) (w : X → ℝ)
    (hr : ∀ x, w (r x) = - w x) (θ : ℝ) (ψ : X → ℂ) (c : ℂ) :
    (∀ x, Complex.exp (-(I * θ * w (r x))) * ψ (r x) =
      c * (Complex.exp (-(I * θ * w x)) * ψ x)) ↔
    (∀ x, Complex.exp (2 * I * θ * w x) * ψ (r x) = c * ψ x) := by
  apply forall_congr'
  intro x
  rw [hr, Complex.ofReal_neg, mul_neg, neg_neg]
  have h : Complex.exp (2 * I * θ * w x) =
      Complex.exp (I * θ * w x) * Complex.exp (I * θ * w x) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h, mul_assoc, ← mul_right_inj' (Complex.exp_ne_zero (I * θ * w x))]
  simp only [Complex.exp_neg]
  field_simp

/-- A winding orbit on ℤ, considered as a function rather than an ℓ² state.
Its plane wave is even for hidden parity at every θ. For ordinary reflection
it is a parity eigenfunction exactly at θ ∈ πℤ. -/
theorem winding_wave (θ : ℝ) :
    let ψ (n : ℤ) := phase (θ * n)
    (∀ n : ℤ, ψ (n+1) = phase θ * ψ n) ∧
    (∀ n : ℤ, Complex.exp (2 * I * θ * n) * ψ (-n) = ψ n) ∧
    ((∃ c : ℂ, ∀ n : ℤ, ψ (-n) = c * ψ n) ↔ ∃ k : ℤ, θ = k * Real.pi) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · intro n
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · constructor
    · rintro ⟨c, hc⟩
      have h0 := hc 0
      have h1 := hc 1
      have he : c = 1 := by simpa [phase, eq_comm] using h0
      apply (phase_real_iff θ).mp
      simpa [he] using h1.symm
    · intro hθ
      refine ⟨1, fun n => ?_⟩
      rw [Int.cast_neg, mul_neg, one_mul]
      apply ((phase_real_iff _).mpr _).symm
      obtain ⟨k, rfl⟩ := hθ
      exact ⟨k * n, by push_cast; ring⟩

end WindingOrbit

section Examples

/-- Two sectors with opposite phases. Swap is the ordinary parity. -/
def doublet (θ : ℝ) : E2 →ₗ[ℂ] E2 := diagOp ![phase θ, phase (-θ)]

lemma phase_conj (θ : ℝ) : conj (phase θ) * phase θ = 1 := by
  rw [Complex.conj_mul', phase, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma doublet_unitary (θ : ℝ) : PreservesInner (doublet θ) := by
  intro x y
  have ha (t : ℝ) (u v : ℂ) : (phase t * u) * (conj (phase t) * conj v) = u * conj v := by
    rw [mul_mul_mul_comm, mul_comm (phase t), phase_conj, one_mul]
  simp [doublet, PiLp.inner_apply, Fin.sum_univ_two, ha]

lemma swap_invol (x : E2) : swapOp (swapOp x) = x := by
  ext i
  simp [swapOp]

lemma swap_unitary : PreservesInner swapOp := by
  intro x y
  rw [swapOp_isSymmetric x (swapOp y), swap_invol]

lemma doublet_reverse (θ : ℝ) (x : E2) :
    doublet θ (swapOp (doublet θ x)) = swapOp x := by
  ext i
  fin_cases i <;> simp [doublet, swapOp, phase_neg, phase_ne]

lemma doublet_e0 (θ : ℝ) : doublet θ e0 = phase θ • e0 := by
  ext i
  fin_cases i <;> simp [doublet, e0]

lemma doublet_e1 (θ : ℝ) : doublet θ e1 = phase (-θ) • e1 := by
  ext i
  fin_cases i <;> simp [doublet, e1]

lemma swap_e0 : swapOp e0 = e1 := by
  ext i
  fin_cases i <;> simp [swapOp, e0, e1]

lemma swap_not_definite : ¬ Definite swapOp e0 := by
  rintro ⟨c, hc⟩
  rw [swap_e0] at hc
  have h := congrArg (fun x : E2 => x 1) hc
  simp [e0, e1] at h

theorem degenerate_model (θ : ℝ) : Model LinearMap.id (doublet θ) swapOp :=
  ⟨fun _ _ => rfl, doublet_unitary θ, swap_unitary, swap_invol,
    doublet_reverse θ, fun _ => rfl⟩

/-- At generic θ, the joint line through e₀ is simple. Its parity partner e₁
has the same energy and lies outside that sector. -/
theorem generic_pair (θ : ℝ) (hθ : ¬ ∃ n : ℤ, θ = n * Real.pi) :
    Model LinearMap.id (doublet θ) swapOp ∧
    SimpleAt LinearMap.id (doublet θ) 1 θ e0 ∧
    doublet θ e0 = phase θ • e0 ∧ doublet θ e1 = phase (-θ) • e1 ∧
    swapOp e0 = e1 ∧ ¬ Definite swapOp e0 ∧ ⟪e0, e1⟫_ℂ = 0 := by
  refine ⟨degenerate_model θ, ?_, doublet_e0 θ, doublet_e1 θ, swap_e0, swap_not_definite,
    inner_eq_zero_of_phase_ne (doublet_unitary θ) (doublet_e0 θ) (doublet_e1 θ)
      (mt (phase_real_iff θ).mp hθ)⟩
  intro x _ hu
  have h := congrArg (fun y : E2 => y 1) hu
  simp [doublet] at h
  have hx : x 1 = 0 := by
    by_contra hn
    exact hθ ((phase_real_iff θ).mp ((h.resolve_right hn).symm))
  refine ⟨x 0, ?_⟩
  ext i
  fin_cases i <;> simp [e0, hx]

lemma scalar_doublet (θ : ℝ) (hθ : ∃ n : ℤ, θ = n * Real.pi) (x : E2) :
    doublet θ x = phase θ • x := by
  ext i
  fin_cases i <;> simp [doublet, ← (phase_real_iff θ).mpr hθ]

/-- At θ = 0 and θ = π (and their translates), even a common phase and a
commuting parity allow mixed states at a degenerate energy. -/
theorem fixed_mixed (θ : ℝ) (hθ : ∃ n : ℤ, θ = n * Real.pi) :
    Model LinearMap.id (doublet θ) swapOp ∧
    (∀ x, doublet θ x = phase θ • x) ∧
    ¬ Definite swapOp e0 ∧
    (∃ y : E2, y ≠ 0 ∧ (LinearMap.id : E2 →ₗ[ℂ] E2) y = (1 : ℂ) • y ∧
      doublet θ y = phase θ • y ∧ swapOp y = y) ∧
    (∃ z : E2, z ≠ 0 ∧ (LinearMap.id : E2 →ₗ[ℂ] E2) z = (1 : ℂ) • z ∧
      doublet θ z = phase θ • z ∧ swapOp z = -z) :=
  ⟨degenerate_model θ, scalar_doublet θ hθ, swap_not_definite,
    (mixed_iff (degenerate_model θ) (fun _ => rfl) hθ 1).mp
      ⟨e0, e0_ne_zero, by simp, doublet_e0 θ, swap_not_definite⟩⟩

lemma zero_energy_simple (x : E2) (hx : Hdiag x = (0 : ℂ) • x) :
    ∃ c : ℂ, x = c • e0 := by
  have h := congrArg (fun y : E2 => y 1) hx
  simp [Hdiag] at h
  refine ⟨x 0, ?_⟩
  ext i
  fin_cases i <;> simp [e0, h]

lemma sign_invol (x : E2) : Ushift (Ushift x) = x := by
  ext i
  fin_cases i <;> simp [Ushift]

/-- A nontrivial parity with a simple energy and a common self-inverse phase. -/
theorem fixed_simple (θ : ℝ) (hθ : ∃ n : ℤ, θ = n * Real.pi) :
    Model Hdiag (doublet θ) Ushift ∧ (∀ x, Hdiag (Ushift x) = Ushift (Hdiag x)) ∧
    Hdiag e0 = (0 : ℂ) • e0 ∧ SimpleAt Hdiag (doublet θ) 0 θ e0 ∧
    Ushift e0 = e0 ∧ Ushift e1 = -e1 := by
  refine ⟨⟨hdiag_isSymmetric, doublet_unitary θ, ushift_preservesInner, sign_invol, ?_, ?_⟩,
    hdiag_comm, hdiag_e0, fun x h _ => zero_energy_simple x h,
    by simpa using ushift_e0, by simpa [Complex.exp_pi_mul_I] using ushift_e1⟩
  · intro x
    rw [scalar_doublet θ hθ, scalar_doublet θ hθ, map_smul]
    have hi := (phase_real_iff θ).mpr hθ
    rw [phase_neg] at hi
    calc phase θ • phase θ • Ushift x = (phase θ)⁻¹ • phase θ • Ushift x :=
          congrArg (fun c : ℂ => c • phase θ • Ushift x) hi
      _ = Ushift x := inv_smul_smul₀ (phase_ne θ) _
  · intro x
    rw [scalar_doublet θ hθ, map_smul, scalar_doublet θ hθ]

/-- With the same degeneracy and common phase as in `fixed_mixed`, taking
parity to be the identity gives definite parity on the entire eigenspace. -/
theorem fixed_pure :
    Model (LinearMap.id : E2 →ₗ[ℂ] E2) LinearMap.id LinearMap.id ∧
    (∀ x : E2, Definite LinearMap.id x) :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩, fun x => ⟨1, by simp⟩⟩

theorem broken_model (θ : ℝ) :
    Model Hdiag (doublet θ) swapOp ∧ Hdiag (swapOp e0) ≠ swapOp (Hdiag e0) ∧
    Hdiag e0 = (0 : ℂ) • e0 ∧ SimpleAt Hdiag (doublet θ) 0 θ e0 ∧ ¬ Definite swapOp e0 := by
  refine ⟨⟨hdiag_isSymmetric, doublet_unitary θ, swap_unitary, swap_invol,
    doublet_reverse θ, ?_⟩, ?_, hdiag_e0, fun x h _ => zero_energy_simple x h,
    swap_not_definite⟩
  · intro x
    ext i
    simp only [Hdiag, doublet, diagOp_apply]
    ring
  · rw [swap_e0, hdiag_e1, hdiag_e0, zero_smul, map_zero, one_smul]
    exact e1_ne_zero

lemma untwist_half : untwist (doublet (Real.pi / 2)) (Real.pi / 2) = Ushift := by
  have h : phase (Real.pi / 2) = I := by simp [phase, Complex.exp_pi_div_two_mul_I]
  ext x i
  fin_cases i <;> simp [untwist, doublet, Ushift, phase_neg, h, Complex.inv_I,
    ← mul_assoc, Complex.I_mul_I]

/-- At θ = π/2 and H = diag(0,1), ordinary swap parity fails to commute
with H. The rephased shift is diag(1,−1). It can itself serve as the
commuting hidden parity, with the same simple state e₀. -/
theorem hidden_example :
    let θ := Real.pi / 2
    Model Hdiag (doublet θ) swapOp ∧ ¬ Definite swapOp e0 ∧
    Model Hdiag (untwist (doublet θ) θ) Ushift ∧
    (∀ x, Hdiag (Ushift x) = Ushift (Hdiag x)) ∧ Definite Ushift e0 := by
  dsimp only
  refine ⟨(broken_model _).1, swap_not_definite, ?_, hdiag_comm,
    ⟨1, by simpa using ushift_e0⟩⟩
  rw [untwist_half]
  exact ⟨hdiag_isSymmetric, ushift_preservesInner, ushift_preservesInner,
    sign_invol, fun x => sign_invol (Ushift x), hdiag_comm⟩

end Examples

/-- A discrete test of the parity inference after choosing a common phase. -/
def parity_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-07"
  leanDecl := "LeanHEP.Topics.StrongCP.WindingParity.mixed_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 137
    lineEnd := 141
  }
  assumptions := ["Ai:2024cnp#ASSUMP-08", "Ai:2024cnp#ASSUMP-09"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .unknown⟩

end
end LeanHEP.Topics.StrongCP.WindingParity
