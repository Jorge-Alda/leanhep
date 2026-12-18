/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_67
import Mathlib.Analysis.Fourier.ZMod

/-!
# Tight-binding winding lattice: parity, sector energies and the two angles (T001-77)

`Ai:2024cnp#CLAIM-07` (arXiv:2404.16026v2, `reply_to_recents.tex` L137–141) states that the
gauge constraint with translation angle `θᵗʳ` and the Schrödinger equation with angle `θ` can be
solved together only if `θᵗʳ = θ`, that a canonical transformation then removes both angles, and
that energy eigenstates are parity eigenstates. `Ai:2024vfa#CLAIM-02` (arXiv:2403.00747v1,
`torus.tex` L462–466) infers one common gauge phase. This file instantiates the abstract
winding–parity algebra of T001-67 in concrete lattice models and adds the second angle.

**Model.** The winding number `n` labels classical vacua.
* `shiftL`: winding shift `(Tψ)(n) = ψ(n - 1)`.
* `hopL ε t a`: nearest-neighbour tunnelling with Peierls phase `a`. It stands in for the angle
  in the Hamiltonian.
* `transL γ = e^{-iγ} T`: translation twisted by `γ`. It stands in for the translation operator
  with angle `θᵗʳ = γ`, and `transL γ ψ = ψ` for the gauge constraint.
* `rephaseL a`: multiplication by `e^{ian}`, the lattice canonical transformation removing `a`.
These identifications are modelling choices; they are not derived from the continuum theory.

**Results on the winding line** (functions `ℤ → ℂ`; plane waves are not `ℓ²` states).
1. Each shift sector is one-dimensional (`sector_iff`). For every `(a, b)` the sector `b` holds a
   joint eigenvector, and its energy is exactly `ε - 2t cos(b - a)` (`sector_energy_iff`).
2. `constrained_spectrum`: for every `a` and every `γ` the constraint `transL γ ψ = ψ` and the
   equation `hopL ε t a ψ = E ψ` have a common nonzero solution, with `E = ε - 2t cos(γ - a)`
   and no other energy. `R_a` removes `a` from the Hamiltonian and moves every constrained
   state to sector `γ - a`. Every constrained state is a multiple of the plane wave of sector
   `γ` (`sector_iff`), and the rephased plane wave has definite ordinary parity iff
   `γ - a ∈ πℤ`.
   With `a` and `γ` as independent model parameters, this does not force `γ = a`.
   It is not a counterexample to one-coordinate models such as T001-50, where the
   same coordinate enters both the constraint and the generator and the angles
   must agree modulo `2π`.
3. Parity. `P` reverses `T` (`shift_refl_shift`), sends sector `b` to `-b` (`refl_wave`) and
   `H_a` to `H_{-a}` (`refl_hop`). `H_a` commutes with `P` iff `t = 0` or `a ∈ πℤ`
   (`hop_comm_refl_iff`), and the band is even in `b` under the same condition
   (`disp_even_iff`). The transported reflection `Q_a = R_{-a} P R_a`, where `R_{-a}` inverts
   `R_a` (`rephase_neg_rephase`), commutes with `H_a` for every `a` (`twist_eq`,
   `twist_hop`) and sends sector `b` to `2a - b` (`twist_wave`). The plane wave in sector
   `b` is an eigenvector of `Q_a` iff `b - a ∈ πℤ` (`twist_definite_iff`). `Q_γ` reverses `e^{-iγ} T`
   at every `γ` (`trans_twist_trans`); `P` does so iff `γ ∈ πℤ` (`trans_refl_trans_iff`).
4. Energy. For `t > 0` the band minimum `ε - 2t` is attained exactly at `b ≡ a (mod 2π)`
   (`disp_ge`, `disp_eq_min_iff`). Choosing the lowest sector thus selects `γ ≡ a`; the
   constrained eigenvalue problem itself imposes no such choice (item 2).

**Results on the ring** `ℓ²(ℤ/Mℤ)`, `M ≥ 1` (a Hilbert space).
5. `ring_model`: for every `M ≥ 1` and every Peierls phase the ring satisfies T001-67's
   `Model`. The plane wave `w_k` has sector angle `2πk/M` and energy `ε - 2t cos(2πk/M - a)`
   (`shiftR_waveR`, `hopR_waveR`).
6. For `a ∈ πℤ`, `H` commutes with `P` (`hopR_comm_refl`). Sectors with `2πk/M ∈ πℤ` are even
   (`ring_definite`). Every other sector has no definite parity, and its reflection is the
   orthogonal plane wave `w_{-k}` at the same energy (`ring_partner`, from T001-67
   `orthogonal_partner`). `w_k + w_{-k}` is an even energy eigenvector that is not an
   eigenvector of the shift (`ring_even_mixture`).

**Two commuting angles** (abstract inner-product space).
7. `e^{-iγ} U₁` fixes `v` iff `v` lies in the `U₁`-sector `γ` (`twisted_fixed_iff`).
   If `U₂ = c U₁`, a nonzero joint eigenvector with angles `α` and `β` satisfies
   `e^{iβ} = c e^{iα}` (`angles_locked`). The zero vector satisfies both eigenvalue equations
   for every pair of angles (`second_phase_iff`). Given T001-67's
   `Model` for `U₁` and a nonzero vector, an ordinary reversal of `e^{-iγ} U₁` as well forces
   `γ ∈ πℤ` (`reversal_forces_angle`). Without a relation between the unitaries, neither a
   Hamiltonian commuting with the parity (`H = 1`) nor one with one-dimensional eigenspaces
   (`H = diag(0, 1)`) relates the angles: on `ℂ²` the joint eigenvector `e₀` has arbitrary
   angles `(α, β)` (`independent_angles`).

**Scope.** On the finite ring, all operators are bounded. On the winding line, the
definitions are algebraic maps on `ℤ → ℂ`; no norm or boundedness is asserted there.
Nothing here models the gauge-orbit derivatives `δ/δA` of the source, their separation,
or the continuum physical domain. The results show what the lattice analogue does and
does not force; they do not decide the continuum statement.

Signed-By: @arossia94 | model: claude-opus-5-5 | effort: high
F001-77 scope correction: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.LatticeParity

open Complex CommonBlochAngle WindingParity
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-! ## Phase arithmetic -/

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]
  ring_nf

lemma phase_add_phase_neg (x : ℝ) : phase x + phase (-x) = 2 * (Real.cos x : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  simp only [phase, Complex.ofReal_neg, neg_mul]
  ring

lemma phase_sq_eq_one_iff (x : ℝ) : phase x ^ 2 = 1 ↔ ∃ k : ℤ, x = k * Real.pi := by
  rw [← phase_real_iff, phase_neg, sq]
  constructor
  · exact eq_inv_of_mul_eq_one_left
  · intro h
    calc phase x * phase x = (phase x)⁻¹ * phase x := by rw [← h]
      _ = 1 := inv_mul_cancel₀ (phase_ne x)

/-! ## Winding line: functions of the winding number

The winding number `n ∈ ℤ` labels the classical vacua. `shiftL` is the large gauge
transformation, `hopL ε t a` is nearest-neighbour tunnelling with a Peierls phase `a`
(the lattice image of a `θ`-dependent momentum shift in the Hamiltonian), and `transL γ`
is the translation operator twisted by `e^{-iγ}` (the image of `Π^tr` with angle `γ`).
Plane waves are functions on `ℤ`, not `ℓ²` states. -/

section Line

/-- Winding shift `(Tψ)(n) = ψ(n - 1)`. -/
def shiftL (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => ψ (n - 1)

/-- Reflection of the winding number `(Pψ)(n) = ψ(-n)`. -/
def reflL (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => ψ (-n)

/-- Tunnelling Hamiltonian with Peierls phase `a`:
`(H_a ψ)(n) = ε ψ(n) - t (e^{-ia} ψ(n-1) + e^{ia} ψ(n+1))`. -/
def hopL (ε t a : ℝ) (ψ : ℤ → ℂ) : ℤ → ℂ :=
  fun n => ε * ψ n - t * (phase (-a) * ψ (n - 1) + phase a * ψ (n + 1))

/-- Twisted translation `e^{-iγ} T`. -/
def transL (γ : ℝ) (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => phase (-γ) * ψ (n - 1)

/-- Rephasing `(R_a ψ)(n) = e^{ian} ψ(n)`, the lattice canonical transformation. -/
def rephaseL (a : ℝ) (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => phase (a * n) * ψ n

/-- Transported reflection `R_a⁻¹ P R_a`: `ψ ↦ (n ↦ e^{-2ian} ψ(-n))`. -/
def twistL (a : ℝ) (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => phase (-(2 * a * n)) * ψ (-n)

/-- Plane wave of sector `b`: `n ↦ e^{-ibn}`, so that `T ψ = e^{ib} ψ`. -/
def wave (b : ℝ) : ℤ → ℂ := fun n => phase (-(b * n))

/-- Band energy `ε - 2 t cos(b - a)`. -/
def disp (ε t a b : ℝ) : ℝ := ε - 2 * t * Real.cos (b - a)

@[simp] lemma wave_zero (b : ℝ) : wave b 0 = 1 := by simp [wave]

lemma wave_ne_zero (b : ℝ) : wave b ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

lemma shiftL_smul (c : ℂ) (ψ : ℤ → ℂ) : shiftL (c • ψ) = c • shiftL ψ := rfl

lemma hopL_smul (ε t a : ℝ) (c : ℂ) (ψ : ℤ → ℂ) :
    hopL ε t a (c • ψ) = c • hopL ε t a ψ := by
  funext n
  simp only [hopL, Pi.smul_apply, smul_eq_mul]
  ring

lemma transL_eq (γ : ℝ) (ψ : ℤ → ℂ) : transL γ ψ = phase (-γ) • shiftL ψ := rfl

theorem shift_wave (b : ℝ) : shiftL (wave b) = phase b • wave b := by
  funext n
  simp only [shiftL, wave, Pi.smul_apply, smul_eq_mul, ← phase_add]
  congr 1
  push_cast
  ring

/-- Each sector of the winding shift is one-dimensional on functions of `ℤ`. -/
theorem sector_iff (b : ℝ) (ψ : ℤ → ℂ) :
    shiftL ψ = phase b • ψ ↔ ψ = ψ 0 • wave b := by
  constructor
  · intro h
    have hstep (n : ℤ) : ψ (n - 1) = phase b * ψ n := congrFun h n
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, wave]
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have h1 := hstep (i + 1)
      rw [add_sub_cancel_right] at h1
      have hb := phase_ne b
      have : ψ (i + 1) = phase (-b) * ψ i := by
        rw [h1, phase_neg, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
      rw [this, ih, ← mul_assoc, mul_comm (phase (-b)), mul_assoc, ← phase_add]
      congr 2
      push_cast
      ring
    | pred i ih =>
      have h1 := hstep (-i)
      rw [h1, ih, ← mul_assoc, mul_comm (phase b), mul_assoc, ← phase_add]
      congr 2
      push_cast
      ring
  · intro h
    rw [h, shiftL_smul, shift_wave, smul_comm]

theorem hop_wave (ε t a b : ℝ) :
    hopL ε t a (wave b) = (disp ε t a b : ℂ) • wave b := by
  funext n
  have h1 : phase (-a) * wave b (n - 1) = phase (b - a) * wave b n := by
    simp only [wave, ← phase_add]
    congr 1
    push_cast
    ring
  have h2 : phase a * wave b (n + 1) = phase (-(b - a)) * wave b n := by
    simp only [wave, ← phase_add]
    congr 1
    push_cast
    ring
  simp only [hopL, Pi.smul_apply, smul_eq_mul]
  rw [h1, h2, ← add_mul, phase_add_phase_neg, disp]
  push_cast
  ring

/-- Joint eigenvectors of the shift and the Hamiltonian: in each sector `b` the energy
is exactly `ε - 2t cos(b - a)`, and every sector has one. -/
theorem sector_energy_iff (ε t a b : ℝ) (E : ℂ) :
    (∃ ψ : ℤ → ℂ, ψ ≠ 0 ∧ shiftL ψ = phase b • ψ ∧ hopL ε t a ψ = E • ψ) ↔
      E = disp ε t a b := by
  constructor
  · rintro ⟨ψ, hψ, hs, hH⟩
    rw [sector_iff] at hs
    have h0 : ψ 0 ≠ 0 := by
      intro h
      rw [h, zero_smul] at hs
      exact hψ hs
    rw [hs, hopL_smul, hop_wave, smul_comm] at hH
    have := congrFun hH 0
    simp only [Pi.smul_apply, smul_eq_mul, wave_zero, mul_one] at this
    exact (mul_right_cancel₀ h0 this).symm
  · rintro rfl
    exact ⟨wave b, wave_ne_zero b, shift_wave b, hop_wave ε t a b⟩

/-- The twisted translation fixes `ψ` iff `ψ` lies in the shift sector `γ`. -/
theorem trans_fixed_iff (γ : ℝ) (ψ : ℤ → ℂ) :
    transL γ ψ = ψ ↔ shiftL ψ = phase γ • ψ := by
  rw [transL_eq, phase_neg, inv_smul_eq_iff₀ (phase_ne γ)]

/-! ### Rephasing: removing the Peierls phase moves the sector -/

theorem rephase_hop (ε t a : ℝ) (ψ : ℤ → ℂ) :
    rephaseL a (hopL ε t a ψ) = hopL ε t 0 (rephaseL a ψ) := by
  funext n
  have h1 : phase (a * n) * phase (-a) = phase (a * ↑(n - 1)) := by
    rw [← phase_add]; congr 1; push_cast; ring
  have h2 : phase (a * n) * phase a = phase (a * ↑(n + 1)) := by
    rw [← phase_add]; congr 1; push_cast; ring
  simp only [rephaseL, hopL, neg_zero, phase_zero, one_mul]
  rw [← h1, ← h2]
  ring

theorem rephase_wave (a b : ℝ) : rephaseL a (wave b) = wave (b - a) := by
  funext n
  simp only [rephaseL, wave, ← phase_add]
  congr 1
  ring

theorem rephase_neg_rephase (a : ℝ) (ψ : ℤ → ℂ) : rephaseL (-a) (rephaseL a ψ) = ψ := by
  funext n
  simp only [rephaseL, ← mul_assoc, ← phase_add, neg_mul, neg_add_cancel, phase_zero, one_mul]

theorem rephase_shift (a : ℝ) (ψ : ℤ → ℂ) :
    shiftL (rephaseL a ψ) = phase (-a) • rephaseL a (shiftL ψ) := by
  funext n
  simp only [shiftL, rephaseL, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← phase_add]
  congr 2
  push_cast
  ring

theorem rephase_sector (a γ : ℝ) {ψ : ℤ → ℂ} (h : shiftL ψ = phase γ • ψ) :
    shiftL (rephaseL a ψ) = phase (γ - a) • rephaseL a ψ := by
  rw [rephase_shift, h]
  funext n
  simp only [rephaseL, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, phase_add]
  ring

/-! ### Reflection and transported reflection -/

theorem refl_wave (b : ℝ) : reflL (wave b) = wave (-b) := by
  funext n
  simp only [reflL, wave]
  congr 1
  push_cast
  ring

/-- Ordinary reflection reverses the winding shift: `T P T = P`. -/
theorem shift_refl_shift (ψ : ℤ → ℂ) : shiftL (reflL (shiftL ψ)) = reflL ψ := by
  funext n
  simp only [shiftL, reflL]
  congr 1
  ring

theorem refl_hop (ε t a : ℝ) (ψ : ℤ → ℂ) :
    reflL (hopL ε t a ψ) = hopL ε t (-a) (reflL ψ) := by
  funext n
  simp only [reflL, hopL, neg_neg]
  have e1 : -n - 1 = -(n + 1) := by ring
  have e2 : -n + 1 = -(n - 1) := by ring
  rw [e1, e2]
  ring

theorem wave_definite_iff (b : ℝ) :
    (∃ c : ℂ, reflL (wave b) = c • wave b) ↔ ∃ k : ℤ, b = k * Real.pi := by
  rw [refl_wave]
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    simp only [wave_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h0
    have h1 := congrFun hc 1
    simp only [wave, Pi.smul_apply, smul_eq_mul, ← h0, one_mul, Int.cast_one, mul_one,
      neg_neg] at h1
    exact (phase_real_iff b).mp h1
  · rintro ⟨k, rfl⟩
    refine ⟨1, funext fun n => ?_⟩
    simp only [wave, Pi.smul_apply, smul_eq_mul, one_mul]
    have := (phase_real_iff (k * Real.pi * n)).mpr ⟨k * n, by push_cast; ring⟩
    rw [neg_mul, neg_neg, this]

theorem twist_eq (a : ℝ) (ψ : ℤ → ℂ) :
    twistL a ψ = rephaseL (-a) (reflL (rephaseL a ψ)) := by
  funext n
  simp only [twistL, rephaseL, reflL, ← mul_assoc, ← phase_add]
  congr 2
  push_cast
  ring

theorem twist_wave (a b : ℝ) : twistL a (wave b) = wave (2 * a - b) := by
  funext n
  simp only [twistL, wave, ← phase_add]
  congr 1
  push_cast
  ring

theorem twist_hop (ε t a : ℝ) (ψ : ℤ → ℂ) :
    twistL a (hopL ε t a ψ) = hopL ε t a (twistL a ψ) := by
  funext n
  have h1 : phase (-(2 * a * n)) * phase (-a) = phase a * phase (-(2 * a * ↑(n + 1))) := by
    simp only [← phase_add]; congr 1; push_cast; ring
  have h2 : phase (-(2 * a * n)) * phase a = phase (-a) * phase (-(2 * a * ↑(n - 1))) := by
    simp only [← phase_add]; congr 1; push_cast; ring
  simp only [twistL, hopL]
  have e1 : -n - 1 = -(n + 1) := by ring
  have e2 : -n + 1 = -(n - 1) := by ring
  rw [e1, e2]
  linear_combination (-(t : ℂ)) * ψ (-(n + 1)) * h1 + (-(t : ℂ)) * ψ (-(n - 1)) * h2

/-- The plane wave in sector `b` is an eigenvector of the transported reflection
exactly when `b - a ∈ πℤ`. -/
theorem twist_definite_iff (a b : ℝ) :
    (∃ c : ℂ, twistL a (wave b) = c • wave b) ↔ ∃ k : ℤ, b - a = k * Real.pi := by
  rw [twist_wave]
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    simp only [wave_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h0
    have h1 := congrFun hc 1
    simp only [wave, Pi.smul_apply, smul_eq_mul, ← h0, one_mul, Int.cast_one, mul_one] at h1
    apply (phase_real_iff (b - a)).mp
    have := congrArg (fun z => z * phase a) h1
    simp only [← phase_add] at this
    convert this using 2 <;> ring
  · rintro ⟨k, hk⟩
    refine ⟨1, funext fun n => ?_⟩
    simp only [wave, Pi.smul_apply, smul_eq_mul, one_mul]
    have := (phase_real_iff ((b - a) * n)).mpr ⟨k * n, by rw [hk]; push_cast; ring⟩
    have e : -((2 * a - b) * n) = (b - a) * n + -(a * n) := by ring
    have e' : -(b * n) = -((b - a) * n) + -(a * n) := by ring
    rw [e, e', phase_add, phase_add, this]

/-! ### Energies under reflection -/

theorem disp_neg (ε t a b : ℝ) : disp ε t a (-b) = disp ε t (-a) b := by
  simp only [disp]
  rw [show -b - a = -(b - -a) by ring, Real.cos_neg]

theorem disp_twist (ε t a b : ℝ) : disp ε t a (2 * a - b) = disp ε t a b := by
  simp only [disp]
  rw [show 2 * a - b - a = -(b - a) by ring, Real.cos_neg]

theorem disp_sub_disp_neg (ε t a b : ℝ) :
    disp ε t a b - disp ε t a (-b) = -(4 * t * Real.sin a * Real.sin b) := by
  simp only [disp, Real.cos_sub, show -b - a = -(b + a) by ring, Real.cos_neg, Real.cos_add]
  ring

/-- The band is even in the sector angle iff `t = 0` or the Peierls phase lies in `πℤ`. -/
theorem disp_even_iff (ε t a : ℝ) :
    (∀ b, disp ε t a b = disp ε t a (-b)) ↔ t = 0 ∨ ∃ k : ℤ, a = k * Real.pi := by
  constructor
  · intro h
    have h2 := disp_sub_disp_neg ε t a (Real.pi / 2)
    rw [h (Real.pi / 2), sub_self, Real.sin_pi_div_two, mul_one] at h2
    have : t * Real.sin a = 0 := by linarith
    rcases mul_eq_zero.mp this with ht | hs
    · exact .inl ht
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
      exact .inr ⟨k, hk.symm⟩
  · intro h b
    have h2 := disp_sub_disp_neg ε t a b
    have h3 : disp ε t a b - disp ε t a (-b) = 0 := by
      rcases h with rfl | ⟨k, rfl⟩
      · rw [h2]; ring
      · rw [h2, Real.sin_int_mul_pi]; ring
    linarith

lemma hopL_neg_eq (ε t a : ℝ) (h : phase a = phase (-a)) : hopL ε t (-a) = hopL ε t a := by
  funext ψ n
  simp only [hopL, neg_neg, h]

/-- Ordinary reflection commutes with the tunnelling Hamiltonian iff `t = 0` or `a ∈ πℤ`. -/
theorem hop_comm_refl_iff (ε t a : ℝ) :
    (∀ ψ, hopL ε t a (reflL ψ) = reflL (hopL ε t a ψ)) ↔ t = 0 ∨ ∃ k : ℤ, a = k * Real.pi := by
  constructor
  · intro h
    have h1 := congrFun (h (fun n => if n = 0 then 1 else 0)) 1
    simp [hopL, reflL] at h1
    rcases h1 with h | h
    · exact .inr ((phase_real_iff a).mp h.symm)
    · exact .inl h
  · intro h ψ
    rcases h with rfl | ha
    · funext n
      simp [hopL, reflL]
    · rw [refl_hop, hopL_neg_eq ε t a ((phase_real_iff a).mpr ha)]

/-- For `t > 0` the band minimum `ε - 2t` is attained exactly at `b ≡ a (mod 2π)`. -/
theorem disp_ge (ε t a b : ℝ) (ht : 0 ≤ t) : ε - 2 * t ≤ disp ε t a b := by
  simp only [disp]
  nlinarith [Real.cos_le_one (b - a)]

theorem disp_eq_min_iff (ε t a b : ℝ) (ht : 0 < t) :
    disp ε t a b = ε - 2 * t ↔ ∃ k : ℤ, b = a + k * (2 * Real.pi) := by
  simp only [disp]
  constructor
  · intro h
    have h2 : (2 * t) * Real.cos (b - a) = (2 * t) * 1 := by linarith
    have hc := mul_left_cancel₀ (by positivity) h2
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (b - a)).mp hc
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    rw [show a + k * (2 * Real.pi) - a = k * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi]
    ring

/-! ### Reversal of the twisted translation -/

/-- The transported reflection reverses the twisted translation at every `γ`. -/
theorem trans_twist_trans (γ : ℝ) (ψ : ℤ → ℂ) :
    transL γ (twistL γ (transL γ ψ)) = twistL γ ψ := by
  funext n
  simp only [transL, twistL]
  have e : -(n - 1) - 1 = -n := by ring
  rw [e, ← mul_assoc, ← mul_assoc, ← phase_add, ← phase_add]
  congr 2
  push_cast
  ring

/-- Ordinary reflection reverses the twisted translation iff `γ ∈ πℤ`. -/
theorem trans_refl_trans_iff (γ : ℝ) :
    (∀ ψ, transL γ (reflL (transL γ ψ)) = reflL ψ) ↔ ∃ k : ℤ, γ = k * Real.pi := by
  have key (ψ : ℤ → ℂ) : transL γ (reflL (transL γ ψ)) = phase (-γ) ^ 2 • reflL ψ := by
    funext n
    simp only [transL, reflL, Pi.smul_apply, smul_eq_mul]
    have e : -(n - 1) - 1 = -n := by ring
    rw [e]
    ring
  simp only [key]
  constructor
  · intro h
    have h0 := congrFun (h (fun _ => 1)) 0
    simp only [reflL, Pi.smul_apply, smul_eq_mul, mul_one] at h0
    obtain ⟨k, hk⟩ := (phase_sq_eq_one_iff (-γ)).mp h0
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩ ψ
    have h1 : phase (-γ) ^ 2 = 1 :=
      (phase_sq_eq_one_iff (-γ)).mpr ⟨-k, by rw [hk]; push_cast; ring⟩
    rw [h1, one_smul]

/-- **With independent `a` and `γ`, the constrained problem does not force them to agree.**
Let `a` be the Peierls phase in the Hamiltonian and `γ` the twist of the translation operator.
1. For every `(a, γ)` the constraint `transL γ ψ = ψ` together with `hopL ε t a ψ = E ψ` has a
   nonzero solution, and the energy is exactly `ε - 2t cos(γ - a)`.
2. The rephasing `R_a` removes `a` from the Hamiltonian and sends every constrained state to the
   shift sector `γ - a`.
3. The rephased plane wave `R_a w_γ` (with `w_γ = wave γ`) has definite ordinary parity iff
   `γ - a ∈ πℤ`. Every constrained state `ψ` is a multiple of the unrephased plane wave `w_γ`
   (`trans_fixed_iff`, `sector_iff`), so `R_a ψ` is a multiple of `R_a w_γ`.
   This parameterization does not address one-coordinate models such as T001-50,
   where the same coordinate enters both the constraint and the generator. -/
theorem constrained_spectrum (ε t a γ : ℝ) :
    (∀ E : ℂ, (∃ ψ : ℤ → ℂ, ψ ≠ 0 ∧ transL γ ψ = ψ ∧ hopL ε t a ψ = E • ψ) ↔
      E = disp ε t a γ) ∧
    (∀ ψ : ℤ → ℂ, transL γ ψ = ψ →
      hopL ε t 0 (rephaseL a ψ) = rephaseL a (hopL ε t a ψ) ∧
      shiftL (rephaseL a ψ) = phase (γ - a) • rephaseL a ψ) ∧
    ((∃ c : ℂ, reflL (rephaseL a (wave γ)) = c • rephaseL a (wave γ)) ↔
      ∃ k : ℤ, γ - a = k * Real.pi) := by
  refine ⟨fun E => ?_, fun ψ hψ => ⟨(rephase_hop ε t a ψ).symm, ?_⟩, ?_⟩
  · simp only [trans_fixed_iff]
    exact sector_energy_iff ε t a γ E
  · exact rephase_sector a γ ((trans_fixed_iff γ ψ).mp hψ)
  · rw [rephase_wave]
    exact wave_definite_iff (γ - a)

end Line

section RingAngle

variable {M : ℕ}

/-- Sector angle `2πk/M` of `k ∈ ℤ/Mℤ` (using the representative `k.val ∈ [0, M)`). -/
def ringAngle [NeZero M] (k : ZMod M) : ℝ := 2 * Real.pi * k.val / M

end RingAngle

/-! ## Periodic winding ring: an instance of the T001-67 model

`M` vacua on a ring, `ℓ²(ℤ/Mℤ) = EuclideanSpace ℂ (ZMod M)`. The winding shift and the
reflection are coordinate permutations, hence unitary. Sector angles are `2πk/M`. -/

section Ring

variable (M : ℕ) [NeZero M]

/-- `ℓ²(ℤ/Mℤ)`. -/
abbrev Chain := EuclideanSpace ℂ (ZMod M)

/-- Winding shift `(Tx)(n) = x(n - 1)` on the ring. -/
def shiftR : Chain M ≃ₗᵢ[ℂ] Chain M :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.addRight (1 : ZMod M))

/-- Reflection `(Px)(n) = x(-n)` on the ring. -/
def reflR : Chain M ≃ₗᵢ[ℂ] Chain M :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.neg (ZMod M))

/-- Tunnelling Hamiltonian on the ring with Peierls phase `a`. -/
def hopR (ε t a : ℝ) : Chain M →ₗ[ℂ] Chain M :=
  (ε : ℂ) • LinearMap.id - (t : ℂ) • (phase (-a) • (shiftR M).toLinearEquiv.toLinearMap +
    phase a • (shiftR M).symm.toLinearEquiv.toLinearMap)

variable {M}

@[simp] lemma shiftR_apply (x : Chain M) (n : ZMod M) : shiftR M x n = x (n - 1) := by
  simp [shiftR, LinearIsometryEquiv.piLpCongrLeft_apply, sub_eq_add_neg]

@[simp] lemma shiftR_symm_apply (x : Chain M) (n : ZMod M) :
    (shiftR M).symm x n = x (n + 1) := by
  simp [shiftR, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]

@[simp] lemma reflR_apply (x : Chain M) (n : ZMod M) : reflR M x n = x (-n) := by
  simp [reflR, LinearIsometryEquiv.piLpCongrLeft_apply]

@[simp] lemma hopR_apply (ε t a : ℝ) (x : Chain M) (n : ZMod M) :
    hopR M ε t a x n = ε * x n - t * (phase (-a) * x (n - 1) + phase a * x (n + 1)) := by
  simp [hopR]
  ring

theorem hopR_symmetric (ε t a : ℝ) : (hopR M ε t a).IsSymmetric := by
  intro x y
  simp only [hopR, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
    conj_phase, Complex.conj_ofReal, neg_neg]
  ring

/-- The ring realizes the abstract winding-parity model of T001-67 at every Peierls phase. -/
theorem ring_model (ε t a : ℝ) :
    Model (hopR M ε t a) (shiftR M).toLinearEquiv.toLinearMap
      (reflR M).toLinearEquiv.toLinearMap where
  symmetric := hopR_symmetric ε t a
  shift x y := (shiftR M).inner_map_map x y
  parity x y := (reflR M).inner_map_map x y
  invol x := by
    ext n
    simp
  reverse x := by
    ext n
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, shiftR_apply,
      reflR_apply]
    rw [show -(n - 1) - 1 = -n by ring]
  commute x := by
    ext n
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, shiftR_apply,
      hopR_apply, add_sub_cancel_right, sub_add_cancel]

/-- Plane wave of ring sector `k`: `n ↦ χ(-k n)` with `χ(m) = e^{2πi m/M}`. -/
def waveR (k : ZMod M) : Chain M := WithLp.toLp 2 (fun n => ZMod.stdAddChar (-(k * n)))

@[simp] lemma waveR_apply (k n : ZMod M) : waveR k n = ZMod.stdAddChar (-(k * n)) := rfl

lemma stdAddChar_eq_phase (k : ZMod M) : ZMod.stdAddChar k = phase (ringAngle k) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, phase, ringAngle]
  congr 1
  push_cast
  ring

lemma stdAddChar_neg_eq_phase (k : ZMod M) :
    ZMod.stdAddChar (-k) = phase (-ringAngle k) := by
  rw [AddChar.map_neg_eq_inv, stdAddChar_eq_phase, phase_neg]

lemma waveR_ne_zero (k : ZMod M) : waveR k ≠ 0 := by
  intro h
  have := congrArg (fun y : Chain M => y 0) h
  simp at this

theorem shiftR_waveR (k : ZMod M) :
    shiftR M (waveR k) = phase (ringAngle k) • waveR k := by
  ext n
  simp only [shiftR_apply, waveR_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← stdAddChar_eq_phase, ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem reflR_waveR (k : ZMod M) : reflR M (waveR k) = waveR (-k) := by
  ext n
  simp only [reflR_apply, waveR_apply]
  congr 1
  ring

theorem hopR_waveR (ε t a : ℝ) (k : ZMod M) :
    hopR M ε t a (waveR k) = (disp ε t a (ringAngle k) : ℂ) • waveR k := by
  ext n
  have h1 : waveR k (n - 1) = phase (ringAngle k) * waveR k n := by
    simp only [waveR_apply]
    rw [← stdAddChar_eq_phase, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h2 : waveR k (n + 1) = phase (-ringAngle k) * waveR k n := by
    simp only [waveR_apply]
    rw [← stdAddChar_neg_eq_phase, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h3 : phase (-a) * phase (ringAngle k) + phase a * phase (-ringAngle k) =
      2 * (Real.cos (ringAngle k - a) : ℂ) := by
    rw [← phase_add, ← phase_add, ← phase_add_phase_neg]
    congr 2 <;> ring
  rw [hopR_apply, h1, h2]
  simp only [PiLp.smul_apply, smul_eq_mul, disp]
  push_cast at h3 ⊢
  linear_combination (-(t : ℂ)) * waveR k n * h3

/-- The sector angle lies in `πℤ` iff the sector is self-conjugate. -/
lemma angle_real_iff (k : ZMod M) :
    (∃ m : ℤ, ringAngle k = m * Real.pi) ↔
      ZMod.stdAddChar k = ZMod.stdAddChar (-k) := by
  rw [stdAddChar_eq_phase, stdAddChar_neg_eq_phase, phase_real_iff]

theorem hopR_comm_refl (ε t a : ℝ) (ha : ∃ k : ℤ, a = k * Real.pi) (x : Chain M) :
    hopR M ε t a (reflR M x) = reflR M (hopR M ε t a x) := by
  have hp : phase (-a) = phase a := ((phase_real_iff a).mpr ha).symm
  ext n
  simp only [hopR_apply, reflR_apply, hp]
  have e1 : -(n - 1) = -n + 1 := by ring
  have e2 : -(n + 1) = -n - 1 := by ring
  rw [e1, e2]
  ring

/-- Self-conjugate sectors (`2πk/M ∈ πℤ`, i.e. `k = 0` or `2k = M`) are parity even. -/
theorem ring_definite (k : ZMod M) (hk : ∃ m : ℤ, ringAngle k = m * Real.pi) :
    reflR M (waveR k) = waveR k := by
  have hχ := (angle_real_iff k).mp hk
  rw [reflR_waveR]
  ext n
  simp only [waveR_apply]
  have e1 : -((-k) * n) = n.val • k := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    ring
  have e2 : -(k * n) = n.val • (-k) := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    ring
  rw [e1, e2, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, hχ]

/-- A generic sector on the ring (T001-67 `orthogonal_partner`, instantiated). At a Peierls
phase in `πℤ` and a sector angle outside `πℤ`, the plane wave of sector `k` has no definite
parity; its reflection is the plane wave of sector `-k`, at the same energy, orthogonal to it. -/
theorem ring_partner (ε t a : ℝ) (ha : ∃ k : ℤ, a = k * Real.pi) (k : ZMod M)
    (hk : ¬ ∃ m : ℤ, ringAngle k = m * Real.pi) :
    ¬ Definite (reflR M).toLinearEquiv.toLinearMap (waveR k) ∧
    reflR M (waveR k) = waveR (-k) ∧
    hopR M ε t a (waveR (-k)) = (disp ε t a (ringAngle k) : ℂ) • waveR (-k) ∧
    shiftR M (waveR (-k)) = phase (-ringAngle k) • waveR (-k) ∧
    ⟪waveR k, waveR (-k)⟫_ℂ = 0 := by
  have h := orthogonal_partner (ring_model (M := M) ε t a) (waveR_ne_zero k)
    (hopR_waveR ε t a k) (shiftR_waveR k) (hopR_comm_refl ε t a ha _) hk
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, reflR_waveR] at h
  exact ⟨h.1, reflR_waveR k, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Degenerate energy eigenvectors of definite parity outside every sector. With the same
hypotheses, `w_k + w_{-k}` is a nonzero energy eigenvector, even under reflection, but not an
eigenvector of the winding shift. -/
theorem ring_even_mixture (ε t a : ℝ) (ha : ∃ k : ℤ, a = k * Real.pi) (k : ZMod M)
    (hk : ¬ ∃ m : ℤ, ringAngle k = m * Real.pi) :
    waveR k + waveR (-k) ≠ 0 ∧
    hopR M ε t a (waveR k + waveR (-k)) =
      (disp ε t a (ringAngle k) : ℂ) • (waveR k + waveR (-k)) ∧
    reflR M (waveR k + waveR (-k)) = waveR k + waveR (-k) ∧
    ¬ ∃ c : ℂ, shiftR M (waveR k + waveR (-k)) = c • (waveR k + waveR (-k)) := by
  obtain ⟨_, _, hH, hU, horth⟩ := ring_partner ε t a ha k hk
  have hn : ⟪waveR k, waveR k⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr (waveR_ne_zero k)
  have hn' : ⟪waveR (-k), waveR (-k)⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr (waveR_ne_zero (-k))
  have horth' : ⟪waveR (-k), waveR k⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hne : phase (ringAngle k) ≠ phase (-ringAngle k) :=
    fun h => hk ((phase_real_iff _).mp h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun y => ⟪waveR k, y⟫_ℂ) h0
    simp only [inner_add_right, horth, add_zero, inner_zero_right] at this
    exact hn this
  · rw [map_add, hopR_waveR, hH, smul_add]
  · rw [map_add, reflR_waveR, reflR_waveR, neg_neg, add_comm]
  · rintro ⟨c, hc⟩
    rw [map_add, shiftR_waveR, hU, smul_add] at hc
    have h1 := congrArg (fun y => ⟪waveR k, y⟫_ℂ) hc
    have h2 := congrArg (fun y => ⟪waveR (-k), y⟫_ℂ) hc
    simp only [inner_add_right, inner_smul_right, horth, horth', mul_zero, add_zero,
      zero_add] at h1 h2
    exact hne ((mul_right_cancel₀ hn h1).trans (mul_right_cancel₀ hn' h2).symm)

end Ring

/-! ## Two commuting angles -/

section TwoAngles

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A translation twisted by `e^{-iγ}` fixes `v` iff `v` lies in the gauge sector `γ`. -/
theorem twisted_fixed_iff {U₁ U₂ : V →ₗ[ℂ] V} {γ : ℝ} (h : ∀ x, U₂ x = phase (-γ) • U₁ x)
    (v : V) : U₂ v = v ↔ U₁ v = phase γ • v := by
  rw [h, phase_neg, inv_smul_eq_iff₀ (phase_ne γ)]

/-- If `U₂ = c U₁`, the angles of every nonzero joint eigenvector are locked:
`e^{iβ} = c e^{iα}`. -/
theorem angles_locked {U₁ U₂ : V →ₗ[ℂ] V} {c : ℂ} (h : ∀ x, U₂ x = c • U₁ x) {v : V}
    (hv : v ≠ 0) {α β : ℝ} (h1 : U₁ v = phase α • v) (h2 : U₂ v = phase β • v) :
    phase β = c * phase α := by
  apply smul_left_injective ℂ hv
  dsimp only
  rw [← h2, h, h1, mul_smul]

/-- For proportional maps, the second eigenvalue equation holds precisely when the vector
vanishes or the two phases satisfy the scalar relation. -/
theorem second_phase_iff {U₁ U₂ : V →ₗ[ℂ] V} {c : ℂ} (h : ∀ x, U₂ x = c • U₁ x)
    {v : V} {α β : ℝ} (h₁ : U₁ v = phase α • v) :
    U₂ v = phase β • v ↔ v = 0 ∨ phase β = c * phase α := by
  constructor
  · intro h₂
    by_cases hz : v = 0
    · exact Or.inl hz
    · exact Or.inr (angles_locked h hz h₁ h₂)
  · rintro (rfl | heq)
    · simp
    · rw [h v, h₁, smul_smul, heq]

/-- Ordinary reversal of both `U₁` and `U₂ = e^{-iγ} U₁` forces `γ ∈ πℤ` on any nonzero
space. For other `γ` only a transported reversal can reverse `U₂`. -/
theorem reversal_forces_angle {H U₁ U₂ P : V →ₗ[ℂ] V} {γ : ℝ} (m : Model H U₁ P)
    (h : ∀ x, U₂ x = phase (-γ) • U₁ x) (hrev : ∀ x, U₂ (P (U₂ x)) = P x) {x : V}
    (hx : x ≠ 0) : ∃ k : ℤ, γ = k * Real.pi := by
  have hPx : P x ≠ 0 := parity_ne m hx
  have key : U₂ (P (U₂ x)) = phase (-γ) ^ 2 • P x := by
    rw [h, h, map_smul, map_smul, m.reverse, sq, mul_smul]
  rw [hrev] at key
  have h1 : (1 : ℂ) = phase (-γ) ^ 2 := by
    apply smul_left_injective ℂ hPx
    dsimp only
    rw [one_smul]
    exact key
  obtain ⟨k, hk⟩ := (phase_sq_eq_one_iff (-γ)).mp h1.symm
  exact ⟨-k, by push_cast; linarith⟩

lemma one_energy_line (x : E2) (hx : Hdiag x = (1 : ℂ) • x) : ∃ c : ℂ, x = c • e1 := by
  have h := congrArg (fun y : E2 => y 0) hx
  simp [Hdiag] at h
  refine ⟨x 1, ?_⟩
  ext i
  fin_cases i <;> simp [e1, ← h]

/-- Commuting gauge and translation unitaries with a common reversal leave their angles
independent. On `ℂ²`, `diag(e^{iα}, e^{-iα})` and `diag(e^{iβ}, e^{-iβ})` commute, are both
reversed by the swap, and commute with `H = 1` (which commutes with the swap) and with
`H = diag(0, 1)`, whose eigenspaces for `0` and `1` are the lines through `e₀` and `e₁`.
Their joint eigenvector `e₀` has angles `(α, β)` for arbitrary real `α, β`. -/
theorem independent_angles (α β : ℝ) :
    Model LinearMap.id (doublet α) swapOp ∧ Model LinearMap.id (doublet β) swapOp ∧
    Model Hdiag (doublet α) swapOp ∧ Model Hdiag (doublet β) swapOp ∧
    (∀ x, swapOp ((LinearMap.id : E2 →ₗ[ℂ] E2) x) = (LinearMap.id : E2 →ₗ[ℂ] E2) (swapOp x)) ∧
    (∀ x : E2, Hdiag x = (0 : ℂ) • x → ∃ c : ℂ, x = c • e0) ∧
    (∀ x : E2, Hdiag x = (1 : ℂ) • x → ∃ c : ℂ, x = c • e1) ∧
    (∀ x, doublet α (doublet β x) = doublet β (doublet α x)) ∧
    doublet α e0 = phase α • e0 ∧ doublet β e0 = phase β • e0 := by
  refine ⟨degenerate_model α, degenerate_model β, (broken_model α).1, (broken_model β).1,
    fun _ => rfl, zero_energy_simple, one_energy_line, fun x => ?_, doublet_e0 α, doublet_e0 β⟩
  ext i
  simp only [doublet, diagOp_apply]
  ring

end TwoAngles

/-- Lattice test of the parity inference and of the identification `θᵗʳ = θ`. -/
def claim07_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-07"
  leanDecl := "LeanHEP.Topics.StrongCP.LatticeParity.constrained_spectrum"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 137
    lineEnd := 141
  }
  assumptions := ["Ai:2024cnp#ASSUMP-08", "Ai:2024cnp#ASSUMP-09"]
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .high
  }

/-- Parity in a Hilbert-space instance of the T001-67 model. -/
def claim07_ring_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-07"
  leanDecl := "LeanHEP.Topics.StrongCP.LatticeParity.ring_even_mixture"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 137
    lineEnd := 141
  }
  assumptions := ["Ai:2024cnp#ASSUMP-08", "Ai:2024cnp#ASSUMP-09"]
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .high
  }

/-- Two commuting unitaries and the question of a common angle. -/
def claim02_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.LatticeParity.independent_angles"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 462
    lineEnd := 466
    latexLabel := some "product:function:phase2"
  }
  assumptions := ["Ai:2024vfa#ASSUMP-06", "Ai:2024vfa#ASSUMP-07"]
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .high
  }

/-- F001-77 records the zero-vector case of the two-angle test of Ai:2024vfa#CLAIM-02. -/
def second_phase_provenance : ProvenanceRecord :=
  { claim02_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.LatticeParity.second_phase_iff"
    signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra } }

end

end LeanHEP.Topics.StrongCP.LatticeParity
