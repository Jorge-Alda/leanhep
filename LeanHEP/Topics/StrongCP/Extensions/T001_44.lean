/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_34
import LeanHEP.Topics.StrongCP.Extensions.T001_40
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Real lifts of determinant phase covariance along axial orbits (`T001-44`)

`Ai:2025quf` (`clearingcomment.tex`) writes the anomalous determinant terms as
`|λ| e^{-iξ} f_π⁴ det U + |λ| e^{iξ} f_π⁴ det U†` (`#EQ-04`, L180-L182) and
tracks the spurion assignment of `ξ` under the axial rotation by `β`, which acts
as `θ ↦ θ + 2N_fβ`, `ᾱ ↦ ᾱ - 2N_fβ` (`#ASSUMP-03`, L228-L230; `#EQ-05`,
L184-L189). `T001-34` classified the exact law `ξ ↦ ξ + 2N_fβ`
(`SpurionCovariant`) and showed that invariance of the complex term
`e^{-iξ} det U` for one nonsingular `U` forces it only modulo `2π`
(`det_term_phase_forced`). Here `ξ` is a real function of `(θ, ᾱ)`, `N_f ≠ 0`,
and the orbit through `(θ, ᾱ)` is `t ↦ (θ + t, ᾱ - t)` (`t = 2N_fβ`), along
which `θ̄ = θ + ᾱ` is constant.

1. **Complex term, nonsingular `U`.** Invariance of `e^{-iξ} det U` under every
   rotation at every point (`DetTermInvariant`) is equivalent to the
   exponential law `ξ(θ + 2N_fβ, ᾱ - 2N_fβ) = ξ(θ, ᾱ) + 2N_fβ + 2πm` with an
   integer `m` depending on `(θ, ᾱ, β)` (`ExpCovariant`,
   `detTermInvariant_iff_expCovariant`). The lifts obeying it are exactly
   `ξ = -ᾱ + h(θ + ᾱ) + 2π n(θ, ᾱ)` with `h : ℝ → ℝ` and an arbitrary
   integer field `n` (`expCovariant_iff_exists`).
2. **Continuity along orbits.** If `t ↦ ξ(θ + t, ᾱ - t)` is continuous on a
   preconnected set `s ∋ 0`, the exponential law is exact for `t ∈ s`
   (`exact_on_of_continuousOn`, via `T001-40`'s
   `const_of_two_pi_int_valued`). With continuity on every whole orbit
   (`OrbitContinuous`) the law is exact everywhere
   (`covariant_of_expCovariant_orbitContinuous`), and for nonsingular `U`:
   `SpurionCovariant ↔ DetTermInvariant ∧ OrbitContinuous`
   (`covariant_iff_detTermInvariant_and_orbitContinuous`).
3. **A discontinuous lift.** `ξ = -ᾱ + 2π⌊ᾱ⌋` obeys the exponential law and
   leaves `e^{-iξ} det U` invariant for every `U`, but is not
   `SpurionCovariant` and hence not continuous along some orbit
   (`floorLift_expCovariant`, `floorLift_detTermInvariant`,
   `floorLift_not_covariant`, `floorLift_not_orbitContinuous`). Under the
   exponential law the rotated-mass value `ξ(0, θ̄)` of `#EQ-05` is
   `ξ(θ, ᾱ) - θ` only up to `2πm` (`expCovariant_at_rotated_mass`); for
   `floorLift` at `(θ, ᾱ) = (1, 0)` the integer is `1`
   (`floorLift_at_rotated_mass`).
4. **Singular `U`.** If `det U = 0`, both the complex term and the real sum are
   invariant for every `ξ` (`detTermInvariant_of_det_eq_zero`,
   `detSumInvariant_of_det_eq_zero`). For instance `ξ ≡ 0` with `U = 0` is
   invariant but does not obey the exponential law (`zero_lift_singular`).
5. **Complex term versus real sum.** The real sum
   `e^{-iξ} det U + e^{iξ} det U†` equals `2 Re(e^{-iξ} det U)` (`detSum_eq`).
   For a single rotation and fixed values `ξ, ξ'`, equality of the real sums does
   not force `ξ' ≡ ξ + 2N_fβ` (`detSum_single_weaker`: `N_f = 1`, `U = 1`,
   `β = 0`, `ξ = π/2`, `ξ' = -π/2`). Invariance of the real sum under every
   rotation at every point (`DetSumInvariant`) is nevertheless equivalent to
   the exponential law for nonsingular `U`
   (`detSumInvariant_iff_expCovariant`): the reflected branch of `cos` cannot be
   used consistently along an orbit (`int_of_cos_eq_along`).
6. **Orbit continuity versus global constants and periodicity.** Two exactly
   covariant lifts with the same complex term at every point differ by
   `2π n(θ + ᾱ)` with `n : ℝ → ℤ` (`covariant_lifts_differ`), and `n` need not
   be constant: `-ᾱ` and `-ᾱ + 2π⌊θ + ᾱ⌋` are both covariant and
   orbit-continuous with the same complex term, but their difference is not
   constant (`orbit_lifts_not_global`). Two jointly continuous
   lifts with the same complex term at every point differ by one global
   `2πk` (`lifts_differ_by_global_const`). Orbit continuity also says nothing
   about periodicity in `θ`, which moves between orbits: the covariant,
   orbit-continuous option `ξ = θ` has a `2π`-periodic complex term but is not
   itself `2π`-periodic (`theta_option_not_periodic`).

**Scope honesty.** `ξ` is a real-valued function of real `(θ, ᾱ)`; `U` is one
fixed `N_f × N_f` complex matrix, and only the rotation `U ↦ e^{2iβ} U` is
used. The constants `|λ|`, `f_π⁴` are dropped (for real `|λ|, f_π ≠ 0` they
factor out). Nothing here decides which assignment of `ξ` is physical.

- **Inspire Key:** `Ai:2025quf` (`arXiv:2511.04216v1`)
- **LaTeX Source:** `clearingcomment.tex:L180-L189`, `L228-L230`
  (`Ai:2025quf#EQ-04`, `#EQ-05`, `#ASSUMP-03`)
- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.PhaseLifts

open Complex Matrix Real
open LeanHEP.Topics.StrongCP.SpurionPhases
open LeanHEP.Topics.StrongCP.RotorWinding (const_of_two_pi_int_valued)

variable {Nf : ℕ}

/-! ## Definitions -/

/-- The complex `#EQ-04` determinant term `e^{-iξ} det V` (constants dropped). -/
noncomputable def detTerm (ξ : ℝ) (V : Matrix (Fin Nf) (Fin Nf) ℂ) : ℂ :=
  exp (-(I * (ξ : ℂ))) * V.det

/-- The real `#EQ-04` sum `e^{-iξ} det V + e^{iξ} det V†` (constants dropped). -/
noncomputable def detSum (ξ : ℝ) (V : Matrix (Fin Nf) (Fin Nf) ℂ) : ℂ :=
  exp (-(I * (ξ : ℂ))) * V.det + exp (I * (ξ : ℂ)) * Vᴴ.det

/-- Invariance of the complex term under every axial rotation at every point. -/
def DetTermInvariant (Nf : ℕ) (ξ : ℝ → ℝ → ℝ) (U : Matrix (Fin Nf) (Fin Nf) ℂ) : Prop :=
  ∀ θ α β : ℝ, detTerm (ξ (θ + 2 * Nf * β) (α - 2 * Nf * β)) (exp (2 * I * β) • U) =
    detTerm (ξ θ α) U

/-- Invariance of the real sum under every axial rotation at every point. -/
def DetSumInvariant (Nf : ℕ) (ξ : ℝ → ℝ → ℝ) (U : Matrix (Fin Nf) (Fin Nf) ℂ) : Prop :=
  ∀ θ α β : ℝ, detSum (ξ (θ + 2 * Nf * β) (α - 2 * Nf * β)) (exp (2 * I * β) • U) =
    detSum (ξ θ α) U

/-- The exponential law: the covariance law holds up to an integer multiple of
`2π`, the integer depending on the point and the rotation. -/
def ExpCovariant (Nf : ℕ) (ξ : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ α β : ℝ, ∃ m : ℤ, ξ (θ + 2 * Nf * β) (α - 2 * Nf * β) = ξ θ α + 2 * Nf * β + 2 * π * m

/-- Continuity of `ξ` along every axial orbit `t ↦ (θ + t, ᾱ - t)`. -/
def OrbitContinuous (ξ : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ α : ℝ, Continuous fun t => ξ (θ + t) (α - t)

/-! ## Elementary facts -/

/-- `e^{-i(a + 2πm)} = e^{-ia}`. -/
theorem exp_neg_I_add_two_pi_int (a : ℝ) (m : ℤ) :
    exp (-(I * ((a + 2 * π * m : ℝ) : ℂ))) = exp (-(I * (a : ℂ))) := by
  rw [show -(I * ((a + 2 * π * m : ℝ) : ℂ)) = -(I * (a : ℂ)) + ((-m : ℤ) : ℂ) * (2 * π * I) by
    push_cast; ring, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- `e^{-ia} = e^{-ib}` gives `a - b ∈ 2πℤ`. -/
theorem int_of_exp_eq {a b : ℝ} (h : exp (-(I * (a : ℂ))) = exp (-(I * (b : ℂ)))) :
    ∃ k : ℤ, a - b = 2 * π * k := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨-n, ?_⟩
  have him := congrArg Complex.im hn
  simp [Complex.mul_im] at him
  push_cast
  linarith

/-- `π + 2πm ≠ 0` for an integer `m`. -/
theorem pi_add_two_pi_int_ne_zero (m : ℤ) : π + 2 * π * m ≠ 0 := by
  intro h
  have h1 : π * (1 + 2 * (m : ℝ)) = 0 := by linarith
  have h2 : (1 + 2 * (m : ℝ)) = 0 := (mul_eq_zero.mp h1).resolve_left pi_ne_zero
  have h3 : (1 + 2 * m : ℤ) = 0 := by exact_mod_cast h2
  omega

/-! ## Complex term with nonsingular `U` -/

/-- **Complex-term invariance is the exponential law** (nonsingular `U`). -/
theorem detTermInvariant_iff_expCovariant {ξ : ℝ → ℝ → ℝ} {U : Matrix (Fin Nf) (Fin Nf) ℂ}
    (hU : U.det ≠ 0) : DetTermInvariant Nf ξ U ↔ ExpCovariant Nf ξ := by
  constructor
  · intro h θ α β
    exact det_term_phase_forced Nf β (ξ θ α) _ U hU (h θ α β)
  · intro h θ α β
    obtain ⟨m, hm⟩ := h θ α β
    unfold detTerm
    rw [hm, exp_neg_I_add_two_pi_int]
    exact det_term_invariant Nf β (ξ θ α) U

/-- **The integer ambiguity.** The exponential law holds iff
`ξ = -ᾱ + h(θ + ᾱ) + 2π n(θ, ᾱ)` for a function `h` and an integer field `n`. -/
theorem expCovariant_iff_exists (hN : Nf ≠ 0) (ξ : ℝ → ℝ → ℝ) :
    ExpCovariant Nf ξ ↔
      ∃ (h : ℝ → ℝ) (n : ℝ → ℝ → ℤ), ∀ θ α : ℝ, ξ θ α = -α + h (θ + α) + 2 * π * n θ α := by
  constructor
  · intro hE
    have key : ∀ θ α : ℝ, ∃ m : ℤ, ξ θ α = -α + ξ (θ + α) 0 + 2 * π * m := by
      intro θ α
      obtain ⟨m, hm⟩ := hE θ α (α / (2 * Nf))
      rw [two_mul_Nf_mul_div hN, sub_self] at hm
      exact ⟨-m, by push_cast; linarith⟩
    choose n hn using key
    exact ⟨fun s => ξ s 0, n, hn⟩
  · rintro ⟨h, n, hξ⟩ θ α β
    refine ⟨n (θ + 2 * Nf * β) (α - 2 * Nf * β) - n θ α, ?_⟩
    rw [hξ, hξ θ α, show θ + 2 * Nf * β + (α - 2 * Nf * β) = θ + α by ring]
    push_cast
    ring

/-- **Rotated-mass basis modulo `2π`.** Under the exponential law the value at
the rotated-mass point `(0, θ̄)` is `ξ(θ, ᾱ) - θ` up to an integer multiple of
`2π` (exactly, for covariant `ξ`, by `SpurionCovariant.at_rotated_mass`). -/
theorem expCovariant_at_rotated_mass (hN : Nf ≠ 0) {ξ : ℝ → ℝ → ℝ} (hE : ExpCovariant Nf ξ)
    (θ α : ℝ) : ∃ m : ℤ, ξ 0 (θ + α) = ξ θ α - θ + 2 * π * m := by
  obtain ⟨m, hm⟩ := hE θ α (-θ / (2 * Nf))
  rw [two_mul_Nf_mul_div hN, show θ + -θ = 0 by ring, show α - -θ = θ + α by ring] at hm
  exact ⟨m, by linarith⟩

/-! ## Continuity along orbits -/

/-- **Local exactness.** Under the exponential law, continuity of
`t ↦ ξ(θ + t, ᾱ - t)` on a preconnected `s ∋ 0` makes the law exact on `s`. -/
theorem exact_on_of_continuousOn (hN : Nf ≠ 0) {ξ : ℝ → ℝ → ℝ} (hE : ExpCovariant Nf ξ)
    (θ α : ℝ) {s : Set ℝ} (hs : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    (hc : ContinuousOn (fun t => ξ (θ + t) (α - t)) s) :
    ∀ t ∈ s, ξ (θ + t) (α - t) = ξ θ α + t := by
  intro t ht
  have hδ : ContinuousOn (fun t => ξ (θ + t) (α - t) - ξ θ α - t) s :=
    (hc.sub continuousOn_const).sub continuousOn_id
  have hint : ∀ u ∈ s, ∃ k : ℤ, ξ (θ + u) (α - u) - ξ θ α - u = 2 * π * k := by
    intro u _
    obtain ⟨m, hm⟩ := hE θ α (u / (2 * Nf))
    rw [two_mul_Nf_mul_div hN] at hm
    exact ⟨m, by linarith⟩
  have := const_of_two_pi_int_valued hs hδ hint ht h0
  simp only [add_zero, sub_zero, sub_self] at this
  linarith

/-- **Orbit continuity removes the integer.** -/
theorem covariant_of_expCovariant_orbitContinuous (hN : Nf ≠ 0) {ξ : ℝ → ℝ → ℝ}
    (hE : ExpCovariant Nf ξ) (hC : OrbitContinuous ξ) : SpurionCovariant Nf ξ := by
  intro θ α β
  exact exact_on_of_continuousOn hN hE θ α isPreconnected_univ (Set.mem_univ 0)
    (hC θ α).continuousOn _ (Set.mem_univ _)

/-- The exact law gives the exponential law. -/
theorem expCovariant_of_covariant {ξ : ℝ → ℝ → ℝ} (hξ : SpurionCovariant Nf ξ) :
    ExpCovariant Nf ξ :=
  fun θ α β => ⟨0, by rw [hξ θ α β]; push_cast; ring⟩

/-- The exact law gives orbit continuity. -/
theorem orbitContinuous_of_covariant (hN : Nf ≠ 0) {ξ : ℝ → ℝ → ℝ}
    (hξ : SpurionCovariant Nf ξ) : OrbitContinuous ξ := by
  intro θ α
  have : (fun t => ξ (θ + t) (α - t)) = fun t => ξ θ α + t := by
    funext t
    have := hξ θ α (t / (2 * Nf))
    rwa [two_mul_Nf_mul_div hN] at this
  rw [this]
  exact continuous_const.add continuous_id

/-- **Exact covariance = complex-term invariance + orbit continuity**
(nonsingular `U`). -/
theorem covariant_iff_detTermInvariant_and_orbitContinuous (hN : Nf ≠ 0) {ξ : ℝ → ℝ → ℝ}
    {U : Matrix (Fin Nf) (Fin Nf) ℂ} (hU : U.det ≠ 0) :
    SpurionCovariant Nf ξ ↔ DetTermInvariant Nf ξ U ∧ OrbitContinuous ξ := by
  constructor
  · intro hξ
    exact ⟨(detTermInvariant_iff_expCovariant hU).mpr (expCovariant_of_covariant hξ),
      orbitContinuous_of_covariant hN hξ⟩
  · rintro ⟨hD, hC⟩
    exact covariant_of_expCovariant_orbitContinuous hN
      ((detTermInvariant_iff_expCovariant hU).mp hD) hC

/-! ## Singular `U` -/

/-- **Singular `U`: no constraint from the complex term.** -/
theorem detTermInvariant_of_det_eq_zero {U : Matrix (Fin Nf) (Fin Nf) ℂ} (hU : U.det = 0)
    (ξ : ℝ → ℝ → ℝ) : DetTermInvariant Nf ξ U := by
  intro θ α β
  simp [detTerm, hU]

/-- **Singular `U`: no constraint from the real sum.** -/
theorem detSumInvariant_of_det_eq_zero {U : Matrix (Fin Nf) (Fin Nf) ℂ} (hU : U.det = 0)
    (ξ : ℝ → ℝ → ℝ) : DetSumInvariant Nf ξ U := by
  intro θ α β
  simp [detSum, det_conjTranspose, hU]

/-- **Example with `U = 0`.** `ξ ≡ 0` leaves both terms invariant for `U = 0`
but does not obey the exponential law. -/
theorem zero_lift_singular (hN : Nf ≠ 0) :
    DetTermInvariant Nf (fun _ _ => 0) 0 ∧ DetSumInvariant Nf (fun _ _ => 0) 0 ∧
      ¬ ExpCovariant Nf (fun _ _ => 0) := by
  have : Nonempty (Fin Nf) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  refine ⟨detTermInvariant_of_det_eq_zero det_zero _,
    detSumInvariant_of_det_eq_zero det_zero _, ?_⟩
  intro h
  obtain ⟨m, hm⟩ := h 0 0 (π / (2 * Nf))
  rw [two_mul_Nf_mul_div hN] at hm
  exact pi_add_two_pi_int_ne_zero m (by linarith)

/-! ## A discontinuous lift -/

/-- The lift `ξ(θ, ᾱ) = -ᾱ + 2π⌊ᾱ⌋`. -/
noncomputable def floorLift (_θ α : ℝ) : ℝ := -α + 2 * π * ⌊α⌋

theorem floorLift_expCovariant : ExpCovariant Nf floorLift := by
  intro θ α β
  refine ⟨⌊α - 2 * Nf * β⌋ - ⌊α⌋, ?_⟩
  simp only [floorLift]
  push_cast
  ring

/-- `floorLift` leaves the complex term invariant for every `U`. -/
theorem floorLift_detTermInvariant (U : Matrix (Fin Nf) (Fin Nf) ℂ) :
    DetTermInvariant Nf floorLift U := by
  by_cases hU : U.det = 0
  · exact detTermInvariant_of_det_eq_zero hU _
  · exact (detTermInvariant_iff_expCovariant hU).mpr floorLift_expCovariant

theorem floorLift_not_covariant (hN : Nf ≠ 0) : ¬ SpurionCovariant Nf floorLift := by
  intro h
  have := h 0 0 (-1 / (2 * Nf))
  rw [two_mul_Nf_mul_div hN] at this
  simp only [floorLift, zero_sub, neg_neg, Int.floor_one, Int.floor_zero, Int.cast_one,
    Int.cast_zero, mul_one, mul_zero] at this
  linarith [pi_pos]

/-- By `covariant_of_expCovariant_orbitContinuous`, `floorLift` is discontinuous
along some orbit. -/
theorem floorLift_not_orbitContinuous (hN : Nf ≠ 0) : ¬ OrbitContinuous floorLift :=
  fun hC => floorLift_not_covariant hN
    (covariant_of_expCovariant_orbitContinuous hN floorLift_expCovariant hC)

/-- **The integer at the rotated-mass point can be nonzero.** For `floorLift` at
`(θ, ᾱ) = (1, 0)`: `ξ(0, θ + ᾱ) = ξ(θ, ᾱ) - θ + 2π`. -/
theorem floorLift_at_rotated_mass : floorLift 0 (1 + 0) = floorLift 1 0 - 1 + 2 * π := by
  simp [floorLift]

/-! ## Complex term versus real sum -/

/-- `Re(e^{ia} z) = |z| cos(a + arg z)`. -/
theorem re_exp_mul (a : ℝ) (z : ℂ) : (exp ((a : ℂ) * I) * z).re = ‖z‖ * Real.cos (a + arg z) := by
  have h : exp ((a : ℂ) * I) * z = (‖z‖ : ℂ) * exp (((a + arg z : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- The real sum is twice the real part of the complex term. -/
theorem detSum_eq (ξ : ℝ) (V : Matrix (Fin Nf) (Fin Nf) ℂ) :
    detSum ξ V = ((2 * (detTerm ξ V).re : ℝ) : ℂ) := by
  have h := det_terms_conj Nf 1 ξ 1 V
  simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at h
  rw [detSum, h, ← Complex.add_conj]
  rfl

/-- Real part of the rotated complex term. -/
theorem detTerm_rotate_re (ξ' β : ℝ) (U : Matrix (Fin Nf) (Fin Nf) ℂ) :
    (detTerm ξ' (exp (2 * I * β) • U)).re = ‖U.det‖ * Real.cos (2 * Nf * β - ξ' + arg U.det) := by
  rw [detTerm, det_phase_rotate, ← mul_assoc, ← Complex.exp_add, ← re_exp_mul]
  congr 3
  push_cast
  ring

/-- Real part of the complex term. -/
theorem detTerm_re (ξ : ℝ) (U : Matrix (Fin Nf) (Fin Nf) ℂ) :
    (detTerm ξ U).re = ‖U.det‖ * Real.cos (-ξ + arg U.det) := by
  rw [detTerm, ← re_exp_mul]
  congr 3
  push_cast
  ring

/-- **A single rotation: the real sum is weaker.** For `N_f = 1`, `U = 1`,
`β = 0`, `ξ = π/2` and `ξ' = -π/2` the real sums agree, but
`ξ' ≠ ξ + 2N_fβ + 2πm` for every integer `m`. -/
theorem detSum_single_weaker :
    detSum (-(π / 2)) (exp (2 * I * ((0 : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        detSum (π / 2) (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      ¬ ∃ m : ℤ, -(π / 2) = π / 2 + 2 * ((1 : ℕ) : ℝ) * 0 + 2 * π * m := by
  constructor
  · rw [detSum_eq, detSum_eq, detTerm_rotate_re, detTerm_re]
    simp [Real.cos_pi_div_two]
  · rintro ⟨m, hm⟩
    exact pi_add_two_pi_int_ne_zero m (by push_cast at hm; linarith)

/-- **The reflected branch cannot persist along an orbit.** If
`cos(c - s - w r) = cos(c - s - w s)` for all `r, s`, then `w r - w s ∈ 2πℤ`
for all `r, s`. -/
theorem int_of_cos_eq_along (c : ℝ) (w : ℝ → ℝ)
    (h : ∀ s r : ℝ, Real.cos (c - s - w r) = Real.cos (c - s - w s)) :
    ∀ r s : ℝ, ∃ k : ℤ, w r - w s = 2 * π * k := by
  -- step 1: equal mod `2π`, or `r - s ∈ πℤ`
  have step1 : ∀ r s : ℝ, (∃ k : ℤ, w r - w s = 2 * π * k) ∨ (∃ n : ℤ, r - s = π * n) := by
    intro r s
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp (h s r)
    · exact Or.inl ⟨k, by linarith⟩
    · obtain ⟨j, hj | hj⟩ := Real.cos_eq_cos_iff.mp (h r s)
      · exact Or.inl ⟨-j, by push_cast; linarith⟩
      · exact Or.inr ⟨k - j, by push_cast; linarith⟩
  -- `π/2` and `π/4` are not in `πℤ`
  have half : ∀ n : ℤ, π / 2 ≠ π * n := by
    intro n hn
    have h1 : π * (1 - 2 * (n : ℝ)) = 0 := by linarith
    have h2 : (1 - 2 * (n : ℝ)) = 0 := (mul_eq_zero.mp h1).resolve_left pi_ne_zero
    have h3 : (1 - 2 * n : ℤ) = 0 := by exact_mod_cast h2
    omega
  have quarter : ∀ n : ℤ, π / 4 ≠ π * n := by
    intro n hn
    have h1 : π * (1 - 4 * (n : ℝ)) = 0 := by linarith
    have h2 : (1 - 4 * (n : ℝ)) = 0 := (mul_eq_zero.mp h1).resolve_left pi_ne_zero
    have h3 : (1 - 4 * n : ℤ) = 0 := by exact_mod_cast h2
    omega
  -- `w r ≡ w q` when `q - r = π/2` or `π/4`
  have near : ∀ r q : ℝ, (q - r = π / 2 ∨ q - r = π / 4) → ∃ k : ℤ, w r - w q = 2 * π * k := by
    intro r q hq
    rcases step1 r q with hk | ⟨n, hn⟩
    · exact hk
    · exfalso
      rcases hq with hq | hq
      · exact half (-n) (by push_cast; linarith)
      · exact quarter (-n) (by push_cast; linarith)
  intro r s
  obtain ⟨k₁, hk₁⟩ := near r (r + π / 2) (Or.inl (by ring))
  obtain ⟨k₂, hk₂⟩ := near r (r + π / 4) (Or.inr (by ring))
  rcases step1 (r + π / 2) s with ⟨k, hk⟩ | ⟨n₁, hn₁⟩
  · exact ⟨k₁ + k, by push_cast; linarith⟩
  rcases step1 (r + π / 4) s with ⟨k, hk⟩ | ⟨n₂, hn₂⟩
  · exact ⟨k₂ + k, by push_cast; linarith⟩
  exact absurd (by push_cast; linarith : π / 4 = π * ((n₁ - n₂ : ℤ) : ℝ)) (quarter _)

/-- **Real-sum invariance under all rotations is the exponential law**
(nonsingular `U`). -/
theorem detSumInvariant_iff_expCovariant (hN : Nf ≠ 0) {ξ : ℝ → ℝ → ℝ}
    {U : Matrix (Fin Nf) (Fin Nf) ℂ} (hU : U.det ≠ 0) :
    DetSumInvariant Nf ξ U ↔ ExpCovariant Nf ξ := by
  constructor
  · intro hS θ α β
    set c := arg U.det
    set w : ℝ → ℝ := fun r => ξ (θ + r) (α - r) - r
    have hρ : ‖U.det‖ ≠ 0 := norm_ne_zero_iff.mpr hU
    have hcos : ∀ s r : ℝ, Real.cos (c - s - w r) = Real.cos (c - s - w s) := by
      intro s r
      have h := hS (θ + s) (α - s) ((r - s) / (2 * Nf))
      rw [detSum_eq, detSum_eq, two_mul_Nf_mul_div hN,
        show θ + s + (r - s) = θ + r by ring, show α - s - (r - s) = α - r by ring,
        Complex.ofReal_inj, detTerm_rotate_re, two_mul_Nf_mul_div hN, detTerm_re] at h
      have h' := mul_left_cancel₀ hρ (by linarith : ‖U.det‖ * Real.cos (r - s - ξ (θ + r) (α - r) + c)
        = ‖U.det‖ * Real.cos (-ξ (θ + s) (α - s) + c))
      simp only [w]
      rw [show c - s - (ξ (θ + r) (α - r) - r) = r - s - ξ (θ + r) (α - r) + c by ring,
        show c - s - (ξ (θ + s) (α - s) - s) = -ξ (θ + s) (α - s) + c by ring]
      exact h'
    obtain ⟨k, hk⟩ := int_of_cos_eq_along c w hcos (2 * Nf * β) 0
    refine ⟨k, ?_⟩
    simp only [w, add_zero, sub_zero] at hk
    linarith
  · intro hE θ α β
    rw [detSum_eq, detSum_eq, (detTermInvariant_iff_expCovariant hU).mpr hE θ α β]

/-! ## Orbit continuity versus global constants and periodicity -/

/-- **Joint continuity gives a global `2πk`.** Two lifts that are continuous on
`ℝ²` and have the same complex term `e^{-iξ}` at every point differ by one
constant `2πk`. -/
theorem lifts_differ_by_global_const {ξ₁ ξ₂ : ℝ → ℝ → ℝ}
    (h₁ : Continuous (Function.uncurry ξ₁)) (h₂ : Continuous (Function.uncurry ξ₂))
    (h : ∀ θ α : ℝ, exp (-(I * (ξ₁ θ α : ℂ))) = exp (-(I * (ξ₂ θ α : ℂ)))) :
    ∃ k : ℤ, ∀ θ α : ℝ, ξ₁ θ α = ξ₂ θ α + 2 * π * k := by
  obtain ⟨k, hk⟩ := int_of_exp_eq (h 0 0)
  refine ⟨k, fun θ α => ?_⟩
  have hg : Continuous fun t : ℝ => ξ₁ (t * θ) (t * α) - ξ₂ (t * θ) (t * α) := by
    have hp : Continuous fun t : ℝ => (t * θ, t * α) := by fun_prop
    exact (h₁.comp hp).sub (h₂.comp hp)
  have hint : ∀ t ∈ (Set.univ : Set ℝ), ∃ k : ℤ,
      ξ₁ (t * θ) (t * α) - ξ₂ (t * θ) (t * α) = 2 * π * k :=
    fun t _ => int_of_exp_eq (h _ _)
  have := const_of_two_pi_int_valued isPreconnected_univ hg.continuousOn hint
    (Set.mem_univ 1) (Set.mem_univ 0)
  simp only [one_mul, zero_mul] at this
  linarith

/-- **Covariant lifts with the same complex term differ by `2π n(θ̄)`.** If
`ξ₁, ξ₂` are both `SpurionCovariant` and `e^{-iξ₁} = e^{-iξ₂}` at every point,
then `ξ₁ - ξ₂ = 2π n(θ + ᾱ)` for an integer-valued `n : ℝ → ℤ`. -/
theorem covariant_lifts_differ (hN : Nf ≠ 0) {ξ₁ ξ₂ : ℝ → ℝ → ℝ}
    (h₁ : SpurionCovariant Nf ξ₁) (h₂ : SpurionCovariant Nf ξ₂)
    (h : ∀ θ α : ℝ, exp (-(I * (ξ₁ θ α : ℂ))) = exp (-(I * (ξ₂ θ α : ℂ)))) :
    ∃ n : ℝ → ℤ, ∀ θ α : ℝ, ξ₁ θ α = ξ₂ θ α + 2 * π * n (θ + α) := by
  obtain ⟨g₁, hg₁⟩ := (spurionCovariant_iff hN ξ₁).mp h₁
  obtain ⟨g₂, hg₂⟩ := (spurionCovariant_iff hN ξ₂).mp h₂
  have key : ∀ s : ℝ, ∃ k : ℤ, g₁ s - g₂ s = 2 * π * k := by
    intro s
    obtain ⟨k, hk⟩ := int_of_exp_eq (h s 0)
    simp only [hg₁, hg₂, neg_zero, zero_add, add_zero] at hk
    exact ⟨k, by linarith⟩
  choose n hn using key
  refine ⟨n, fun θ α => ?_⟩
  rw [hg₁, hg₂]
  linarith [hn (θ + α)]

/-- **Orbit continuity does not give a global constant.** `-ᾱ` and
`-ᾱ + 2π⌊θ + ᾱ⌋` are both exactly covariant (so orbit-continuous) and have the
same complex term at every point, but their difference is not a constant
`2πk`. -/
theorem orbit_lifts_not_global (hN : Nf ≠ 0) :
    SpurionCovariant Nf (fun _ α => -α) ∧
      SpurionCovariant Nf (fun θ α => -α + 2 * π * ⌊θ + α⌋) ∧
      OrbitContinuous (fun θ α => -α + 2 * π * ⌊θ + α⌋) ∧
      (∀ θ α : ℝ, exp (-(I * ((-α + 2 * π * ⌊θ + α⌋ : ℝ) : ℂ))) = exp (-(I * ((-α : ℝ) : ℂ)))) ∧
      ¬ ∃ k : ℤ, ∀ θ α : ℝ, -α + 2 * π * ⌊θ + α⌋ = -α + 2 * π * k := by
  have hcov : SpurionCovariant Nf (fun θ α => -α + 2 * π * ⌊θ + α⌋) := by
    intro θ α β
    simp only
    rw [show θ + 2 * Nf * β + (α - 2 * Nf * β) = θ + α by ring]
    ring
  refine ⟨negAlpha_covariant Nf, hcov, orbitContinuous_of_covariant hN hcov,
    fun θ α => exp_neg_I_add_two_pi_int _ _, ?_⟩
  rintro ⟨k, hk⟩
  have h0 := hk 0 0
  have h1 := hk 1 0
  simp only [add_zero, neg_zero, zero_add, Int.floor_zero, Int.floor_one, Int.cast_zero,
    Int.cast_one, mul_zero, mul_one] at h0 h1
  linarith [pi_pos]

/-- **Orbit continuity versus periodicity in `θ`.** The option `ξ = θ` is
covariant and orbit-continuous, and its complex term is `2π`-periodic in `θ`,
but `ξ` itself is not `2π`-periodic in `θ`. -/
theorem theta_option_not_periodic (hN : Nf ≠ 0) :
    SpurionCovariant Nf (fun θ _ => θ) ∧ OrbitContinuous (fun θ (_ : ℝ) => θ) ∧
      (∀ θ : ℝ, exp (-(I * ((θ + 2 * π : ℝ) : ℂ))) = exp (-(I * (θ : ℂ)))) ∧
      ∀ θ : ℝ, θ + 2 * π ≠ θ := by
  refine ⟨theta_covariant Nf, orbitContinuous_of_covariant hN (theta_covariant Nf), fun θ => ?_,
    fun θ h => by linarith [pi_pos]⟩
  have := exp_neg_I_add_two_pi_int θ 1
  simpa using this

def t001_44_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-04"
  leanDecl := "LeanHEP.Topics.StrongCP.PhaseLifts.covariant_iff_detTermInvariant_and_orbitContinuous"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 180
    lineEnd := 182
  }
  assumptions := ["Ai:2025quf#ASSUMP-03"]
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.PhaseLifts
