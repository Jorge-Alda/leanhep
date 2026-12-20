import LeanHEP.Topics.StrongCP.Extensions.T001_96
import Mathlib.Tactic

/-!
# Blind Adversarial Review Witness — `R001-96` (auditing `T001-96`)

Independent verification witnesses for `LeanHEP.Topics.StrongCP.Extensions.T001_96`
(`Ai:2020ptm#EXT-01`, `ANOM-001-15`), verdict: **certified**.

This module proves:
1. `r001_96_nonvacuous_singlet_witness`: concrete non-degenerate instantiation
   `(f, b, lam, ξ, M) = (1, 2, 3, 0, 0)` verifying kinetic normalization `1/2` and
   exact curvature `singlet_mass_sq = 36 > 0` at `s = 0`, and the quartic remainder
   bound at `s = 1/5` (with `|(√6 / 1) * (1/5)| ≤ 1`).
2. `r001_96_nonvacuous_stationarity_witness`: concrete non-zero-phase instantiation
   `(f, b, lam, ξ) = (1, 2, 1, 0)`, `m = ![1, 1, 1]`, `α = ![π/2, -π/2, 0]`,
   `φ = ![0, 0, 0]` (`θ = ![-π/2, π/2, 0] ≠ 0`) satisfying both shifted and
   unshifted stationarity equations and `unshiftedPotential_translate`, plus
   `determinant_scale_iff` at `(f, lam, b, m, K) = (1, 3, 2, 1, 1)`.
3. `r001_96_f_zero_kinetic_fails`: confirms `hf : f ≠ 0` is genuinely required
   in `singlet_kinetic_trace` (at `f = 0, s = 0`, both `0^2 / 4 = 0` and
   `singletVelocity 0 0 = 0` under Lean's total division `x / 0 = 0`, yielding `0 ≠ 1/2`).
4. `r001_96_xi_pi_flips_singlet_curvature`: confirms `ξ = 0` is genuinely needed
   for positive curvature at `s = 0` (at `M = 0, ξ = π`, the second derivative at
   `s = 0` equals `-12 * |lam| * f ^ 2 < 0` for `f ≠ 0, lam ≠ 0`).
5. `r001_96_xi_shifted_minimum_curvature`: shows that for arbitrary `ξ : ℝ` and
   `f ≠ 0`, shifting the singlet coordinate to `s₀ = ξ * f / √6` restores the
   exact curvature `+12 * |lam| * f ^ 2` for `M = 0`.
6. `r001_96_nonzero_mass_curvature_shift`: for `f ≠ 0`, `M = massMatrix m 0`,
   and `ξ = 0`, the curvature at `s = 0` shifts from `12 * |lam| * f ^ 2` by
   `+(2 / 3) * b * ∑ i, m i`.

Note: `T001_96.lean` accurately scopes its public summary and `Ai:2020ptm#EXT-01`
to three massless flavours (`M = 0`), zero determinant phase (`ξ = 0`), `f ≠ 0`,
and diagonal unitary fields.

Signed-By: @Jorge-Alda | model: gemini-4-helium | effort: xhigh
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_96

open LeanHEP.Topics.StrongCP.Extensions.T001_96

noncomputable section

/-- Non-vacuous and non-degenerate witness for the singlet kinetic normalization,
positive curvature `12 * |3| * 1^2 = 36`, and quartic remainder at `s = 1/5`. -/
theorem r001_96_nonvacuous_singlet_witness :
    ((1 : ℝ) ^ 2 / 4) *
        (Matrix.trace (singletVelocity 1 0 * (singletVelocity 1 0).conjTranspose)).re = 1 / 2 ∧
    deriv (deriv (fun s => matrixPotential 1 2 3 0 0 (singletPath 1 s))) 0 = 36 ∧
    (0 : ℝ) < deriv (deriv (fun s => matrixPotential 1 2 3 0 0 (singletPath 1 s))) 0 ∧
    |singletPotential 1 3 (1 / 5) - (-(2 * |(3 : ℝ)| * 1 ^ 4) + 6 * |(3 : ℝ)| * 1 ^ 2 * (1 / 5) ^ 2)| ≤
      (15 / 4 : ℝ) * |(3 : ℝ)| * (1 / 5) ^ 4 := by
  have hk := singlet_kinetic_trace 1 0 (by norm_num)
  have hm : deriv (deriv (fun s => matrixPotential 1 2 3 0 0 (singletPath 1 s))) 0 = 36 := by
    rw [singlet_mass_sq (by norm_num) 2 3]
    norm_num
  have hbound : |(Real.sqrt 6 / (1 : ℝ)) * (1 / 5)| ≤ 1 := by
    have hs6 : Real.sqrt 6 ≤ 5 := by
      have h : (6 : ℝ) ≤ 5 ^ 2 := by norm_num
      exact (Real.sqrt_le_iff.mpr ⟨by norm_num, h⟩)
    rw [div_one, abs_of_nonneg (by positivity)]
    linarith
  have hq := singletPotential_quartic_remainder (by norm_num : (1 : ℝ) ≠ 0) 3 (1 / 5) hbound
  exact ⟨hk, hm, by linarith, hq⟩

/-- Non-vacuous witness for `unshiftedPotential_translate`, `unshiftedPotential_stationary_iff`,
`shiftedPotential_stationary_iff`, and `determinant_scale_iff` with nonzero quark mass phases
`α = ![π/2, -π/2, 0]`, `φ = ![0, 0, 0]`, and `θ = φ - α = ![-π/2, π/2, 0]`. -/
theorem r001_96_nonvacuous_stationarity_witness :
    let m : Fin 3 → ℝ := ![1, 1, 1]
    let α : Fin 3 → ℝ := ![Real.pi / 2, -(Real.pi / 2), 0]
    let φ : Fin 3 → ℝ := ![0, 0, 0]
    let θ : Fin 3 → ℝ := fun i => φ i - α i
    θ ≠ 0 ∧
    unshiftedPotential 1 2 1 0 m α θ = shiftedPotential 1 2 1 0 m α φ ∧
    (∀ i, deriv (fun t => unshiftedPotential 1 2 1 0 m α (Function.update θ i t)) (θ i) = 0) ∧
    (∀ i, deriv (fun t => shiftedPotential 1 2 1 0 m α (Function.update φ i t)) (φ i) = 0) ∧
    (1 * (2 * (1 : ℝ) ^ 2 * 1) < |(3 : ℝ)| * 1 ^ 4 ↔ 1 * (2 * (1 : ℝ)) < |(3 : ℝ)| * 1 ^ 2) := by
  dsimp only
  have hne : (fun i : Fin 3 => (![0, 0, 0] : Fin 3 → ℝ) i - ![Real.pi / 2, -(Real.pi / 2), 0] i) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply, zero_sub, neg_eq_zero] at h0
    linarith [Real.pi_pos]
  have htr := unshiftedPotential_translate 1 2 1 0 ![1, 1, 1] ![Real.pi / 2, -(Real.pi / 2), 0] ![0, 0, 0]
  have hsumα : ∑ j : Fin 3, (![Real.pi / 2, -(Real.pi / 2), 0] : Fin 3 → ℝ) j = 0 := by
    simp [Fin.sum_univ_three]
  have hsumφ : ∑ j : Fin 3, (![0, 0, 0] : Fin 3 → ℝ) j = 0 := by
    simp [Fin.sum_univ_three]
  have hsh : ∀ i : Fin 3,
      deriv (fun t => shiftedPotential 1 2 1 0 ![1, 1, 1] ![Real.pi / 2, -(Real.pi / 2), 0]
        (Function.update ![0, 0, 0] i t)) ((![0, 0, 0] : Fin 3 → ℝ) i) = 0 := by
    rw [shiftedPotential_stationary_iff]
    intro i
    rw [hsumα, hsumφ]
    fin_cases i <;> simp
  have hun : ∀ i : Fin 3,
      deriv (fun t => unshiftedPotential 1 2 1 0 ![1, 1, 1] ![Real.pi / 2, -(Real.pi / 2), 0]
        (Function.update (fun j => (![0, 0, 0] : Fin 3 → ℝ) j - ![Real.pi / 2, -(Real.pi / 2), 0] j) i t))
        ((fun j => (![0, 0, 0] : Fin 3 → ℝ) j - ![Real.pi / 2, -(Real.pi / 2), 0] j) i) = 0 := by
    rw [unshiftedPotential_stationary_iff]
    intro i
    have hsumθ : ∑ j : Fin 3,
        ((![0, 0, 0] : Fin 3 → ℝ) j - (![Real.pi / 2, -(Real.pi / 2), 0] : Fin 3 → ℝ) j) = 0 := by
      simp [Fin.sum_univ_three]
    rw [hsumθ]
    fin_cases i <;> simp
  exact ⟨hne, htr, hun, hsh, determinant_scale_iff (by norm_num : (1 : ℝ) ≠ 0) 3 2 1 1⟩

/-- Boundary check: `hf : f ≠ 0` is genuinely required in `singlet_kinetic_trace`;
at `f = 0`, the kinetic expression equals `0 ≠ 1/2`. -/
theorem r001_96_f_zero_kinetic_fails :
    ((0 : ℝ) ^ 2 / 4) *
        (Matrix.trace (singletVelocity 0 0 * (singletVelocity 0 0).conjTranspose)).re = 0 ∧
    ((0 : ℝ) ^ 2 / 4) *
        (Matrix.trace (singletVelocity 0 0 * (singletVelocity 0 0).conjTranspose)).re ≠ 1 / 2 := by
  simp

/-- Boundary check: at `M = 0` and `ξ = π`, the curvature of `matrixPotential` at `s = 0`
along `singletPath f s` flips to `-12 * |lam| * f ^ 2` (strictly negative when `f ≠ 0, lam ≠ 0`). -/
theorem r001_96_xi_pi_flips_singlet_curvature {f : ℝ} (hf : f ≠ 0) (b : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    deriv (deriv (fun s => matrixPotential f b lam Real.pi 0 (singletPath f s))) 0 =
      -(12 * |lam| * f ^ 2) ∧
    deriv (deriv (fun s => matrixPotential f b lam Real.pi 0 (singletPath f s))) 0 < 0 := by
  have hfun : (fun s => matrixPotential f b lam Real.pi 0 (singletPath f s)) =
      fun s => -(singletPotential f lam s) := by
    funext s
    have hcos : Real.cos (-Real.pi + (Real.sqrt 6 / f) * s) = -Real.cos ((Real.sqrt 6 / f) * s) := by
      rw [show -Real.pi + (Real.sqrt 6 / f) * s = (Real.sqrt 6 / f) * s - Real.pi by ring,
        Real.cos_sub_pi]
    simp only [matrixPotential, singletPotential, zero_mul, Matrix.conjTranspose_zero, add_zero,
      Matrix.trace_zero, Complex.zero_re, mul_zero, zero_sub, singlet_determinant, ← unitPhase_add,
      Complex.add_re, Complex.star_def, Complex.conj_re, unitPhase_re, hcos]
    ring
  have hd1 : deriv (fun s => -(singletPotential f lam s)) = fun s => -(deriv (singletPotential f lam) s) := by
    funext s
    exact deriv.neg
  have hd2 : deriv (deriv (fun s => -(singletPotential f lam s))) 0 =
      -(deriv (deriv (singletPotential f lam)) 0) := by
    rw [hd1]
    exact deriv.neg
  have heq : deriv (deriv (fun s => matrixPotential f b lam Real.pi 0 (singletPath f s))) 0 =
      -(12 * |lam| * f ^ 2) := by
    rw [hfun, hd2, singletPotential_second_deriv_zero hf lam]
  have hpos : 0 < 12 * |lam| * f ^ 2 := by
    have ha : 0 < |lam| := abs_pos.mpr hlam
    have hf2 : 0 < f ^ 2 := sq_pos_of_ne_zero hf
    positivity
  exact ⟨heq, by linarith⟩

/-- For arbitrary `ξ : ℝ` and `f ≠ 0`, shifting the singlet coordinate to `s₀ = ξ * f / √6`
restores the exact curvature `12 * |lam| * f ^ 2` for `M = 0`. -/
theorem r001_96_xi_shifted_minimum_curvature {f : ℝ} (hf : f ≠ 0) (b lam ξ : ℝ) :
    let s₀ := ξ * f / Real.sqrt 6
    deriv (deriv (fun s => matrixPotential f b lam ξ 0 (singletPath f (s₀ + s)))) 0 =
      12 * |lam| * f ^ 2 := by
  dsimp only
  have hs6_ne : Real.sqrt 6 ≠ 0 := by positivity
  have hfun : (fun s => matrixPotential f b lam ξ 0 (singletPath f (ξ * f / Real.sqrt 6 + s))) =
      singletPotential f lam := by
    funext s
    have hphase : -ξ + Real.sqrt 6 / f * (ξ * f / Real.sqrt 6 + s) = Real.sqrt 6 / f * s := by
      field_simp [hf, hs6_ne]
      ring
    simp only [matrixPotential, singletPotential, zero_mul, Matrix.conjTranspose_zero, add_zero,
      Matrix.trace_zero, Complex.zero_re, mul_zero, zero_sub, singlet_determinant, ← unitPhase_add,
      Complex.add_re, Complex.star_def, Complex.conj_re, unitPhase_re, hphase]
    ring
  rw [hfun, singletPotential_second_deriv_zero hf lam]

/-- For `f ≠ 0`, diagonal real masses `M = massMatrix m 0` (any `m : Fin 3 → ℝ`), and `ξ = 0`,
the singlet curvature at `s = 0` shifts from `12 * |lam| * f ^ 2` by
`+(2 / 3) * b * ∑ i, m i`. -/
theorem r001_96_nonzero_mass_curvature_shift {f : ℝ} (hf : f ≠ 0) (b lam : ℝ) (m : Fin 3 → ℝ) :
    deriv (deriv (fun s => matrixPotential f b lam 0 (massMatrix m 0) (singletPath f s))) 0 =
      12 * |lam| * f ^ 2 + (2 / 3 : ℝ) * b * ∑ i, m i := by
  have hfun : (fun s => matrixPotential f b lam 0 (massMatrix m 0) (singletPath f s)) =
      fun s => -(b * f ^ 2 * ∑ i, m i) * Real.cos ((Real.sqrt (2 / 3) / f) * s) +
        singletPotential f lam s := by
    funext s
    have hsp : singletPath f s = vacuumMatrix (fun _ => (Real.sqrt (2 / 3) / f) * s) := rfl
    rw [hsp, matrixPotential_diagonal]
    simp only [unshiftedPotential, singletPotential, Pi.zero_apply, add_zero, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h3 : 3 * (Real.sqrt (2 / 3) / f * s) = Real.sqrt 6 / f * s := by
      have hroot : 3 * Real.sqrt (2 / 3) = Real.sqrt 6 := by
        calc
          _ = Real.sqrt 9 * Real.sqrt (2 / 3) := by norm_num
          _ = Real.sqrt (9 * (2 / 3)) := (Real.sqrt_mul (by norm_num) _).symm
          _ = _ := by norm_num
      rw [← hroot]
      ring
    simp only [zero_sub, Real.cos_neg]
    rw [mul_assoc 3, h3]
    ring
  rw [hfun]
  let ω := Real.sqrt (2 / 3) / f
  let c := -(b * f ^ 2 * ∑ i, m i)
  have hω : ∀ s, HasDerivAt (fun t : ℝ => ω * t) ω s := fun s => by
    simpa using (hasDerivAt_id s).const_mul ω
  have hd1 : deriv (fun s => c * Real.cos (ω * s) + singletPotential f lam s) =
      fun s => c * (-Real.sin (ω * s) * ω) + deriv (singletPotential f lam) s := by
    funext s
    have h1 := (hω s).cos.const_mul c
    have h2 : HasDerivAt (singletPotential f lam)
        (-(2 * |lam| * f ^ 4) * (-Real.sin ((Real.sqrt 6 / f) * s) * (Real.sqrt 6 / f))) s :=
      (singletPhase_hasDerivAt f s).cos.const_mul (-(2 * |lam| * f ^ 4))
    have hadd := h1.add h2
    rw [show (fun s => c * Real.cos (ω * s) + singletPotential f lam s) =
      (fun y => c * Real.cos (ω * y)) + singletPotential f lam from rfl,
      hadd.deriv, h2.deriv]
  rw [hd1]
  have hm2 : HasDerivAt (fun s => c * (-Real.sin (ω * s) * ω)) (-(c * ω ^ 2)) 0 := by
    have h := (((hω 0).sin.neg).mul_const ω).const_mul c
    simp only [Pi.neg_apply, mul_zero, Real.cos_zero, one_mul] at h
    convert h using 1
    ring
  have hs2 : HasDerivAt (deriv (singletPotential f lam)) (12 * |lam| * f ^ 2) 0 := by
    rw [singletPotential_deriv]
    have h := ((((singletPhase_hasDerivAt f 0).sin.neg).mul_const (Real.sqrt 6 / f)).const_mul
      (-(2 * |lam| * f ^ 4)))
    simp only [Pi.neg_apply, mul_zero, Real.cos_zero, one_mul] at h
    convert h using 1
    calc
      12 * |lam| * f ^ 2 = 2 * |lam| * f ^ 2 * (f ^ 2 * (Real.sqrt 6 / f) ^ 2) := by
        rw [singletPhase_frequency_sq hf]; ring
      _ = _ := by ring
  have hadd2 := hm2.add hs2
  rw [show (fun s => c * (-Real.sin (ω * s) * ω) + deriv (singletPotential f lam) s) =
    (fun s => c * (-Real.sin (ω * s) * ω)) + deriv (singletPotential f lam) from rfl,
    hadd2.deriv]
  have hcω : -(c * ω ^ 2) = (2 / 3 : ℝ) * b * ∑ i, m i := by
    dsimp [c, ω]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    field_simp [hf]
  linarith

end

end LeanHEP.Topics.StrongCP.Audits.R001_96
