import LeanHEP.Common.Provenance
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Singlet mass and vacuum angles in the three-flavour chiral Lagrangian

We restrict the mass trace and determinant of Ai:2020ptm (arXiv:2001.07152v5,
`CPlimits.tex` L1630–1644, eq:LC) to diagonal fields. Translating each vacuum
angle by the corresponding quark mass phase leaves the potential unchanged
as a function of the physical field. In both parametrizations differentiation
gives the coefficient `2 |λ| f⁴` in the determinant contribution to stationarity
(L1663–1670).

For zero quark masses and determinant phase, take the three diagonal angles
equal to `√(2/3) s/f`. For `f ≠ 0` the kinetic trace gives a coefficient of
one half for the singlet coordinate. The curvature at the identity is
`12 |λ| f²`, correcting the coefficient at L1655. The local error bound below
also gives the quadratic expansion of the potential in this coordinate.

Literature extension `Ai:2020ptm#EXT-01`, task T001-96, anomaly ANOM-001-15.
Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_96

noncomputable section

open scoped Matrix

/-- A diagonal entry of the vacuum field with real angle `t`. -/
def unitPhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

lemma unitPhase_add (s t : ℝ) : unitPhase (s + t) = unitPhase s * unitPhase t := by
  simp [unitPhase, add_mul, Complex.exp_add]

lemma unitPhase_re (t : ℝ) : (unitPhase t).re = Real.cos t :=
  Complex.exp_ofReal_mul_I_re t

/-- Three diagonal quark masses with their individual phases. -/
def massMatrix (m α : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i => (m i : ℂ) * unitPhase (α i)

/-- The three vacuum angles in the unshifted parametrization. -/
def vacuumMatrix (θ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i => unitPhase (θ i)

theorem det_vacuumMatrix (θ : Fin 3 → ℝ) :
    (vacuumMatrix θ).det = unitPhase (∑ i, θ i) := by
  simp [vacuumMatrix, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.sum_univ_succ, unitPhase_add]

lemma massTrace_re (m α θ : Fin 3 → ℝ) :
    (Matrix.trace (massMatrix m α * vacuumMatrix θ)).re =
      ∑ i, m i * Real.cos (θ i + α i) := by
  simp only [massMatrix, vacuumMatrix, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    mul_assoc, ← unitPhase_add]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, unitPhase_re]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm (α i) (θ i)]

/-- Static potential from the mass trace and the determinant in the chiral Lagrangian.
The two determinant terms are complex conjugates. -/
def matrixPotential (f b lam ξ : ℝ) (M U : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  let z := unitPhase (-ξ) * U.det
  let mass := (Matrix.trace (M * U + (M * U)ᴴ)).re
  (-(b * f ^ 2 / 2)) * mass - |lam| * f ^ 4 * (z + star z).re

/-- Potential on the three fixed-modulus angular variables before translating the angles. -/
def unshiftedPotential (f b lam ξ : ℝ) (m α θ : Fin 3 → ℝ) : ℝ :=
  -(b * f ^ 2) * (∑ i, m i * Real.cos (θ i + α i)) - 2 * |lam| * f ^ 4 * Real.cos (ξ - ∑ i, θ i)

theorem matrixPotential_diagonal (f b lam ξ : ℝ) (m α θ : Fin 3 → ℝ) :
    matrixPotential f b lam ξ (massMatrix m α) (vacuumMatrix θ) =
      unshiftedPotential f b lam ξ m α θ := by
  have hphase : -ξ + ∑ i, θ i = -(ξ - ∑ i, θ i) := by ring
  simp only [matrixPotential, unshiftedPotential, Matrix.trace_add, Matrix.trace_conjTranspose,
    Complex.add_re, Complex.star_def, Complex.conj_re, massTrace_re, det_vacuumMatrix,
    ← unitPhase_add, unitPhase_re, hphase, Real.cos_neg]
  ring

/-- The translated potential, with the three mass phases absorbed into the angles. -/
def shiftedPotential (f b lam ξ : ℝ) (m α φ : Fin 3 → ℝ) : ℝ :=
  -(b * f ^ 2) * (∑ i, m i * Real.cos (φ i)) -
    2 * |lam| * f ^ 4 * Real.cos (ξ + (∑ i, α i) - ∑ i, φ i)

theorem unshiftedPotential_translate (f b lam ξ : ℝ) (m α φ : Fin 3 → ℝ) :
    unshiftedPotential f b lam ξ m α (fun i => φ i - α i) =
      shiftedPotential f b lam ξ m α φ := by
  simp only [unshiftedPotential, shiftedPotential, sub_add_cancel, Finset.sum_sub_distrib]
  rw [show ξ - ((∑ i, φ i) - ∑ i, α i) = ξ + (∑ i, α i) - ∑ i, φ i by ring]

/-- First derivative on the coordinate line obtained by varying angle `i`. -/
theorem unshiftedPotential_hasDerivAt (f b lam ξ : ℝ) (m α θ : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t => unshiftedPotential f b lam ξ m α (Function.update θ i t))
      (b * f ^ 2 * m i * Real.sin (θ i + α i) - 2 * |lam| * f ^ 4 * Real.sin (ξ - ∑ j, θ j)) (θ i) := by
  have hang (j : Fin 3) : HasDerivAt (fun t : ℝ => Function.update θ i t j)
      (if j = i then 1 else 0) (θ i) := by
    by_cases h : j = i
    · subst j
      simpa using hasDerivAt_id' (θ i)
    · simpa [Function.update_of_ne h, h] using hasDerivAt_const (θ i) (θ j)
  have hmass (j : Fin 3) :
      HasDerivAt (fun t : ℝ => m j * Real.cos (Function.update θ i t j + α j))
        (if j = i then m i * -Real.sin (θ i + α i) else 0) (θ i) := by
    by_cases h : j = i
    · subst j
      simpa using (((hang i).add_const (α i)).cos.const_mul (m i))
    · simpa [h, Function.update_of_ne h] using hasDerivAt_const (θ i)
        (m j * Real.cos (θ j + α j))
  have hs : HasDerivAt (fun t : ℝ => ∑ j, Function.update θ i t j) 1 (θ i) := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hang j)
  have hm : HasDerivAt (fun t : ℝ => ∑ j, m j * Real.cos (Function.update θ i t j + α j))
      (m i * -Real.sin (θ i + α i)) (θ i) := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hmass j)
  have hd := (hm.const_mul (-(b * f ^ 2))).sub (((hs.const_sub ξ).cos).const_mul (2 * |lam| * f ^ 4))
  convert hd using 1
  · rfl
  · simp
    ring

/-- First derivative on a coordinate line in the translated angles. -/
theorem shiftedPotential_hasDerivAt (f b lam ξ : ℝ) (m α φ : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t => shiftedPotential f b lam ξ m α (Function.update φ i t))
      (b * f ^ 2 * m i * Real.sin (φ i) - 2 * |lam| * f ^ 4 * Real.sin (ξ + (∑ j, α j) - ∑ j, φ j))
      (φ i) := by
  simpa [unshiftedPotential, shiftedPotential] using
    unshiftedPotential_hasDerivAt f b lam (ξ + ∑ j, α j) m 0 φ i

/-- All three angular derivatives vanish precisely when the three balance equations hold. -/
theorem unshiftedPotential_stationary_iff (f b lam ξ : ℝ) (m α θ : Fin 3 → ℝ) :
    (∀ i, deriv (fun t => unshiftedPotential f b lam ξ m α (Function.update θ i t)) (θ i) = 0) ↔
      ∀ i, b * f ^ 2 * m i * Real.sin (θ i + α i) = 2 * |lam| * f ^ 4 * Real.sin (ξ - ∑ j, θ j) := by
  simp only [(unshiftedPotential_hasDerivAt f b lam ξ m α θ _).deriv, sub_eq_zero]

theorem shiftedPotential_stationary_iff (f b lam ξ : ℝ) (m α φ : Fin 3 → ℝ) :
    (∀ i, deriv (fun t => shiftedPotential f b lam ξ m α (Function.update φ i t)) (φ i) = 0) ↔
      ∀ i, b * f ^ 2 * m i * Real.sin (φ i) = 2 * |lam| * f ^ 4 * Real.sin (ξ + (∑ j, α j) - ∑ j, φ j) := by
  simp only [(shiftedPotential_hasDerivAt f b lam ξ m α φ _).deriv, sub_eq_zero]

lemma coordinate_deriv_zero_of_localMin {V : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (h : IsLocalMin V x) (i : Fin 3) :
    deriv (fun t => V (Function.update x i t)) (x i) = 0 := by
  have hx : IsLocalMin V (Function.update x i (x i)) := by simpa using h
  exact (hx.comp_continuous (continuous_const.update i continuous_id).continuousAt).deriv_eq_zero

theorem unshiftedPotential_balance_of_localMin {f b lam ξ : ℝ} {m α θ : Fin 3 → ℝ}
    (h : IsLocalMin (unshiftedPotential f b lam ξ m α) θ) :
    ∀ i, b * f ^ 2 * m i * Real.sin (θ i + α i) = 2 * |lam| * f ^ 4 * Real.sin (ξ - ∑ j, θ j) :=
  (unshiftedPotential_stationary_iff ..).mp (coordinate_deriv_zero_of_localMin h)

theorem shiftedPotential_balance_of_localMin {f b lam ξ : ℝ} {m α φ : Fin 3 → ℝ}
    (h : IsLocalMin (shiftedPotential f b lam ξ m α) φ) :
    ∀ i, b * f ^ 2 * m i * Real.sin (φ i) = 2 * |lam| * f ^ 4 * Real.sin (ξ + (∑ j, α j) - ∑ j, φ j) :=
  (shiftedPotential_stationary_iff ..).mp (coordinate_deriv_zero_of_localMin h)

/-- For nonzero `f` and any comparison factor `K`, cancelling the common factor `f²`
gives the scale comparison for the determinant and one mass term. -/
theorem determinant_scale_iff {f : ℝ} (hf : f ≠ 0) (lam b m K : ℝ) :
    K * (b * f ^ 2 * m) < |lam| * f ^ 4 ↔ K * (b * m) < |lam| * f ^ 2 := by
  have h := (mul_lt_mul_iff_of_pos_right (sq_pos_of_ne_zero hf) :
    K * (b * m) * f ^ 2 < (|lam| * f ^ 2) * f ^ 2 ↔ _)
  convert h using 2 <;> ring

/-- The three-flavour singlet path with all three diagonal entries in phase. -/
def singletPath (f s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun _ => unitPhase (Real.sqrt (2 / 3) / f * s))

theorem hasDerivAt_unitPhase_mul (a s : ℝ) :
    HasDerivAt (fun t : ℝ => unitPhase (a * t))
      (unitPhase (a * s) * ((a : ℂ) * Complex.I)) s := by
  have ha : HasDerivAt (fun t : ℝ => a * t) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  exact (ha.ofReal_comp.mul_const Complex.I).cexp

/-- For nonzero `f`, the diagonal sum gives one half as the singlet kinetic coefficient. -/
theorem singlet_kinetic_normalization (f s : ℝ) (hf : f ≠ 0) :
    f ^ 2 / 4 * ∑ i : Fin 3, ‖deriv (fun t => singletPath f t i i) s‖ ^ 2 = 1 / 2 := by
  have hnorm (a : ℝ) : ‖deriv (fun t : ℝ => unitPhase (a * t)) s‖ ^ 2 = a ^ 2 := by
    rw [(hasDerivAt_unitPhase_mul a s).deriv]
    have hunit : ‖unitPhase (a * s)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp only [norm_mul, hunit, Complex.norm_real, Complex.norm_I, mul_one, one_mul,
      Real.norm_eq_abs, sq_abs]
  simp only [singletPath, Matrix.diagonal_apply_eq, hnorm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, div_pow]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  field_simp
  ring

/-- Entrywise velocity of the singlet path. -/
def singletVelocity (f s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => deriv (fun t => singletPath f t i j) s

/-- For nonzero `f`, the trace kinetic term for unit singlet velocity equals one half. -/
theorem singlet_kinetic_trace (f s : ℝ) (hf : f ≠ 0) :
    f ^ 2 / 4 * (Matrix.trace (singletVelocity f s * (singletVelocity f s).conjTranspose)).re =
      1 / 2 := by
  let d : Fin 3 → ℂ := fun i => deriv (fun t => singletPath f t i i) s
  have hd : singletVelocity f s = Matrix.diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [singletVelocity, d]
    · simp [singletVelocity, singletPath, h]
  rw [hd, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Complex.re_sum]
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  exact singlet_kinetic_normalization f s hf

/-- Aligned determinant potential along the singlet path. -/
def singletPotential (f lam s : ℝ) : ℝ :=
  -(2 * |lam| * f ^ 4) * Real.cos ((Real.sqrt 6 / f) * s)

lemma singletPhase_hasDerivAt (f s : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.sqrt 6 / f) * t) (Real.sqrt 6 / f) s := by
  simpa using (hasDerivAt_id s).const_mul (Real.sqrt 6 / f)

lemma singletPhase_frequency_sq {f : ℝ} (hf : f ≠ 0) :
    f ^ 2 * (Real.sqrt 6 / f) ^ 2 = 6 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  field_simp [hf]

lemma singletPotential_deriv (f lam : ℝ) :
    deriv (singletPotential f lam) = fun s =>
      -(2 * |lam| * f ^ 4) * (-Real.sin ((Real.sqrt 6 / f) * s) * (Real.sqrt 6 / f)) := by
  funext s
  exact ((singletPhase_hasDerivAt f s).cos.const_mul (-(2 * |lam| * f ^ 4))).deriv

/-- The aligned singlet potential is stationary at the origin. -/
theorem singletPotential_deriv_zero (f lam : ℝ) :
    deriv (singletPotential f lam) 0 = 0 := by
  simp [singletPotential_deriv]

/-- For nonzero `f`, the curvature at the origin is `12 |λ| f²`. -/
theorem singletPotential_second_deriv_zero {f : ℝ} (hf : f ≠ 0) (lam : ℝ) :
    deriv (deriv (singletPotential f lam)) 0 = 12 * |lam| * f ^ 2 := by
  rw [singletPotential_deriv]
  have h := ((((singletPhase_hasDerivAt f 0).sin.neg).mul_const (Real.sqrt 6 / f)).const_mul
    (-(2 * |lam| * f ^ 4))).deriv
  simp only [Pi.neg_apply, mul_zero, Real.cos_zero, one_mul] at h
  calc
    _ = _ := h
    _ = 2 * |lam| * f ^ 2 * (f ^ 2 * (Real.sqrt 6 / f) ^ 2) := by ring
    _ = _ := by rw [singletPhase_frequency_sq hf]; ring

/-- For nonzero `f` and phase magnitude at most one, the quadratic expansion has a quartic error bound. -/
theorem singletPotential_quartic_remainder {f : ℝ} (hf : f ≠ 0) (lam s : ℝ)
    (hs : |(Real.sqrt 6 / f) * s| ≤ 1) :
    |singletPotential f lam s - (-(2 * |lam| * f ^ 4) + 6 * |lam| * f ^ 2 * s ^ 2)| ≤
      (15 / 4 : ℝ) * |lam| * s ^ 4 := by
  let a := Real.sqrt 6 / f
  let c := 2 * |lam| * f ^ 4
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ha : f ^ 2 * a ^ 2 = 6 := singletPhase_frequency_sq hf
  have hquad : c * (a * s) ^ 2 / 2 = 6 * |lam| * f ^ 2 * s ^ 2 := by
    calc
      _ = |lam| * f ^ 2 * s ^ 2 * (f ^ 2 * a ^ 2) := by dsimp [c]; ring
      _ = _ := by rw [ha]; ring
  calc
    _ = c * |Real.cos (a * s) - (1 - (a * s) ^ 2 / 2)| := by
      change |-c * Real.cos (a * s) - (-c + 6 * |lam| * f ^ 2 * s ^ 2)| = _
      rw [← hquad]
      calc
        _ = |-(c * (Real.cos (a * s) - (1 - (a * s) ^ 2 / 2)))| := by
          congr 1
          ring
        _ = _ := by rw [abs_neg, abs_mul, abs_of_nonneg hc]
    _ ≤ c * (|a * s| ^ 4 * (5 / 96)) :=
      mul_le_mul_of_nonneg_left (Real.cos_bound hs) hc
    _ = _ := by
      rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (a * s) ^ 4)]
      calc
        _ = (5 / 48 : ℝ) * |lam| * s ^ 4 * (f ^ 2 * a ^ 2) ^ 2 := by dsimp [c]; ring
        _ = _ := by rw [ha]; ring

/-- The neutral singlet gives the same angle to each of the three diagonal entries. -/
theorem singlet_determinant (f s : ℝ) :
    (singletPath f s).det = unitPhase ((Real.sqrt 6 / f) * s) := by
  change (vacuumMatrix (fun _ => (Real.sqrt (2 / 3) / f) * s)).det = _
  rw [det_vacuumMatrix]
  congr 1
  have hroot : 3 * Real.sqrt (2 / 3) = Real.sqrt 6 := by
    calc
      _ = Real.sqrt 9 * Real.sqrt (2 / 3) := by norm_num
      _ = Real.sqrt (9 * (2 / 3)) := (Real.sqrt_mul (by norm_num) _).symm
      _ = _ := by norm_num
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← hroot]
  ring

/-- Setting the mass matrix and the determinant phase to zero restricts the
static matrix potential to a cosine in the singlet coordinate. -/
theorem matrixPotential_singlet (f b lam s : ℝ) :
    matrixPotential f b lam 0 0 (singletPath f s) = singletPotential f lam s := by
  have hz : unitPhase 0 = 1 := by simp [unitPhase]
  simp [matrixPotential, singletPotential, singlet_determinant, hz, unitPhase_re]
  ring

/-- For nonzero `f`, the squared mass is the curvature of the massless matrix potential at the
identity along the canonically normalized three-flavour singlet, at zero determinant phase. -/
theorem singlet_mass_sq {f : ℝ} (hf : f ≠ 0) (b lam : ℝ) :
    deriv (deriv (fun s => matrixPotential f b lam 0 0 (singletPath f s))) 0 =
      12 * |lam| * f ^ 2 := by
  simp only [matrixPotential_singlet]
  exact singletPotential_second_deriv_zero hf lam

/-- Provenance of the singlet curvature derived from the determinant in eq:LC. -/
def singletMassProvenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EXT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_96.singlet_mass_sq"
  kind := .extension
  source := { inspireKey := "Ai:2020ptm", arxivEprint := "2001.07152v5",
              file := "CPlimits.tex", lineStart := 1640, lineEnd := 1642,
              latexLabel := some "eq:LC" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

/-- Provenance of the balance equations in the vacuum angles of L1664. -/
def unshiftedStationarityProvenance : ProvenanceRecord :=
  { singletMassProvenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_96.unshiftedPotential_stationary_iff" }

/-- Provenance of the balance equations after translating each angle by its mass phase. -/
def shiftedStationarityProvenance : ProvenanceRecord :=
  { singletMassProvenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_96.shiftedPotential_stationary_iff" }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_96
