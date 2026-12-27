/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_169

/-!
# Adversarial Audit Witness for `T001-169` (`R001-169`)

Independent non-vacuity and non-degeneracy witnesses for
`LeanHEP.Topics.StrongCP.Extensions.T001_169`, complementing the commuting
diagonal `CartanExample` in `T001_169.lean` with genuinely non-abelian
(`c = -I`, non-commuting `M₂(ℂ)` matrices), `κ`-dependent, and nonzero
Gauss-density configurations:

1. **Exact non-abelian oscillating Yang-Mills solution (`naA`, `naE`, `naP`):**
   With `A(t) = (σ₃, cos(2t) E₊, 0)` and `E(t) = (0, 2 sin(2t) E₊, 0)` in `M₂(ℂ)`,
   the commutator `[A₀(t), A₁(t)] = 2 cos(2t) E₊` (nonzero at `t = 0`, and whenever
   `cos(2t) ≠ 0`) generates the purely non-abelian magnetic curvature
   `B₂(t) = -2 i cos(2t) E₊` (nonzero at `t = 0`). For arbitrary `κ : ℂ`, this solves
   the shifted Hamilton equations on all of `ℝ × ℝ³` and instantiates
   `canonical_gauss_on_box`, `canonical_charge_law`,
   `charge_rate_gauge_surface_on_cube`, `charge_conservation_cases`, and
   `charge_eq_initial_of_zero_flux`. Against the unrestricted non-commuting test
   `naU(x) = x₂ E₋`, the charge rate equals both `faceFlux` and
   `outwardFlux (curlCurrent ...)` with exact `κ`-dependent value
   `4 i κ sin(2t)` (nonzero at `κ = 1, t = π / 4`), while the periodic test
   `fun _ => eMinus` gives a constant charge on `[0, 1]`.

2. **Non-abelian `firstVariation_energy` witness:**
   Along the linear connection variation `naA 0 + s V` (`V = (0, E₊, 0)`),
   `firstVariation_energy` is instantiated with `c = -I` and `κ = 1`.

3. **Non-abelian fixed-boundary connection witness (`fixA`, `fixE`, `fixP`):**
   Adding a cube-face-vanishing bump `t * cubeBump(x) • σ₃` to `A₀` gives
   `FixedConnectionFaces 1 fixA` with `[fixA 0 0 0, fixA 0 1 0] ≠ 0`, interior
   `fixE ≠ 0`, fixed normal momentum `fixP κ t 2 = -2 i κ E₊` on the
   `x₂`-faces, and instantiates `shifted_normal_fixed` and
   `fixed_connection_flux_rate`.

4. **Nonzero conserved Gauss-density witness (`nzA`, `nzE`):**
   Instantiates `canonical_gauss_on_box` on a solution with conserved
   `∑ i, covD (-I) (nzA t) i (nzE t i) x = σ₃ ≠ 0`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_169

open LeanHEP.Topics.StrongCP.Extensions
open LeanHEP.Topics.StrongCP.Extensions.T001_152
open LeanHEP.Topics.StrongCP.Extensions.T001_168
open LeanHEP.Topics.StrongCP.Extensions.T001_169
open MeasureTheory Set Matrix
open scoped Matrix.Norms.Operator ContDiff

noncomputable section

-- Align the `TopologicalSpace Mat` instance with the operator-norm `NormedRing Mat`
-- instance used by polymorphic `T001_169` theorems.
local instance (priority := high) : TopologicalSpace Mat :=
  Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace

/-- Third Pauli matrix `σ₃ = diag(1, -1)`. -/
def sigma3 : Mat := pauli 0 0 1

/-- Strictly upper-triangular nilpotent generator `E₊`. -/
def ePlus : Mat := !![(0 : ℂ), 1; 0, 0]

/-- Strictly lower-triangular nilpotent generator `E₋`. -/
def eMinus : Mat := !![(0 : ℂ), 0; 1, 0]

lemma sigma3_mul_ePlus : sigma3 * ePlus = ePlus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma3, pauli, ePlus]

lemma ePlus_mul_sigma3 : ePlus * sigma3 = -ePlus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma3, pauli, ePlus]

lemma ePlus_sq : ePlus * ePlus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ePlus]

lemma sigma3_ePlus_comm : sigma3 * ePlus - ePlus * sigma3 = (2 : ℂ) • ePlus := by
  rw [sigma3_mul_ePlus, ePlus_mul_sigma3, sub_neg_eq_add, two_smul]

lemma sigma3_ne_zero : sigma3 ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Mat => M 0 0) h
  norm_num [sigma3, pauli] at h00

lemma trace_ePlus_mul_eMinus : traceCLM 2 (ePlus * eMinus) = 1 := by
  simp [traceCLM_apply, ePlus, eMinus, Matrix.trace_fin_two]

/-! ### 1. Exact non-abelian oscillating Yang-Mills solution -/

/-- Spatially constant non-abelian connection `(σ₃, cos(2t) E₊, 0)`. -/
def naA (t : ℝ) : Fin 3 → Space → Mat :=
  ![fun _ => sigma3, fun _ => (Real.cos (2 * t) : ℂ) • ePlus, fun _ => 0]

/-- Spatially constant electric field `(0, 2 sin(2t) E₊, 0)`. -/
def naE (t : ℝ) : Fin 3 → Space → Mat :=
  ![fun _ => 0, fun _ => ((2 * Real.sin (2 * t) : ℝ) : ℂ) • ePlus, fun _ => 0]

/-- Shifted canonical momentum `P = -E + κ B` for `naA`, `naE`, `c = -I`. -/
def naP (κ : ℂ) (t : ℝ) : Fin 3 → Space → Mat :=
  ![fun _ => 0,
    fun _ => ((-2 * Real.sin (2 * t) : ℝ) : ℂ) • ePlus,
    fun _ => (-2 * Complex.I * κ * (Real.cos (2 * t) : ℂ)) • ePlus]

/-- Time derivative of `naP κ`. -/
def naDP (κ : ℂ) (t : ℝ) : Fin 3 → Space → Mat :=
  ![fun _ => 0,
    fun _ => ((-4 * Real.cos (2 * t) : ℝ) : ℂ) • ePlus,
    fun _ => (4 * Complex.I * κ * (Real.sin (2 * t) : ℂ)) • ePlus]

/-- Unrestricted non-commuting test field `u(x) = x₂ E₋`. -/
def naU (x : Space) : Mat := (x 2 : ℂ) • eMinus

theorem naA_noncomm : naA 0 0 0 * naA 0 1 0 ≠ naA 0 1 0 * naA 0 0 0 := by
  intro h
  have h1 : sigma3 * ePlus = ePlus * sigma3 := by
    simpa [naA] using h
  rw [sigma3_mul_ePlus, ePlus_mul_sigma3] at h1
  have h01 := congrArg (fun M : Mat => M 0 1) h1
  norm_num [ePlus] at h01

lemma naA_magnetic (t : ℝ) (i : Fin 3) (x : Space) :
    magneticField (-Complex.I) (naA t) i x =
      if i = 2 then (-2 * Complex.I * (Real.cos (2 * t) : ℂ)) • ePlus else 0 := by
  fin_cases i
  · simp [magneticField, curvatureComponent, linearCurvature, naA, pd_const]
  · simp [magneticField, curvatureComponent, linearCurvature, naA, pd_const]
  · change pd 0 (fun _ => (Real.cos (2 * t) : ℂ) • ePlus) x - pd 1 (fun _ => sigma3) x +
      (-Complex.I) • (sigma3 * ((Real.cos (2 * t) : ℂ) • ePlus) -
        ((Real.cos (2 * t) : ℂ) • ePlus) * sigma3) =
      (-2 * Complex.I * (Real.cos (2 * t) : ℂ)) • ePlus
    rw [pd_const, pd_const, sub_self, zero_add, mul_smul_comm, smul_mul_assoc, ← smul_sub,
      sigma3_ePlus_comm, smul_smul, smul_smul]
    congr 1
    ring

theorem naA_magnetic_ne_zero : magneticField (-Complex.I) (naA 0) 2 0 ≠ 0 := by
  rw [naA_magnetic]
  simp only [↓reduceIte, mul_zero, Real.cos_zero, Complex.ofReal_one, mul_one]
  intro h
  have h01 := congrArg (fun M : Mat => M 0 1) h
  norm_num [ePlus] at h01

lemma naP_eq_shift (κ : ℂ) (t : ℝ) (i : Fin 3) (x : Space) :
    naP κ t i x = -naE t i x + κ • magneticField (-Complex.I) (naA t) i x := by
  rw [naA_magnetic]
  fin_cases i
  · simp [naP, naE]
  · change ((-2 * Real.sin (2 * t) : ℝ) : ℂ) • ePlus =
      -(((2 * Real.sin (2 * t) : ℝ) : ℂ) • ePlus) + κ • 0
    rw [smul_zero, add_zero, ← neg_smul]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  · change (-2 * Complex.I * κ * (Real.cos (2 * t) : ℂ)) • ePlus =
      -(0 : Mat) + κ • ((-2 * Complex.I * (Real.cos (2 * t) : ℂ)) • ePlus)
    rw [neg_zero, zero_add, smul_smul]
    congr 1
    ring

lemma hasDerivAt_cos_two (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.cos (2 * s) : ℂ)) ((-2 * Real.sin (2 * t) : ℝ) : ℂ) t := by
  have hmul : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h1 : HasDerivAt (fun s : ℝ => Real.cos (2 * s)) (-2 * Real.sin (2 * t)) t :=
    ((Real.hasDerivAt_cos (2 * t)).comp t hmul).congr_deriv (by ring)
  exact h1.ofReal_comp

lemma hasDerivAt_sin_two (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.sin (2 * s) : ℂ)) ((2 * Real.cos (2 * t) : ℝ) : ℂ) t := by
  have hmul : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h1 : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (2 * Real.cos (2 * t)) t :=
    ((Real.hasDerivAt_sin (2 * t)).comp t hmul).congr_deriv (by ring)
  exact h1.ofReal_comp

lemma naA_hasDerivAt (t : ℝ) (i : Fin 3) (x : Space) :
    HasDerivAt (fun s => naA s i x) (-naE t i x) t := by
  fin_cases i
  · simpa [naA, naE] using hasDerivAt_const t sigma3
  · change HasDerivAt (fun s => (Real.cos (2 * s) : ℂ) • ePlus)
      (-(((2 * Real.sin (2 * t) : ℝ) : ℂ) • ePlus)) t
    have h := (hasDerivAt_cos_two t).smul_const ePlus
    apply h.congr_deriv
    rw [← neg_smul]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  · simpa [naA, naE] using hasDerivAt_const t (0 : Mat)

lemma naP_hasDerivAt (κ : ℂ) (t : ℝ) (i : Fin 3) (x : Space) :
    HasDerivAt (fun s => naP κ s i x) (naDP κ t i x) t := by
  fin_cases i
  · simpa [naP, naDP] using hasDerivAt_const t (0 : Mat)
  · change HasDerivAt (fun s => ((-2 * Real.sin (2 * s) : ℝ) : ℂ) • ePlus)
      (((-4 * Real.cos (2 * t) : ℝ) : ℂ) • ePlus) t
    have h1 : HasDerivAt (fun s : ℝ => ((-2 * Real.sin (2 * s) : ℝ) : ℂ))
        ((-4 * Real.cos (2 * t) : ℝ) : ℂ) t := by
      have hs := (hasDerivAt_sin_two t).const_mul (-2 : ℂ)
      have hfun : (fun s : ℝ => (-2 : ℂ) * (Real.sin (2 * s) : ℂ)) =
          fun s : ℝ => ((-2 * Real.sin (2 * s) : ℝ) : ℂ) := by
        funext s; simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      rw [hfun] at hs
      apply hs.congr_deriv
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring
    exact h1.smul_const ePlus
  · change HasDerivAt (fun s => (-2 * Complex.I * κ * (Real.cos (2 * s) : ℂ)) • ePlus)
      ((4 * Complex.I * κ * (Real.sin (2 * t) : ℂ)) • ePlus) t
    have h2 : HasDerivAt (fun s : ℝ => -2 * Complex.I * κ * (Real.cos (2 * s) : ℂ))
        (4 * Complex.I * κ * (Real.sin (2 * t) : ℂ)) t := by
      have hc := (hasDerivAt_cos_two t).const_mul (-2 * Complex.I * κ)
      apply hc.congr_deriv
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring
    exact h2.smul_const ePlus

lemma naDP_eq_neg_covCurl (κ : ℂ) (t : ℝ) (i : Fin 3) (x : Space) :
    naDP κ t i x =
      -covCurl (-Complex.I) (naA t)
        (fun j y => magneticField (-Complex.I) (naA t) j y + κ • naE t j y) i x := by
  have hC : (fun j y => magneticField (-Complex.I) (naA t) j y + κ • naE t j y) =
      ![fun _ => (0 : Mat),
        fun _ => (κ * ((2 * Real.sin (2 * t) : ℝ) : ℂ)) • ePlus,
        fun _ => (-2 * Complex.I * (Real.cos (2 * t) : ℂ)) • ePlus] := by
    funext j y
    rw [naA_magnetic]
    fin_cases j
    · simp [naE]
    · simp [naE, smul_smul]
    · simp [naE]
  rw [hC]
  fin_cases i
  · change (0 : Mat) = -(covD (-Complex.I) (naA t) 1 (fun _ => (-2 * Complex.I * (Real.cos (2 * t) : ℂ)) • ePlus) x -
      covD (-Complex.I) (naA t) 2 (fun _ => (κ * ((2 * Real.sin (2 * t) : ℝ) : ℂ)) • ePlus) x)
    simp [covD, naA, pd_const, ePlus_sq]
  · change (((-4 * Real.cos (2 * t) : ℝ) : ℂ) • ePlus) =
      -(covD (-Complex.I) (naA t) 2 (fun _ => 0) x -
        covD (-Complex.I) (naA t) 0 (fun _ => (-2 * Complex.I * (Real.cos (2 * t) : ℂ)) • ePlus) x)
    simp only [covD, naA, pd_const, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_add, mul_zero, sub_self, smul_zero, zero_sub, neg_neg,
      mul_smul_comm, smul_mul_assoc, ← smul_sub, sigma3_ePlus_comm, smul_smul]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -4 * (Real.cos (2 * t) : ℂ) * hI
  · change ((4 * Complex.I * κ * (Real.sin (2 * t) : ℂ)) • ePlus) =
      -(covD (-Complex.I) (naA t) 0 (fun _ => (κ * ((2 * Real.sin (2 * t) : ℝ) : ℂ)) • ePlus) x -
        covD (-Complex.I) (naA t) 1 (fun _ => 0) x)
    simp only [covD, naA, pd_const, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_add, zero_mul, mul_zero, sub_self, smul_zero, sub_zero,
      mul_smul_comm, smul_mul_assoc, ← smul_sub, sigma3_ePlus_comm, smul_smul, ← neg_smul]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

lemma naA_contDiff (i : Fin 3) :
    ContDiff ℝ 2 (Function.uncurry (fun s => naA s i)) := by
  fin_cases i
  · exact contDiff_const
  · change ContDiff ℝ 2 (fun p : ℝ × Space => (Real.cos (2 * p.1) : ℂ) • ePlus)
    have h1 : ContDiff ℝ 2 (fun p : ℝ × Space => Real.cos (2 * p.1)) :=
      (Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul contDiff_fst)
    exact (Complex.ofRealCLM.contDiff.comp h1).smul contDiff_const
  · exact contDiff_const

lemma naE_contDiff (i : Fin 3) :
    ContDiff ℝ 2 (Function.uncurry (fun s => naE s i)) := by
  fin_cases i
  · exact contDiff_const
  · change ContDiff ℝ 2 (fun p : ℝ × Space => ((2 * Real.sin (2 * p.1) : ℝ) : ℂ) • ePlus)
    have h1 : ContDiff ℝ 2 (fun p : ℝ × Space => 2 * Real.sin (2 * p.1)) :=
      contDiff_const.mul ((Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul contDiff_fst))
    exact (Complex.ofRealCLM.contDiff.comp h1).smul contDiff_const
  · exact contDiff_const

lemma naA_regular : RegularTimeField naA (fun t i x => -naE t i x) :=
  ⟨fun i => (naA_contDiff i).continuous, fun i => (naE_contDiff i).continuous.neg,
   fun t i x => naA_hasDerivAt t i x⟩

lemma naP_regular (κ : ℂ) : RegularTimeField (naP κ) (naDP κ) := by
  refine ⟨fun i => ?_, fun i => ?_, fun t i x => naP_hasDerivAt κ t i x⟩
  · fin_cases i
    · exact continuous_const
    · change Continuous fun z : ℝ × Space => ((-2 * Real.sin (2 * z.1) : ℝ) : ℂ) • ePlus
      fun_prop
    · change Continuous fun z : ℝ × Space => (-2 * Complex.I * κ * (Real.cos (2 * z.1) : ℂ)) • ePlus
      fun_prop
  · fin_cases i
    · exact continuous_const
    · change Continuous fun z : ℝ × Space => ((-4 * Real.cos (2 * z.1) : ℝ) : ℂ) • ePlus
      fun_prop
    · change Continuous fun z : ℝ × Space => (4 * Complex.I * κ * (Real.sin (2 * z.1) : ℂ)) • ePlus
      fun_prop

lemma naU_contDiff : ContDiff ℝ 2 naU := by
  unfold naU
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)).smul
    contDiff_const

/-- Witness 1a: `canonical_gauss_on_box` instantiated on the non-abelian oscillating
Yang-Mills solution (`c = -I`, arbitrary `κ : ℂ`). -/
theorem witness_canonical_gauss_nonabelian (κ : ℂ)
    (x : Space) (hx : x ∈ Icc (0 : Space) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∑ i, covD (-Complex.I) (naA t) i (naE t i) x) =
      ∑ i, covD (-Complex.I) (naA 0) i (naE 0 i) x := by
  refine canonical_gauss_on_box (-Complex.I) κ 0 1 naA_contDiff naE_contDiff
    (fun s _ i z _ => naA_hasDerivAt s i z) ?_ x hx t ht
  intro s _ i z _
  have h1 := naP_hasDerivAt κ s i z
  rw [naDP_eq_neg_covCurl] at h1
  have hfun : (fun r => naP κ r i z) = fun r => -naE r i z + κ • magneticField (-Complex.I) (naA r) i z :=
    funext fun r => naP_eq_shift κ r i z
  rwa [hfun] at h1

lemma na_faceFlux_eval (κ : ℂ) (t : ℝ) :
    faceFlux (traceCLM 2) (naDP κ t) naU = 4 * Complex.I * κ * (Real.sin (2 * t) : ℂ) := by
  unfold faceFlux
  rw [Fin.sum_univ_three]
  have h0 :
      (∫ y in Icc (0 : Fin 2 → ℝ) 1,
        traceCLM 2 (naDP κ t 0 ((0 : Fin 3).insertNth 1 y) * naU ((0 : Fin 3).insertNth 1 y))) -
      (∫ y in Icc (0 : Fin 2 → ℝ) 1,
        traceCLM 2 (naDP κ t 0 ((0 : Fin 3).insertNth 0 y) * naU ((0 : Fin 3).insertNth 0 y))) = 0 := by
    simp [naDP]
  have h1 :
      (∫ y in Icc (0 : Fin 2 → ℝ) 1,
        traceCLM 2 (naDP κ t 1 ((1 : Fin 3).insertNth 1 y) * naU ((1 : Fin 3).insertNth 1 y))) -
      (∫ y in Icc (0 : Fin 2 → ℝ) 1,
        traceCLM 2 (naDP κ t 1 ((1 : Fin 3).insertNth 0 y) * naU ((1 : Fin 3).insertNth 0 y))) = 0 := by
    have heq : ∀ y : Fin 2 → ℝ,
        naU ((1 : Fin 3).insertNth 1 y) = naU ((1 : Fin 3).insertNth 0 y) := fun _ => rfl
    have hd : ∀ x : Space, naDP κ t 1 x = ((-4 * Real.cos (2 * t) : ℝ) : ℂ) • ePlus := fun _ => rfl
    simp only [hd, heq, sub_self]
  have h2 :
      (∫ y in Icc (0 : Fin 2 → ℝ) 1,
        traceCLM 2 (naDP κ t 2 ((2 : Fin 3).insertNth 1 y) * naU ((2 : Fin 3).insertNth 1 y))) -
      (∫ y in Icc (0 : Fin 2 → ℝ) 1,
        traceCLM 2 (naDP κ t 2 ((2 : Fin 3).insertNth 0 y) * naU ((2 : Fin 3).insertNth 0 y))) =
      4 * Complex.I * κ * (Real.sin (2 * t) : ℂ) := by
    have hhi : ∀ y : Fin 2 → ℝ, naU ((2 : Fin 3).insertNth 1 y) = eMinus := by
      intro y
      simp [naU]
    have hlo : ∀ y : Fin 2 → ℝ, naU ((2 : Fin 3).insertNth 0 y) = 0 := by
      intro y
      simp [naU]
    have hd : ∀ x : Space, naDP κ t 2 x = (4 * Complex.I * κ * (Real.sin (2 * t) : ℂ)) • ePlus :=
      fun _ => rfl
    have hvol : (volume (Icc (0 : Fin 2 → ℝ) 1)).toReal = 1 := by
      rw [Real.volume_Icc_pi]
      simp
    simp only [hd, hhi, hlo, mul_zero, map_zero, integral_zero, sub_zero, smul_mul_assoc,
      map_smul, trace_ePlus_mul_eMinus, smul_eq_mul, mul_one, integral_const, Measure.real,
      Measure.restrict_apply_univ, hvol, one_smul]
  rw [h0, h1, h2, zero_add, zero_add]

/-- Witness 1b: Instantiates `canonical_charge_law` and
`charge_rate_gauge_surface_on_cube` on `(naA, naE, naP)` with test
`naU(x) = x₂ E₋` for arbitrary `κ : ℂ` and `t : ℝ`, showing that the charge time
derivative is `4 i κ sin(2t)`, `faceFlux` equals `outwardFlux (curlCurrent ...)`,
and `bulkPoisson` equals `-4 i κ sin(2t)` (with `faceFlux = 4 i κ sin(2t)` proved
in `na_faceFlux_eval` and nonvanishing at `κ = 1, t = π / 4` in
`witness_nonabelian_charge_rate_nonzero`). -/
theorem witness_nonabelian_charge_law (κ : ℂ) (t : ℝ) :
    let V := fun i => covD (-Complex.I) (naA t) i naU
    let C := fun i y => magneticField (-Complex.I) (naA t) i y + κ • naE t i y
    HasDerivAt (fun s => smearedGradient (traceCLM 2) (-Complex.I) (naA s) (naP κ s) naU)
      (4 * Complex.I * κ * (Real.sin (2 * t) : ℂ)) t ∧
    faceFlux (traceCLM 2) (naDP κ t) naU = outwardFlux (curlCurrent (traceCLM 2) V C) ∧
    bulkPoisson (traceCLM 2) (fun i x => -naDP κ t i x) (fun i x => -naE t i x)
      (fun i x => (-Complex.I) • (naU x * naP κ t i x - naP κ t i x * naU x)) V =
      -(4 * Complex.I * κ * (Real.sin (2 * t) : ℂ)) := by
  intro V C
  have h1 := canonical_charge_law (traceCLM 2) (traceCLM_comm 2) (-Complex.I) κ
    naA_regular (naP_regular κ) (naU_contDiff.of_le one_le_two) t (naE t)
    (fun i => by fin_cases i <;> exact contDiff_const)
    (fun i => by fin_cases i <;> exact contDiff_const)
    (fun i => by fin_cases i <;> exact contDiff_const)
    (fun i x _ => naP_eq_shift κ t i x)
    (fun _ _ _ => rfl)
    (fun i x _ => naDP_eq_neg_covCurl κ t i x)
  have h2 := charge_rate_gauge_surface_on_cube (traceCLM 2) (traceCLM_comm 2) (-Complex.I) κ
    naA_regular (naP_regular κ) t naU_contDiff (naE t)
    (fun i => by fin_cases i <;> exact contDiff_const)
    (fun i => by fin_cases i <;> exact contDiff_const)
    (fun x _ i => naP_eq_shift κ t i x)
    (fun _ _ _ => rfl)
    (fun x _ i => naDP_eq_neg_covCurl κ t i x)
  have hflux_eq : faceFlux (traceCLM 2) (naDP κ t) naU =
      outwardFlux (curlCurrent (traceCLM 2) V C) := h1.1.unique h2.1
  have heval := na_faceFlux_eval κ t
  refine ⟨heval ▸ h1.1, hflux_eq, ?_⟩
  rw [h1.2, heval]

/-- Non-degeneracy check: at `κ = 1, t = π / 4`, `faceFlux (traceCLM 2) (naDP 1 (π / 4)) naU ≠ 0`
(evaluating to `4 i` via `na_faceFlux_eval`). -/
theorem witness_nonabelian_charge_rate_nonzero :
    faceFlux (traceCLM 2) (naDP 1 (Real.pi / 4)) naU ≠ 0 := by
  rw [na_faceFlux_eval]
  have hsin : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [hsin]
  norm_num [Complex.I_ne_zero]

/-- Witness 1c: Periodic test `fun _ => eMinus` on the non-abelian solution gives
constant charge on `[0, 1]` via `charge_conservation_cases` and
`charge_eq_initial_of_zero_flux`. -/
theorem witness_nonabelian_periodic_conserved (κ : ℂ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    smearedGradient (traceCLM 2) (-Complex.I) (naA t) (naP κ t) (fun _ => eMinus) =
      smearedGradient (traceCLM 2) (-Complex.I) (naA 0) (naP κ 0) (fun _ => eMinus) := by
  have hQ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => smearedGradient (traceCLM 2) (-Complex.I) (naA r) (naP κ r) (fun _ => eMinus))
        (faceFlux (traceCLM 2) (naDP κ s) (fun _ => eMinus)) s := fun s _ =>
    (canonical_charge_law (traceCLM 2) (traceCLM_comm 2) (-Complex.I) κ
      naA_regular (naP_regular κ) contDiff_const s (naE s)
      (fun i => by fin_cases i <;> exact contDiff_const)
      (fun i => by fin_cases i <;> exact contDiff_const)
      (fun i => by fin_cases i <;> exact contDiff_const)
      (fun i x _ => naP_eq_shift κ s i x)
      (fun _ _ _ => rfl)
      (fun i x _ => naDP_eq_neg_covCurl κ s i x)).1
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, faceFlux (traceCLM 2) (naDP κ s) (fun _ => eMinus) = 0 := by
    intro s hs
    have hcases := charge_conservation_cases (traceCLM 2) (naP_regular κ) (fun _ => eMinus) (hQ s hs)
    have hper : ∀ r i, Periodic3 (naP κ r i) := fun r i j x => by
      fin_cases i <;> rfl
    have hderiv0 : deriv (fun r => smearedGradient (traceCLM 2) (-Complex.I) (naA r) (naP κ r)
        (fun _ => eMinus)) s = 0 :=
      hcases.2 (Or.inl ⟨hper, fun _ _ => rfl⟩)
    exact hcases.1.mp hderiv0
  exact charge_eq_initial_of_zero_flux (traceCLM 2) (fun _ => eMinus) 0 1 hQ hzero t ht

/-! ### 2. Non-abelian `firstVariation_energy` witness -/

/-- Direction `V = (0, E₊, 0)` for the affine energy-variation witness. -/
def varV : Fin 3 → Space → Mat := ![fun _ => 0, fun _ => ePlus, fun _ => 0]

/-- Magnetic field along the non-abelian affine path `naA 0 + s • varV`. -/
def varB (s : ℝ) : Fin 3 → Space → Mat :=
  magneticField (-Complex.I) (fun i x => naA 0 i x + s • varV i x)

lemma varB_eval (s : ℝ) (i : Fin 3) (x : Space) :
    varB s i x =
      (![fun _ => (0 : Mat), fun _ => 0, fun _ => (-2 * Complex.I * (1 + (s : ℂ))) • ePlus] :
        Fin 3 → Space → Mat) i x := by
  unfold varB
  fin_cases i
  · change pd 1 (fun _ => (0 : Mat) + s • (0 : Mat)) x -
      pd 2 (fun _ => (Real.cos (2 * 0) : ℂ) • ePlus + s • ePlus) x +
      (-Complex.I) • (((Real.cos (2 * 0) : ℂ) • ePlus + s • ePlus) * ((0 : Mat) + s • (0 : Mat)) -
        ((0 : Mat) + s • (0 : Mat)) * ((Real.cos (2 * 0) : ℂ) • ePlus + s • ePlus)) = 0
    simp [pd_const]
  · change pd 2 (fun _ => sigma3 + s • (0 : Mat)) x -
      pd 0 (fun _ => (0 : Mat) + s • (0 : Mat)) x +
      (-Complex.I) • (((0 : Mat) + s • (0 : Mat)) * (sigma3 + s • (0 : Mat)) -
        (sigma3 + s • (0 : Mat)) * ((0 : Mat) + s • (0 : Mat))) = 0
    simp [pd_const]
  · change pd 0 (fun _ => (Real.cos (2 * 0) : ℂ) • ePlus + s • ePlus) x -
      pd 1 (fun _ => sigma3 + s • (0 : Mat)) x +
      (-Complex.I) • ((sigma3 + s • (0 : Mat)) * ((Real.cos (2 * 0) : ℂ) • ePlus + s • ePlus) -
        ((Real.cos (2 * 0) : ℂ) • ePlus + s • ePlus) * (sigma3 + s • (0 : Mat))) =
      (-2 * Complex.I * (1 + (s : ℂ))) • ePlus
    rw [pd_const, pd_const, sub_self, zero_add]
    simp only [mul_zero, Real.cos_zero, Complex.ofReal_one, one_smul, smul_zero, add_zero]
    have hsum : ePlus + s • ePlus = (1 + (s : ℂ)) • ePlus := by
      rw [add_smul, one_smul, Complex.coe_smul]
    rw [hsum, mul_smul_comm, smul_mul_assoc, ← smul_sub, sigma3_ePlus_comm, smul_smul, smul_smul]
    congr 1
    ring

/-- Velocity of `varB`. -/
def varL (_ : ℝ) : Fin 3 → Space → Mat :=
  ![fun _ => 0, fun _ => 0, fun _ => (-2 * Complex.I) • ePlus]

lemma varB_regular : RegularTimeField varB varL := by
  refine ⟨fun i => ?_, fun i => ?_, fun t i x => ?_⟩
  · have hfun : (fun z : ℝ × Space => varB z.1 i z.2) = fun z : ℝ × Space =>
        (![fun _ => (0 : Mat), fun _ => 0, fun _ => (-2 * Complex.I * (1 + (z.1 : ℂ))) • ePlus] :
          Fin 3 → Space → Mat) i z.2 :=
      funext fun z => varB_eval z.1 i z.2
    rw [hfun]
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · change Continuous fun z : ℝ × Space => (-2 * Complex.I * (1 + (z.1 : ℂ))) • ePlus
      exact (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.comp continuous_fst))).smul
        continuous_const
  · fin_cases i <;> exact continuous_const
  · have hfun : (fun r : ℝ => varB r i x) = fun r : ℝ =>
        (![fun _ => (0 : Mat), fun _ => 0, fun _ => (-2 * Complex.I * (1 + (r : ℂ))) • ePlus] :
          Fin 3 → Space → Mat) i x :=
      funext fun r => varB_eval r i x
    rw [hfun]
    fin_cases i
    · simpa [varL] using hasDerivAt_const t (0 : Mat)
    · simpa [varL] using hasDerivAt_const t (0 : Mat)
    · change HasDerivAt (fun r : ℝ => (-2 * Complex.I * (1 + (r : ℂ))) • ePlus)
        ((-2 * Complex.I) • ePlus) t
      have hlin : HasDerivAt (fun r : ℝ => -2 * Complex.I * (1 + (r : ℂ))) (-2 * Complex.I) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.const_add (1 : ℂ)).const_mul (-2 * Complex.I)
      exact hlin.smul_const ePlus

lemma varL_eq_covCurl : varL 0 = covCurl (-Complex.I) (naA 0) varV := by
  funext i x
  fin_cases i
  · change (0 : Mat) = covD (-Complex.I) (naA 0) 1 (fun _ => 0) x -
      covD (-Complex.I) (naA 0) 2 (fun _ => ePlus) x
    simp [covD, naA, pd_const]
  · change (0 : Mat) = covD (-Complex.I) (naA 0) 2 (fun _ => 0) x -
      covD (-Complex.I) (naA 0) 0 (fun _ => 0) x
    simp [covD, naA, pd_const]
  · change (-2 * Complex.I) • ePlus =
      covD (-Complex.I) (naA 0) 0 (fun _ => ePlus) x - covD (-Complex.I) (naA 0) 1 (fun _ => 0) x
    simp only [covD, naA, pd_const, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_add, zero_mul, mul_zero, sub_self, smul_zero, sub_zero,
      sigma3_ePlus_comm, smul_smul]
    congr 1
    ring

/-- Witness 2: `firstVariation_energy` instantiated at `c = -I, κ = 1` along the
non-abelian affine path `naA 0 + s V` with `V = (0, E₊, 0)`. -/
theorem witness_firstVariation_energy_nonabelian :
    let E := fun s i y => (1 : ℂ) • varB s i y - naP 1 0 i y
    let C := fun i y => varB 0 i y + (1 : ℂ) • E 0 i y
    HasDerivAt (fun s => ∫ x in Icc (0 : Space) 1, energyDensity (traceCLM 2) (E s) (varB s) x)
      ((∫ x in Icc (0 : Space) 1,
          vectorPair (traceCLM 2) (covCurl (-Complex.I) (naA 0) C) varV x -
          vectorPair (traceCLM 2) (E 0) (fun _ _ => 0) x) +
        outwardFlux (curlCurrent (traceCLM 2) varV C)) 0 := by
  have hPreg : RegularTimeField (fun _ : ℝ => naP 1 0) (fun _ _ _ => 0) :=
    ⟨fun i => by fin_cases i <;> exact continuous_const,
     fun _ => continuous_const,
     fun t i x => hasDerivAt_const t (naP 1 0 i x)⟩
  have hB0 : ∀ i, ContDiff ℝ 1 (varB 0 i) := by
    intro i
    have hfun : varB 0 i =
        (![fun _ => (0 : Mat), fun _ => 0, fun _ => (-2 * Complex.I * (1 + (0 : ℂ))) • ePlus] :
          Fin 3 → Space → Mat) i :=
      funext fun x => varB_eval 0 i x
    rw [hfun]
    fin_cases i <;> exact contDiff_const
  have hA0c : ∀ i, Continuous (naA 0 i) := fun i => by fin_cases i <;> exact continuous_const
  have hVc : ∀ i, ContDiff ℝ 1 (varV i) := fun i => by fin_cases i <;> exact contDiff_const
  have hP0c : ∀ i, ContDiff ℝ 1 (naP 1 0 i) := fun i => by fin_cases i <;> exact contDiff_const
  exact firstVariation_energy (traceCLM 2) (traceCLM_comm 2) (-Complex.I) 1 (naA 0) varV
    (B := varB) (P := fun _ => naP 1 0) (L := varL) (W := fun _ _ _ => 0)
    varB_regular hPreg varL_eq_covCurl hA0c hVc hB0 hP0c

/-! ### 3. Non-abelian fixed-boundary connection witness -/

/-- Smooth polynomial bump vanishing on all six faces of `[0, 1]³`. -/
def cubeBump (x : Space) : ℝ :=
  x 0 * (1 - x 0) * x 1 * (1 - x 1) * x 2 * (1 - x 2)

lemma cubeBump_eq_zero_of_onBoxFace {i : Fin 3} {x : Space} (hx : OnBoxFace i x) :
    cubeBump x = 0 := by
  rcases hx.2 with h | h
  · fin_cases i
    · change x 0 = 0 at h; simp [cubeBump, h]
    · change x 1 = 0 at h; simp [cubeBump, h]
    · change x 2 = 0 at h; simp [cubeBump, h]
  · fin_cases i
    · change x 0 = 1 at h; simp [cubeBump, h]
    · change x 1 = 1 at h; simp [cubeBump, h]
    · change x 2 = 1 at h; simp [cubeBump, h]

/-- Non-abelian time-dependent connection fixed on all six faces of `[0, 1]³`. -/
def fixA (t : ℝ) : Fin 3 → Space → Mat :=
  ![fun x => sigma3 + ((t * cubeBump x : ℝ) : ℂ) • sigma3,
    fun _ => ePlus,
    fun _ => 0]

/-- Corresponding electric field `E = -∂_t fixA`. -/
def fixE (_ : ℝ) : Fin 3 → Space → Mat :=
  ![fun x => (-(cubeBump x : ℂ)) • sigma3, fun _ => 0, fun _ => 0]

/-- Shifted momentum `P = -fixE + κ B(fixA)`. -/
def fixP (κ : ℂ) (t : ℝ) (i : Fin 3) (x : Space) : Mat :=
  -fixE t i x + κ • magneticField (-Complex.I) (fixA t) i x

/-- Time derivative of `fixP κ` (independent of `t` since `fixP κ` is affine in `t`). -/
def fixDP (κ : ℂ) : Fin 3 → Space → Mat :=
  ![fun _ => 0,
    fun x => κ • pd 2 (fun y : Space => (cubeBump y : ℂ) • sigma3) x,
    fun x => κ • (-pd 1 (fun y : Space => (cubeBump y : ℂ) • sigma3) x +
      (-2 * Complex.I * (cubeBump x : ℂ)) • ePlus)]

theorem fixA_noncomm : fixA 0 0 0 * fixA 0 1 0 ≠ fixA 0 1 0 * fixA 0 0 0 := by
  intro h
  have h1 : sigma3 * ePlus = ePlus * sigma3 := by
    simpa [fixA] using h
  rw [sigma3_mul_ePlus, ePlus_mul_sigma3] at h1
  have h01 := congrArg (fun M : Mat => M 0 1) h1
  norm_num [ePlus] at h01

lemma fixA_fixed_faces : FixedConnectionFaces 1 fixA := by
  intro t _ i j x hx
  have hb := cubeBump_eq_zero_of_onBoxFace hx
  fin_cases j <;> simp [fixA, hb]

lemma fixA_diff (t : ℝ) (j : Fin 3) : Differentiable ℝ (fixA t j) := by
  fin_cases j
  · change Differentiable ℝ (fun x : Space => sigma3 + ((t * cubeBump x : ℝ) : ℂ) • sigma3)
    unfold cubeBump
    fun_prop
  · exact differentiable_const _
  · exact differentiable_const _

lemma fixA_hasDeriv (t : ℝ) (j : Fin 3) (x : Space) :
    HasDerivWithinAt (fun s => fixA s j x) (-fixE t j x) (Icc 0 1) t := by
  fin_cases j
  · change HasDerivWithinAt (fun s => sigma3 + ((s * cubeBump x : ℝ) : ℂ) • sigma3)
      (-((-(cubeBump x : ℂ)) • sigma3)) (Icc 0 1) t
    have h1 : HasDerivAt (fun s : ℝ => ((s * cubeBump x : ℝ) : ℂ)) (cubeBump x : ℂ) t := by
      simpa using ((hasDerivAt_id t).mul_const (cubeBump x)).ofReal_comp
    have h2 := (h1.smul_const sigma3).const_add sigma3
    simpa [neg_smul] using h2.hasDerivWithinAt
  · simpa [fixA, fixE] using (hasDerivAt_const t ePlus).hasDerivWithinAt
  · simpa [fixA, fixE] using (hasDerivAt_const t (0 : Mat)).hasDerivWithinAt

lemma cubeBump_diff : Differentiable ℝ (fun y : Space => (cubeBump y : ℂ) • sigma3) := by
  unfold cubeBump
  fun_prop

lemma pd_fixA0 (t : ℝ) (k : Fin 3) (x : Space) :
    pd k (fixA t 0) x = (t : ℂ) • pd k (fun y : Space => (cubeBump y : ℂ) • sigma3) x := by
  have heq : fixA t 0 = fun y : Space => sigma3 + (t : ℂ) • ((cubeBump y : ℂ) • sigma3) := by
    funext y
    change sigma3 + ((t * cubeBump y : ℝ) : ℂ) • sigma3 = _
    rw [Complex.ofReal_mul, mul_smul]
  rw [heq]
  have h1 := pd_add (F := fun _ => sigma3) (G := fun y => (t : ℂ) • ((cubeBump y : ℂ) • sigma3))
    (differentiableAt_const _) ((cubeBump_diff x).const_smul (t : ℂ)) (i := k)
  rw [h1, pd_const, zero_add]
  exact pd_const_smul (t : ℂ) (cubeBump_diff x)

lemma fixP_affine (κ : ℂ) (s : ℝ) (j : Fin 3) (x : Space) :
    fixP κ s j x =
      if j = 0 then (cubeBump x : ℂ) • sigma3
      else if j = 1 then (s : ℂ) • (κ • pd 2 (fun y : Space => (cubeBump y : ℂ) • sigma3) x)
      else
        (-2 * Complex.I * κ) • ePlus +
        (s : ℂ) • (κ • (-pd 1 (fun y : Space => (cubeBump y : ℂ) • sigma3) x +
          (-2 * Complex.I * (cubeBump x : ℂ)) • ePlus)) := by
  unfold fixP
  fin_cases j
  · simp [fixE, magneticField, curvatureComponent, linearCurvature, fixA, pd_const]
  · change -(0 : Mat) + κ • (pd 2 (fixA s 0) x - pd 0 (fun _ => 0) x +
      (-Complex.I) • (0 * fixA s 0 x - fixA s 0 x * 0)) =
      (s : ℂ) • (κ • pd 2 (fun y : Space => (cubeBump y : ℂ) • sigma3) x)
    rw [pd_const, pd_fixA0, sub_zero, zero_mul, mul_zero, sub_self, smul_zero, add_zero,
      neg_zero, zero_add, smul_comm]
  · change -(0 : Mat) + κ • (pd 0 (fun _ => ePlus) x - pd 1 (fixA s 0) x +
      (-Complex.I) • (fixA s 0 x * ePlus - ePlus * fixA s 0 x)) =
      (-2 * Complex.I * κ) • ePlus +
        (s : ℂ) • (κ • (-pd 1 (fun y : Space => (cubeBump y : ℂ) • sigma3) x +
          (-2 * Complex.I * (cubeBump x : ℂ)) • ePlus))
    rw [pd_const, pd_fixA0, zero_sub, neg_zero, zero_add]
    have hcomm :
        fixA s 0 x * ePlus - ePlus * fixA s 0 x =
        (2 + 2 * (s : ℂ) * (cubeBump x : ℂ)) • ePlus := by
      change (sigma3 + ((s * cubeBump x : ℝ) : ℂ) • sigma3) * ePlus -
          ePlus * (sigma3 + ((s * cubeBump x : ℝ) : ℂ) • sigma3) = _
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sigma3_mul_ePlus,
        ePlus_mul_sigma3, smul_neg, Complex.ofReal_mul]
      rw [← sub_sub, sub_neg_eq_add, sub_neg_eq_add]
      simp only [add_smul, mul_smul]
      rw [two_smul, two_smul]
      abel
    rw [hcomm, smul_add, smul_neg, smul_smul, smul_smul]
    simp only [smul_add, smul_neg, smul_smul]
    have h1 : (κ * (s : ℂ)) • pd 1 (fun y : Space => (cubeBump y : ℂ) • sigma3) x =
        ((s : ℂ) * κ) • pd 1 (fun y : Space => (cubeBump y : ℂ) • sigma3) x := by
      rw [mul_comm]
    have h2 : (κ * -Complex.I * (2 + 2 * (s : ℂ) * (cubeBump x : ℂ))) • ePlus =
        (-2 * Complex.I * κ) • ePlus +
          ((s : ℂ) * (κ * (-2 * Complex.I * (cubeBump x : ℂ)))) • ePlus := by
      rw [← add_smul]
      congr 1
      ring
    rw [h1, h2]
    abel

lemma fixP_hasDeriv (κ : ℂ) (t : ℝ) (j : Fin 3) (x : Space) :
    HasDerivWithinAt (fun s => fixP κ s j x) (fixDP κ j x) (Icc 0 1) t := by
  have heq : (fun s : ℝ => fixP κ s j x) = fun s : ℝ =>
      if j = 0 then (cubeBump x : ℂ) • sigma3
      else if j = 1 then (s : ℂ) • (κ • pd 2 (fun y : Space => (cubeBump y : ℂ) • sigma3) x)
      else
        (-2 * Complex.I * κ) • ePlus +
        (s : ℂ) • (κ • (-pd 1 (fun y : Space => (cubeBump y : ℂ) • sigma3) x +
          (-2 * Complex.I * (cubeBump x : ℂ)) • ePlus)) :=
    funext fun s => fixP_affine κ s j x
  rw [heq]
  fin_cases j
  · simpa [fixDP] using (hasDerivAt_const t ((cubeBump x : ℂ) • sigma3)).hasDerivWithinAt
  · change HasDerivWithinAt
      (fun s : ℝ => (s : ℂ) • (κ • pd 2 (fun y : Space => (cubeBump y : ℂ) • sigma3) x))
      (κ • pd 2 (fun y : Space => (cubeBump y : ℂ) • sigma3) x) (Icc 0 1) t
    simpa using (((hasDerivAt_id t).ofReal_comp).smul_const
      (κ • pd 2 (fun y : Space => (cubeBump y : ℂ) • sigma3) x)).hasDerivWithinAt
  · change HasDerivWithinAt
      (fun s : ℝ => (-2 * Complex.I * κ) • ePlus +
        (s : ℂ) • (κ • (-pd 1 (fun y : Space => (cubeBump y : ℂ) • sigma3) x +
          (-2 * Complex.I * (cubeBump x : ℂ)) • ePlus)))
      (κ • (-pd 1 (fun y : Space => (cubeBump y : ℂ) • sigma3) x +
        (-2 * Complex.I * (cubeBump x : ℂ)) • ePlus)) (Icc 0 1) t
    simpa using ((((hasDerivAt_id t).ofReal_comp).smul_const
      (κ • (-pd 1 (fun y : Space => (cubeBump y : ℂ) • sigma3) x +
        (-2 * Complex.I * (cubeBump x : ℂ)) • ePlus))).const_add
      ((-2 * Complex.I * κ) • ePlus)).hasDerivWithinAt

/-- Witness 3: Non-abelian fixed-boundary connection (`FixedConnectionFaces 1 fixA`)
with `[fixA 0 0 0, fixA 0 1 0] ≠ 0` (`fixA_noncomm`), nonzero interior electric field
at `(1 / 2, 1 / 2, 1 / 2)`, and fixed normal momentum `-2 i κ E₊` on the `x₂`-faces,
for arbitrary `κ : ℂ`, `u : Space → Mat`, and `t ∈ [0, 1]`, instantiating
`shifted_normal_fixed` and `fixed_connection_flux_rate`. -/
theorem witness_fixed_connection_nonabelian (κ : ℂ) (u : Space → Mat)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ i x, OnBoxFace i x → fixP κ t i x = fixP κ 0 i x) ∧
    (∀ i x, OnBoxFace i x → fixDP κ i x = 0) ∧
    faceFlux (traceCLM 2) (fixDP κ) u = 0 ∧
    (∀ x, OnBoxFace 2 x → fixP κ t 2 x = (-2 * Complex.I * κ) • ePlus) ∧
    fixE t 0 (fun _ => (1 : ℝ) / 2) ≠ 0 := by
  have hnorm : ∀ i x, OnBoxFace i x → fixP κ t i x = fixP κ 0 i x := fun i x hx =>
    shifted_normal_fixed zero_lt_one (-Complex.I) κ fixA_fixed_faces
      (fun s _ j => fixA_diff s j) (fun s _ j y _ => fixA_hasDeriv s j y)
      (fun _ _ _ _ _ => rfl) ht i hx
  have hflux := fixed_connection_flux_rate zero_lt_one (-Complex.I) κ fixA_fixed_faces
    (fun s _ j => fixA_diff s j) (fun s _ j y _ => fixA_hasDeriv s j y)
    (fun _ _ _ _ _ => rfl) (traceCLM 2) u ht (fun j y _ => fixP_hasDeriv κ t j y)
  have hface2 : ∀ x, OnBoxFace 2 x → fixP κ t 2 x = (-2 * Complex.I * κ) • ePlus := by
    intro x hx
    rw [hnorm 2 x hx, fixP_affine]
    simp
  refine ⟨hnorm, hflux.1, hflux.2, hface2, ?_⟩
  intro h
  have h00 := congrArg (fun M : Mat => M 0 0) h
  norm_num [fixE, cubeBump, sigma3, pauli] at h00

/-! ### 4. Nonzero conserved Gauss-density witness -/

/-- Simple solution with nonzero conserved electric Gauss density `σ₃`. -/
def nzA (t : ℝ) : Fin 3 → Space → Mat :=
  ![fun _ => 0, fun _ => 0, fun x => ((-t * x 2 : ℝ) : ℂ) • sigma3]

/-- Time-independent electric field `E = (0, 0, x₂ σ₃)` with `D·E = σ₃ ≠ 0`. -/
def nzE (_ : ℝ) : Fin 3 → Space → Mat :=
  ![fun _ => 0, fun _ => 0, fun x => (x 2 : ℂ) • sigma3]

lemma pd_nzA (t : ℝ) (i j : Fin 3) (x : Space) :
    pd i (nzA t j) x = if j = 2 ∧ i = 2 then ((-t : ℝ) : ℂ) • sigma3 else 0 := by
  fin_cases j
  · simp [nzA, pd_const]
  · simp [nzA, pd_const]
  · change pd i (fun y : Space => ((-t * y 2 : ℝ) : ℂ) • sigma3) x =
      if (2 : Fin 3) = 2 ∧ i = 2 then ((-t : ℝ) : ℂ) • sigma3 else 0
    simp only [true_and]
    apply pd_eq_of_line
    · fun_prop
    · by_cases h : i = 2
      · subst h
        have h1 : HasDerivAt (fun r : ℝ => ((-t * r : ℝ) : ℂ)) ((-t : ℝ) : ℂ) (x 2) := by
          simpa using ((hasDerivAt_id (x 2)).const_mul (-t)).ofReal_comp
        simpa using h1.smul_const sigma3
      · simpa [h, Function.update_of_ne (Ne.symm h)] using
          hasDerivAt_const (x i) (((-t * x 2 : ℝ) : ℂ) • sigma3)

lemma pd_nzE (t : ℝ) (i j : Fin 3) (x : Space) :
    pd i (nzE t j) x = if j = 2 ∧ i = 2 then sigma3 else 0 := by
  fin_cases j
  · simp [nzE, pd_const]
  · simp [nzE, pd_const]
  · change pd i (fun y : Space => (y 2 : ℂ) • sigma3) x =
      if (2 : Fin 3) = 2 ∧ i = 2 then sigma3 else 0
    simp only [true_and]
    apply pd_eq_of_line
    · fun_prop
    · by_cases h : i = 2
      · subst h
        simpa using ((hasDerivAt_id (x 2)).ofReal_comp).smul_const sigma3
      · simpa [h, Function.update_of_ne (Ne.symm h)] using
          hasDerivAt_const (x i) ((x 2 : ℂ) • sigma3)

lemma nzA_magnetic (c : ℂ) (t : ℝ) (i : Fin 3) (x : Space) :
    magneticField c (nzA t) i x = 0 := by
  fin_cases i
  · change pd 1 (nzA t 2) x - pd 2 (nzA t 1) x + c • (nzA t 1 x * nzA t 2 x - nzA t 2 x * nzA t 1 x) = 0
    rw [pd_nzA, pd_nzA]
    simp [nzA]
  · change pd 2 (nzA t 0) x - pd 0 (nzA t 2) x + c • (nzA t 2 x * nzA t 0 x - nzA t 0 x * nzA t 2 x) = 0
    rw [pd_nzA, pd_nzA]
    simp [nzA]
  · change pd 0 (nzA t 1) x - pd 1 (nzA t 0) x + c • (nzA t 0 x * nzA t 1 x - nzA t 1 x * nzA t 0 x) = 0
    rw [pd_nzA, pd_nzA]
    simp [nzA]

/-- Witness 4: `canonical_gauss_on_box` preserves the nonzero Gauss density `σ₃ ≠ 0`
at every point of `[0, 1]³` and every `t ∈ [0, 1]`. -/
theorem witness_nonzero_gauss_conserved (κ : ℂ)
    (x : Space) (hx : x ∈ Icc (0 : Space) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∑ i, covD (-Complex.I) (nzA t) i (nzE t i) x) = sigma3 ∧
    (∑ i, covD (-Complex.I) (nzA t) i (nzE t i) x) ≠ 0 := by
  have hA : ∀ i, ContDiff ℝ 2 (Function.uncurry (fun s => nzA s i)) := by
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · change ContDiff ℝ 2 (fun p : ℝ × Space => ((-p.1 * p.2 2 : ℝ) : ℂ) • sigma3)
      have h1 : ContDiff ℝ 2 (fun p : ℝ × Space => -p.1 * p.2 2) :=
        contDiff_fst.neg.mul ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).comp contDiff_snd)
      exact (Complex.ofRealCLM.contDiff.comp h1).smul contDiff_const
  have hE : ∀ i, ContDiff ℝ 2 (Function.uncurry (fun s => nzE s i)) := by
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · change ContDiff ℝ 2 (fun p : ℝ × Space => (p.2 2 : ℂ) • sigma3)
      exact (Complex.ofRealCLM.contDiff.comp
        ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).comp contDiff_snd)).smul contDiff_const
  have hAt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i z, z ∈ Icc (0 : Space) 1 →
      HasDerivAt (fun r => nzA r i z) (-nzE s i z) s := by
    intro s _ i z _
    fin_cases i
    · simpa [nzA, nzE] using hasDerivAt_const s (0 : Mat)
    · simpa [nzA, nzE] using hasDerivAt_const s (0 : Mat)
    · change HasDerivAt (fun r : ℝ => ((-r * z 2 : ℝ) : ℂ) • sigma3)
        (-((z 2 : ℂ) • sigma3)) s
      have h1 : HasDerivAt (fun r : ℝ => ((-r * z 2 : ℝ) : ℂ)) (-(z 2 : ℂ)) s := by
        simpa using ((hasDerivAt_id s).neg.mul_const (z 2)).ofReal_comp
      simpa [neg_smul] using h1.smul_const sigma3
  have hPt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i z, z ∈ Icc (0 : Space) 1 →
      HasDerivAt (fun r => -nzE r i z + κ • magneticField (-Complex.I) (nzA r) i z)
        (-covCurl (-Complex.I) (nzA s)
          (fun j y => magneticField (-Complex.I) (nzA s) j y + κ • nzE s j y) i z) s := by
    intro s _ i z _
    simp only [nzA_magnetic, smul_zero, add_zero, zero_add]
    have hcurl0 : covCurl (-Complex.I) (nzA s) (fun j y => κ • nzE s j y) i z = 0 := by
      have hD0 (a b : Fin 3) (hab : a ≠ 2 ∨ b ≠ 2) :
          covD (-Complex.I) (nzA s) a (fun y => κ • nzE s b y) z = 0 := by
        have hpd : pd a (fun y => κ • nzE s b y) z = 0 := by
          rw [pd_const_smul κ ((T001_159.contDiff_H_space (hE b) s).differentiable two_ne_zero z),
            pd_nzE]
          rcases hab with ha | hb
          · simp [ha]
          · simp [hb]
        simp only [covD, hpd, zero_add]
        rcases hab with ha | hb
        · fin_cases a <;> simp_all [nzA]
        · fin_cases b <;> simp_all [nzE]
      fin_cases i
      · simp [covCurl, hD0 1 2 (Or.inl (by decide)), hD0 2 1 (Or.inr (by decide))]
      · simp [covCurl, hD0 2 0 (Or.inr (by decide)), hD0 0 2 (Or.inl (by decide))]
      · simp [covCurl, hD0 0 1 (Or.inl (by decide)), hD0 1 0 (Or.inl (by decide))]
    rw [hcurl0, neg_zero]
    exact hasDerivAt_const s (-nzE s i z)
  have hcons := canonical_gauss_on_box (-Complex.I) κ 0 1 hA hE hAt hPt x hx t ht
  have hinit : (∑ i, covD (-Complex.I) (nzA 0) i (nzE 0 i) x) = sigma3 := by
    rw [Fin.sum_univ_three]
    simp only [covD, pd_nzE]
    simp [nzA, nzE]
  rw [hcons, hinit]
  exact ⟨rfl, sigma3_ne_zero⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_169
