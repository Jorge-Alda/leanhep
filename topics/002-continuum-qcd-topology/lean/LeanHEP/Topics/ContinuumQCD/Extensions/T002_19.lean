/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import YM.QCD.Grass.SD

/-!
# T002-19: Exact single-flavor local axial identity at finite Wilson regulator

Consults `YM.QCD.Grass.integration`, `YM.QCD.Grass.answer`, `YM.QCD.Grass.vary`, and
`YM.QCD.Grass.form_row` in `YM.QCD.Grass.SD`, `YM.QCD.Grass.adapter`, `YM.QCD.Grass.volume_map`,
`YM.QCD.Grass.form`, `YM.QCD.Grass.gauss`, and `YM.QCD.Grass.gauss_map` in `YM.QCD.Grass.Gauss`,
`YM.QCD.Lat.bareD`, `YM.QCD.Lat.singleHop`, `YM.QCD.Lat.shift`, and `YM.QCD.Lat.chirality` in
`YM.QCD.Lattice.Stencil`, and `YM.Massive.Regulator.raw`, `YM.Massive.Regulator.D`,
`YM.Massive.Regulator.density`, `YM.Massive.Regulator.Z`, and `YM.Massive.Regulator.average` in
`YM.Massive.Finite.Core`.

Scope: Fixed finite lattice `n : YM.Lattice.Side`, flavor count `F : ℕ`, single flavor
`f₀ : YM.QCD.Flavor F`, real site function `α : YM.Lattice.Site n → ℝ`, and arbitrary Grassmann
insertion (`x : Fields n F` at fixed gauge configuration `U : Grid n`, or continuous
`x : Insertion n F` for `R.raw`). No continuum limit is taken, and no term (neither the explicit
Wilson term nor the vanishing finite-lattice Jacobian) is identified with a continuum anomaly.

Main results proved in this file:

1. **General finite-dimensional Grassmann identity via `integration` and `answer`:**
   For any finite index type `A`, matrices `X M : Matrix A A ℂ`, and element `x : Dirac A`,
   defines the even algebra derivations `deltaPsi X`, `deltaBar X`, and
   `deltaOp X := deltaPsi X + deltaBar X` acting by `deltaOp X (psi i) = ∑ j, X i j • psi j`
   and `deltaOp X (bar i) = ∑ j, X j i • bar j`. Proves:
   - `bar_variation_identity` (from `YM.QCD.Grass.answer`):
     `ber A (gauss M * (form (X * M) * x)) + ber A (gauss M * deltaBar X x) = X.trace * ber A (gauss M * x)`,
   - `psi_variation_identity` (from `YM.QCD.Grass.integration`):
     `ber A (gauss M * (form (M * X) * x)) + ber A (gauss M * deltaPsi X x) = X.trace * ber A (gauss M * x)`,
   - `general_axial_ibp_identity` (sum of both halves):
     `ber A (gauss M * (form (X * M + M * X) * x)) + ber A (gauss M * deltaOp X x) = (2 * X.trace) * ber A (gauss M * x)`.
   Thus the change-of-variables Jacobian term is explicitly `(2 * X.trace) * ber A (gauss M * x)`
   (`X.trace` from `psi` plus `X.trace` from `bar`).

2. **Single-flavor local axial generator and finite axial rotation (`axialGen`, `axialExp`):**
   - `axialGen f₀ α` acts as `siteAxial α := siteDiag α * chirality n` on flavor `f₀` and `0` on
     `f ≠ f₀`. It is symmetric (`(axialGen f₀ α)ᵀ = axialGen f₀ α`) and locally traceless
     (`(axialGen f₀ α).trace = 0`), so the infinitesimal change-of-variables Jacobian contribution
     vanishes identically (`2 * (axialGen f₀ α).trace = 0`).
   - `axialExp f₀ α z` (`z : ℂ`) acts as
     `exp(z * α(x) * g5) = cosh(z α(x)) • 1 + sinh(z α(x)) • g5` on flavor `f₀` and `1` on
     `f ≠ f₀`. Proves `(axialExp f₀ α z)ᵀ = axialExp f₀ α z`, `(axialExp f₀ α z).det = 1`,
     `axialExp f₀ α (Complex.I * (ε : ℂ)) ∈ unitary _` for `ε : ℝ`,
     `HasDerivAt (fun ε : ℝ => axialExp f₀ α (ε : ℂ) m₁ m₂) (axialGen f₀ α m₁ m₂) 0`, and the
     exact finite-lattice Berezin Jacobian identity
     `ber (Modes n F) (adapter (axialExp f₀ α z) (axialExp f₀ α z) x) = ber (Modes n F) x`
     (`ber_axial_jacobian`).

3. **Explicit decomposition of `bareD` and its anticommutator with `siteAxial α`:**
   Decomposes `bareD t U m = massOp m + diracOp t U + wilsonOp t U`, where
   `massOp m := (m : ℂ) • 1`,
   `diracOp t U := ∑ a, (2 : ℂ)⁻¹ • (onSpin n (gamma a) * (shift t U a - star (shift t U a)))`,
   and `wilsonOp t U := ∑ a, (1 - (2 : ℂ)⁻¹ • (shift t U a + star (shift t U a)))`.
   Computes the exact anticommutator `{siteAxial α, ·}` on each part:
   - Mass part: `(2 * (m : ℂ)) • siteAxial α` (`siteAxial_anticomm_massOp`),
   - Dirac hopping part: along each axis `a : Axis`,
     `{siteAxial α, diracHopOp t U a} = (2 : ℂ)⁻¹ • (onSpin n (gamma a * g5) * (siteDiffDiag α a * shift t U a + star (shift t U a) * siteDiffDiag α a))`
     (`siteAxial_anticomm_diracHopOp`), and the full sum `{siteAxial α, diracOp t U}` vanishes
     identically when `α` is constant (`siteAxial_anticomm_diracOp_const`),
   - Explicit Wilson part: along each axis `a : Axis`,
     `{siteAxial α, wilsonHopOp t U a} = chirality n * ((2 : ℂ) • siteDiag α - (2 : ℂ)⁻¹ • (siteSumDiag α a * shift t U a + star (shift t U a) * siteSumDiag α a))`
     (`siteAxial_anticomm_wilsonHopOp`); summed over `a : Axis`, for constant `α ≡ c` the full
     anticommutator `{siteAxial (fun _ => c), wilsonOp t U}` equals
     `(2 * (c : ℂ)) • (chirality n * wilsonOp t U)` (`siteAxial_anticomm_wilsonOp_const`) and is
     provably nonzero whenever `2 ≤ n.val` and `c ≠ 0`
     (`siteAxial_anticomm_wilsonOp_const_ne_zero`).

4. **Fixed-gauge-configuration identities (`U : Grid n`, arbitrary `x : Fields n F`):**
   - Exact finite-parameter identity (`ber_axial_finite`, `ber_axial_finite_factored`) for all
     `z : ℂ`.
   - Exact bilinear decompositions (`form_mass_anticomm`, `form_dirac_anticomm`,
     `form_dirac_anticomm_divergence`, `form_wilson_anticomm`, `form_wilson_anticomm_site`)
     expressing each part in terms of explicit Grassmann bilinears `pseudoBilinear`,
     `axialCurrentBilinear`, `wilsonLinkBilinear`, and `wilsonSiteBilinear`.
   - Exact four-term infinitesimal identity (`ber_axial_infinitesimal_decomposed`) and divergence
     form (`ber_axial_divergence_identity`), plus single-site specialization
     (`ber_axial_site_identity`).

5. **Integrated identities for `Regulator.raw` (and `Regulator.average`):**
   For every `R : Regulator n F`, `f₀ : Flavor F`, `α : Site n → ℝ`, and every continuous insertion
   `x : Insertion n F` (without any hypothesis on `R.β`, `R.m`, `R.Z`, or parity of `x`):
   - `raw_axial_finite`: exact finite-rotation identity for `R.raw`,
   - `raw_axial_infinitesimal_decomposed` and `raw_axial_divergence_identity`: exact 4-term
     identity separating the discrete axial-current divergence, mass term, explicit Wilson term,
     and insertion variation `deltaOp (axialGen f₀ α)`,
   - `raw_axial_site_identity` (single-site specialization at `x₀ : Site n`),
   - `raw_axial_global_identity` (constant `α ≡ c`, where the discrete divergence vanishes
     identically),
   - `average_axial_divergence_identity` under explicit `hZ : R.Z ≠ 0` (together with
     `average_eq_zero_of_Z_eq_zero` recording the degenerate `0⁻¹ = 0` collapse at `R.Z = 0`).

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_19

open Finset Function MeasureTheory
open YM (Axis)
open YM.Lattice (Side Site step)
open YM.QCD (Flavor Hue Mat su)
open YM.QCD.Grass (Alg Dirac Pairs atom atom_flip bar ber changeVars form form_add form_plus
  form_row gauss gauss_add gauss_map gauss_plus grade grade_atom integration adapter
  Minus Minus.slides probe psi thetaBasis vary vary_head vary_mul vary_off vary_one vary_self
  varies_exp volume_map continuous_gauss)
open YM.QCD.Lat (Bundle Fields Grid Insertion Modes Pinor Row Sheet Spike bareD chirality
  continuous_bareD continuous_shift forward g5 g5_sq g5_star gamma hi lo onSpin on_spin_add
  on_spin_mul on_spin_one on_spin_star opp projectors ride_ad ride_add ride_mul ride_smul
  ride_sub ridden rides shift shift_spin singleHop swap_hi swap_lo thread touch touch_add
  touch_mul touch_one touch_star wave wave_add wave_mul wave_one wave_star five back_spin)
open YM.Massive (Regulator)
open scoped BigOperators Matrix

/-! ## 1. General finite-dimensional Grassmann variation identity via `integration` and `answer` -/

section GeneralGrassmannIBP

variable {A : Type*} [Fintype A]

theorem form_smul (c : ℂ) (M : Matrix A A ℂ) : form (c • M) = c • form M := by
  unfold form
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem form_sub (M N : Matrix A A ℂ) : form (M - N) = form M - form N := by
  unfold form
  simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem form_zero_mat : form (0 : Matrix A A ℂ) = 0 := by
  unfold form
  simp

theorem form_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix A A ℂ) :
    form (∑ i ∈ s, M i) = ∑ i ∈ s, form (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form_zero_mat]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, form_add, ih, Finset.sum_insert ha]

/-- Column-contraction partner of `YM.QCD.Grass.form_row`:
`vary (Sum.inl j) (form M) = ∑ i, M i j • bar i`. -/
theorem form_col (j : A) (M : Matrix A A ℂ) :
    vary (Sum.inl j) (form M) = ∑ i : A, M i j • bar i := by
  classical
  unfold form
  simp only [map_sum, map_smul]
  have hterm (i l : A) : vary (Sum.inl j) (psi l * bar i) = if j = l then bar i else 0 := by
    rw [vary_head]
    have hoff : vary (Sum.inl j) (bar i) = 0 := vary_off (Sum.inl j) (Sum.inr i) (by simp)
    rw [hoff, mul_zero, sub_zero]
    by_cases h : j = l
    · subst h; simp [probe]
    · simp [probe, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [hterm i j]
  · intro l _ hl; simp [hterm i l, Ne.symm hl]
  · simp

/-- `psi`-contraction partner of `YM.QCD.Grass.answer`, derived directly from
`YM.QCD.Grass.integration (gauss M * x) (Sum.inl j)`. -/
theorem answer_psi (j : A) (M : Matrix A A ℂ) (x : Dirac A) :
    ber A (gauss M * ((∑ i : A, M i j • bar i) * x)) + ber A (gauss M * vary (Sum.inl j) x) = 0 := by
  have he := integration (gauss M * x) (Sum.inl j)
  rw [vary_mul, show grade (gauss M) = gauss M from gauss_plus M, gauss,
    varies_exp _ _ (form_plus M), form_col, mul_assoc, map_add] at he
  exact he

/-- Infinitesimal linear transformation on the `psi` generators:
`deltaPsi X x = ∑ i, ∑ j, X i j • (psi j * vary (Sum.inl i) x)`. -/
noncomputable def deltaPsi (X : Matrix A A ℂ) : Dirac A →ₗ[ℂ] Dirac A where
  toFun x := ∑ i : A, ∑ j : A, X i j • (psi j * vary (Sum.inl i) x)
  map_add' x y := by
    simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul, mul_smul_comm, smul_comm _ c, Finset.smul_sum, RingHom.id_apply]

/-- Infinitesimal linear transformation on the `bar` generators (transposed row convention
matching `adapter B C` with `C = exp(ε Xᵀ)`):
`deltaBar X x = ∑ i, ∑ j, X j i • (bar j * vary (Sum.inr i) x)`. -/
noncomputable def deltaBar (X : Matrix A A ℂ) : Dirac A →ₗ[ℂ] Dirac A where
  toFun x := ∑ i : A, ∑ j : A, X j i • (bar j * vary (Sum.inr i) x)
  map_add' x y := by
    simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul, mul_smul_comm, smul_comm _ c, Finset.smul_sum, RingHom.id_apply]

/-- Combined infinitesimal transformation on `psi` and `bar`: `deltaOp X := deltaPsi X + deltaBar X`. -/
noncomputable def deltaOp (X : Matrix A A ℂ) : Dirac A →ₗ[ℂ] Dirac A :=
  deltaPsi X + deltaBar X

/-- Helper: `atom a * vary b` is an ungraded (even) derivation on `Dirac A`. -/
theorem atom_mul_vary_mul (a b : Pairs A) (x y : Dirac A) :
    atom a * vary b (x * y) = (atom a * vary b x) * y + x * (atom a * vary b y) := by
  have hslide : atom a * grade x = x * atom a := (Minus.slides (grade_atom a) x).symm
  rw [vary_mul, mul_add, ← mul_assoc, ← mul_assoc, hslide, mul_assoc, mul_assoc]

/-- Action of `deltaPsi X` on `psi k` and `bar k`. -/
theorem deltaPsi_psi (X : Matrix A A ℂ) (k : A) :
    deltaPsi X (psi k) = ∑ j : A, X k j • psi j := by
  change ∑ i : A, ∑ j : A, X i j • (psi j * vary (Sum.inl i) (psi k)) = _
  rw [Finset.sum_eq_single k]
  · simp [psi, vary_self]
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [psi, vary_off (Sum.inl i) (Sum.inl k) (by simp [hi]), mul_zero, smul_zero]
  · simp

theorem deltaPsi_bar (X : Matrix A A ℂ) (k : A) :
    deltaPsi X (bar k) = 0 := by
  change ∑ i : A, ∑ j : A, X i j • (psi j * vary (Sum.inl i) (bar k)) = 0
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [bar, vary_off (Sum.inl i) (Sum.inr k) (by simp), mul_zero, smul_zero]

/-- Action of `deltaBar X` on `psi k` and `bar k`. -/
theorem deltaBar_psi (X : Matrix A A ℂ) (k : A) :
    deltaBar X (psi k) = 0 := by
  change ∑ i : A, ∑ j : A, X j i • (bar j * vary (Sum.inr i) (psi k)) = 0
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [psi, vary_off (Sum.inr i) (Sum.inl k) (by simp), mul_zero, smul_zero]

theorem deltaBar_bar (X : Matrix A A ℂ) (k : A) :
    deltaBar X (bar k) = ∑ j : A, X j k • bar j := by
  change ∑ i : A, ∑ j : A, X j i • (bar j * vary (Sum.inr i) (bar k)) = _
  rw [Finset.sum_eq_single k]
  · simp [bar, vary_self]
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [bar, vary_off (Sum.inr i) (Sum.inr k) (by simp [hi]), mul_zero, smul_zero]
  · simp

/-- `deltaOp X` acts as `psi k ↦ ∑ j, X k j • psi j` and `bar k ↦ ∑ j, X j k • bar j`, and is
an even algebra derivation (`deltaOp X 1 = 0`, `deltaOp X (x * y) = deltaOp X x * y + x * deltaOp X y`). -/
theorem deltaOp_psi (X : Matrix A A ℂ) (k : A) :
    deltaOp X (psi k) = ∑ j : A, X k j • psi j := by
  simp [deltaOp, deltaPsi_psi, deltaBar_psi]

theorem deltaOp_bar (X : Matrix A A ℂ) (k : A) :
    deltaOp X (bar k) = ∑ j : A, X j k • bar j := by
  simp [deltaOp, deltaPsi_bar, deltaBar_bar]

theorem deltaOp_one (X : Matrix A A ℂ) : deltaOp X 1 = 0 := by
  change (∑ i : A, ∑ j : A, X i j • (psi j * vary (Sum.inl i) 1)) +
    (∑ i : A, ∑ j : A, X j i • (bar j * vary (Sum.inr i) 1)) = 0
  simp [vary_one]

theorem deltaOp_mul (X : Matrix A A ℂ) (x y : Dirac A) :
    deltaOp X (x * y) = deltaOp X x * y + x * deltaOp X y := by
  have hpsi : deltaPsi X (x * y) = deltaPsi X x * y + x * deltaPsi X y := by
    change (∑ i : A, ∑ j : A, X i j • (psi j * vary (Sum.inl i) (x * y))) =
      (∑ i : A, ∑ j : A, X i j • (psi j * vary (Sum.inl i) x)) * y +
      x * (∑ i : A, ∑ j : A, X i j • (psi j * vary (Sum.inl i) y))
    simp only [psi, atom_mul_vary_mul, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  have hbar : deltaBar X (x * y) = deltaBar X x * y + x * deltaBar X y := by
    change (∑ i : A, ∑ j : A, X j i • (bar j * vary (Sum.inr i) (x * y))) =
      (∑ i : A, ∑ j : A, X j i • (bar j * vary (Sum.inr i) x)) * y +
      x * (∑ i : A, ∑ j : A, X j i • (bar j * vary (Sum.inr i) y))
    simp only [bar, atom_mul_vary_mul, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  simp only [deltaOp, LinearMap.add_apply, hpsi, hbar, add_mul, mul_add]
  abel

/-- Infinitesimal `bar`-variation identity, derived directly from `YM.QCD.Grass.answer`:
`ber A (gauss M * (form (X * M) * x)) + ber A (gauss M * deltaBar X x) = X.trace * ber A (gauss M * x)`. -/
theorem bar_variation_identity [DecidableEq A] (X M : Matrix A A ℂ) (x : Dirac A) :
    ber A (gauss M * (form (X * M) * x)) + ber A (gauss M * deltaBar X x) =
      X.trace * ber A (gauss M * x) := by
  have hpt (i k : A) :
      ber A (gauss M * ((∑ j : A, M i j • (psi j * bar k)) * x)) +
        ber A (gauss M * (bar k * vary (Sum.inr i) x)) =
      (if i = k then (1 : ℂ) else 0) * ber A (gauss M * x) := by
    have ha := YM.QCD.Grass.answer i M (bar k * x)
    have hlhs :
        (∑ j : A, M i j • psi j) * (bar k * x) =
          (∑ j : A, M i j • (psi j * bar k)) * x := by
      simp only [Finset.sum_mul, smul_mul_assoc, mul_assoc]
    have hrhs :
        vary (Sum.inr i) (bar k * x) =
          (if i = k then (1 : ℂ) else 0) • x - bar k * vary (Sum.inr i) x := by
      rw [bar, vary_head]
      by_cases h : i = k
      · subst h; simp [probe]
      · simp [probe, h]
    rw [hlhs, hrhs, mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul] at ha
    linear_combination ha
  have hsum :
      (∑ i : A, ∑ k : A, X k i *
        (ber A (gauss M * ((∑ j : A, M i j • (psi j * bar k)) * x)) +
          ber A (gauss M * (bar k * vary (Sum.inr i) x)))) =
      ∑ i : A, ∑ k : A, X k i * ((if i = k then (1 : ℂ) else 0) * ber A (gauss M * x)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => congrArg (X k i * ·) (hpt i k)
  have hrhs_eq :
      (∑ i : A, ∑ k : A, X k i * ((if i = k then (1 : ℂ) else 0) * ber A (gauss M * x))) =
        X.trace * ber A (gauss M * x) := by
    simp only [Matrix.trace, Matrix.diag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have hform_eq :
      (∑ i : A, ∑ k : A, X k i * ber A (gauss M * ((∑ j : A, M i j • (psi j * bar k)) * x))) =
        ber A (gauss M * (form (X * M) * x)) := by
    have hmat :
        form (X * M) = ∑ i : A, ∑ k : A, X k i • ∑ j : A, M i j • (psi j * bar k) := by
      unfold form
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      calc
        (∑ k : A, ∑ j : A, ∑ i : A, (X k i * M i j) • (psi j * bar k))
            = ∑ k : A, ∑ i : A, ∑ j : A, (X k i * M i j) • (psi j * bar k) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : A, ∑ k : A, ∑ j : A, (X k i * M i j) • (psi j * bar k) :=
              Finset.sum_comm
    rw [hmat, Finset.sum_mul]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul,
      smul_eq_mul]
  have hbar_eq :
      (∑ i : A, ∑ k : A, X k i * ber A (gauss M * (bar k * vary (Sum.inr i) x))) =
        ber A (gauss M * deltaBar X x) := by
    change _ = ber A (gauss M * ∑ i : A, ∑ k : A, X k i • (bar k * vary (Sum.inr i) x))
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  rw [hform_eq, hbar_eq, hrhs_eq] at hsum
  exact hsum

/-- Infinitesimal `psi`-variation identity, derived directly from `YM.QCD.Grass.integration`
via `answer_psi`:
`ber A (gauss M * (form (M * X) * x)) + ber A (gauss M * deltaPsi X x) = X.trace * ber A (gauss M * x)`. -/
theorem psi_variation_identity [DecidableEq A] (X M : Matrix A A ℂ) (x : Dirac A) :
    ber A (gauss M * (form (M * X) * x)) + ber A (gauss M * deltaPsi X x) =
      X.trace * ber A (gauss M * x) := by
  have hpt (j k : A) :
      ber A (gauss M * ((∑ i : A, M i j • (psi k * bar i)) * x)) +
        ber A (gauss M * (psi k * vary (Sum.inl j) x)) =
      (if j = k then (1 : ℂ) else 0) * ber A (gauss M * x) := by
    have ha := answer_psi j M (psi k * x)
    have hlhs :
        (∑ i : A, M i j • bar i) * (psi k * x) =
          -((∑ i : A, M i j • (psi k * bar i)) * x) := by
      simp only [Finset.sum_mul, smul_mul_assoc, mul_assoc, ← Finset.sum_neg_distrib,
        ← smul_neg, ← neg_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hflip : bar i * psi k = -(psi k * bar i) :=
        atom_flip (A := Pairs A) (Sum.inr i) (Sum.inl k)
      rw [← mul_assoc (bar i), hflip, neg_mul, neg_mul, mul_assoc]
    have hrhs :
        vary (Sum.inl j) (psi k * x) =
          (if j = k then (1 : ℂ) else 0) • x - psi k * vary (Sum.inl j) x := by
      rw [psi, vary_head]
      by_cases h : j = k
      · subst h; simp [probe]
      · simp [probe, h]
    rw [hlhs, hrhs, mul_neg, map_neg, mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul] at ha
    linear_combination -ha
  have hsum :
      (∑ j : A, ∑ k : A, X j k *
        (ber A (gauss M * ((∑ i : A, M i j • (psi k * bar i)) * x)) +
          ber A (gauss M * (psi k * vary (Sum.inl j) x)))) =
      ∑ j : A, ∑ k : A, X j k * ((if j = k then (1 : ℂ) else 0) * ber A (gauss M * x)) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => congrArg (X j k * ·) (hpt j k)
  have hrhs_eq :
      (∑ j : A, ∑ k : A, X j k * ((if j = k then (1 : ℂ) else 0) * ber A (gauss M * x))) =
        X.trace * ber A (gauss M * x) := by
    simp only [Matrix.trace, Matrix.diag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have hform_eq :
      (∑ j : A, ∑ k : A, X j k * ber A (gauss M * ((∑ i : A, M i j • (psi k * bar i)) * x))) =
        ber A (gauss M * (form (M * X) * x)) := by
    have hmat :
        form (M * X) = ∑ j : A, ∑ k : A, X j k • ∑ i : A, M i j • (psi k * bar i) := by
      unfold form
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      calc
        (∑ k : A, ∑ i : A, ∑ j : A, (M i j * X j k) • (psi k * bar i))
            = ∑ k : A, ∑ j : A, ∑ i : A, (X j k * M i j) • (psi k * bar i) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [mul_comm]
        _ = ∑ j : A, ∑ k : A, ∑ i : A, (X j k * M i j) • (psi k * bar i) := Finset.sum_comm
    rw [hmat, Finset.sum_mul]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul,
      smul_eq_mul]
  have hpsi_eq :
      (∑ j : A, ∑ k : A, X j k * ber A (gauss M * (psi k * vary (Sum.inl j) x))) =
        ber A (gauss M * deltaPsi X x) := by
    change _ = ber A (gauss M * ∑ j : A, ∑ k : A, X j k • (psi k * vary (Sum.inl j) x))
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  rw [hform_eq, hpsi_eq, hrhs_eq] at hsum
  exact hsum

/-- Combined general infinitesimal Berezin identity for arbitrary `X M : Matrix A A ℂ` and
`x : Dirac A`, exhibiting the explicit change-of-variables Jacobian term
`(2 * X.trace) * ber A (gauss M * x)` (`X.trace` from `psi` plus `X.trace` from `bar`). -/
theorem general_axial_ibp_identity [DecidableEq A] (X M : Matrix A A ℂ) (x : Dirac A) :
    ber A (gauss M * (form (X * M + M * X) * x)) + ber A (gauss M * deltaOp X x) =
      (2 * X.trace) * ber A (gauss M * x) := by
  have hbar := bar_variation_identity X M x
  have hpsi := psi_variation_identity X M x
  have h1 :
      ber A (gauss M * (form (X * M + M * X) * x)) =
        ber A (gauss M * (form (X * M) * x)) + ber A (gauss M * (form (M * X) * x)) := by
    rw [form_add, add_mul, mul_add, map_add]
  have h2 :
      ber A (gauss M * deltaOp X x) =
        ber A (gauss M * deltaPsi X x) + ber A (gauss M * deltaBar X x) := by
    simp only [deltaOp, LinearMap.add_apply, mul_add, map_add]
  rw [h1, h2]
  linear_combination hbar + hpsi

end GeneralGrassmannIBP

/-! ## 2. Single-flavor local axial generator and finite axial rotation -/

section AxialGeneratorAndRotation

variable {n : Side} {F : ℕ}

/-- Diagonal entries of `g5 = sz ⊗ₖ 1` on `Pinor = Fin 2 × Fin 2`: `+1` for `p.1 = 0`,
`-1` for `p.1 = 1`. -/
def g5Diag (p : Pinor) : ℝ := if p.1 = 0 then 1 else -1

/-- `g5` is explicitly diagonal with entries `(g5Diag p : ℂ)`. -/
theorem g5_eq_diagonal : g5 = Matrix.diagonal (fun p : Pinor => (g5Diag p : ℂ)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [g5, YM.QCD.Lat.sz, g5Diag, Matrix.kroneckerMap_apply]

theorem g5_transpose : g5ᵀ = g5 := by
  rw [g5_eq_diagonal]
  ext p₁ p₂
  by_cases h : p₁ = p₂
  · subst h; simp
  · simp [Matrix.transpose_apply, h, Ne.symm h]

theorem g5_trace : g5.trace = 0 := by
  rw [g5_eq_diagonal, Matrix.trace_diagonal]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, g5Diag, if_true,
    show (1 : Fin 2) ≠ 0 by decide, if_false, Complex.ofReal_one, Complex.ofReal_neg]
  ring

/-- Site-diagonal multiplication matrix on one flavor:
`(siteDiag α)_{(x,f),(y,f')} = δ_{x,y} α(x) δ_{f,f'}`. -/
noncomputable def siteDiag (α : Site n → ℝ) : Sheet n :=
  rides (Equiv.refl (Site n)) (fun x => (α x : ℂ) • (1 : Bundle))

/-- Local single-flavor axial generator on `Sheet n`: `siteAxial α := siteDiag α * chirality n`. -/
noncomputable def siteAxial (α : Site n → ℝ) : Sheet n :=
  siteDiag α * chirality n

theorem siteAxial_eq_rides (α : Site n → ℝ) :
    siteAxial α = rides (Equiv.refl (Site n)) (fun x => (α x : ℂ) • wave g5) := by
  unfold siteAxial siteDiag chirality onSpin
  rw [ride_mul]
  congr 1
  funext x
  simp only [smul_mul_assoc, one_mul]

theorem siteDiag_comm_onSpin (α : Site n → ℝ) (Y : Spike) :
    Commute (siteDiag α) (onSpin n Y) := by
  show siteDiag α * onSpin n Y = onSpin n Y * siteDiag α
  unfold siteDiag onSpin
  rw [ride_mul, ride_mul]
  congr 1
  funext x
  simp only [Equiv.refl_apply, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem siteAxial_eq_chirality_mul_siteDiag (α : Site n → ℝ) :
    siteAxial α = chirality n * siteDiag α :=
  (siteDiag_comm_onSpin α g5).eq

theorem siteAxial_transpose (α : Site n → ℝ) : (siteAxial α)ᵀ = siteAxial α := by
  rw [siteAxial_eq_rides]
  ext ⟨x, p, h⟩ ⟨y, p', h'⟩
  simp only [Matrix.transpose_apply, rides, Matrix.of_apply, Equiv.refl_apply]
  by_cases hxy : y = x
  · subst hxy
    simp only [if_true, Matrix.smul_apply, smul_eq_mul, wave, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    have hg : g5 p' p = g5 p p' := by
      have := congrFun (congrFun g5_transpose p) p'
      simpa [Matrix.transpose_apply] using this
    rw [hg]
    by_cases hh : h = h'
    · subst hh; simp
    · simp [hh, Ne.symm hh]
  · simp [hxy, Ne.symm hxy]

theorem siteAxial_trace (α : Site n → ℝ) : (siteAxial α).trace = 0 := by
  rw [siteAxial_eq_rides]
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Fintype.sum_prod_type]
  have hentry : ∀ (p : Pinor) (h : Hue),
      rides (Equiv.refl (Site n)) (fun x => (α x : ℂ) • wave g5) (x, p, h) (x, p, h) =
        (α x : ℂ) * g5 p p := fun p h => by
    simp [rides, wave, Matrix.kroneckerMap_apply]
  simp_rw [hentry]
  calc
    (∑ p : Pinor, ∑ _h : Hue, (α x : ℂ) * g5 p p)
        = (α x : ℂ) * (∑ p : Pinor, ∑ _h : Hue, g5 p p) := by
          simp only [Finset.mul_sum]
    _ = (α x : ℂ) * ((3 : ℂ) * g5.trace) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat, ← Finset.mul_sum, Matrix.trace, Matrix.diag]
    _ = 0 := by rw [g5_trace, mul_zero, mul_zero]

/-- Embed a single-flavor operator `S : Sheet n` into flavor `f₀ : Flavor F`, acting as `0` on
all flavors `f ≠ f₀`. -/
noncomputable def flavorEmbed (f₀ : Flavor F) (S : Sheet n) :
    Matrix (Modes n F) (Modes n F) ℂ :=
  Matrix.blockDiagonal (fun f : Flavor F => if f = f₀ then S else 0)

theorem flavorEmbed_add (f₀ : Flavor F) (S T : Sheet n) :
    flavorEmbed f₀ (S + T) = flavorEmbed f₀ S + flavorEmbed f₀ T := by
  unfold flavorEmbed
  rw [← Matrix.blockDiagonal_add]
  congr 1
  funext f
  by_cases hf : f = f₀ <;> simp [hf]

theorem flavorEmbed_smul (f₀ : Flavor F) (c : ℂ) (S : Sheet n) :
    flavorEmbed f₀ (c • S) = c • flavorEmbed f₀ S := by
  unfold flavorEmbed
  rw [← Matrix.blockDiagonal_smul]
  congr 1
  funext f
  by_cases hf : f = f₀ <;> simp [hf]

theorem flavorEmbed_zero (f₀ : Flavor F) :
    flavorEmbed f₀ (0 : Sheet n) = 0 := by
  unfold flavorEmbed
  ext ⟨r₁, f₁⟩ ⟨r₂, f₂⟩
  simp [Matrix.blockDiagonal_apply]

/-- Single-flavor local axial generator on `Modes n F`, acting as `siteAxial α` on flavor `f₀`
and `0` on all other flavors `f ≠ f₀`. -/
noncomputable def axialGen (f₀ : Flavor F) (α : Site n → ℝ) :
    Matrix (Modes n F) (Modes n F) ℂ :=
  flavorEmbed f₀ (siteAxial α)

theorem axialGen_transpose (f₀ : Flavor F) (α : Site n → ℝ) :
    (axialGen f₀ α)ᵀ = axialGen f₀ α := by
  unfold axialGen flavorEmbed
  ext ⟨r₁, f₁⟩ ⟨r₂, f₂⟩
  simp only [Matrix.transpose_apply, Matrix.blockDiagonal_apply]
  by_cases hf : f₂ = f₁
  · subst hf
    simp only [if_true]
    split_ifs
    · have := congrFun (congrFun (siteAxial_transpose α) r₁) r₂
      simpa [Matrix.transpose_apply] using this
    · rfl
  · simp [hf, Ne.symm hf]

/-- The single-flavor local axial generator has identically zero trace (hence its infinitesimal
change-of-variables Jacobian term `2 * (axialGen f₀ α).trace` vanishes identically). -/
theorem axialGen_trace (f₀ : Flavor F) (α : Site n → ℝ) :
    (axialGen f₀ α).trace = 0 := by
  unfold axialGen flavorEmbed
  rw [Matrix.trace_blockDiagonal]
  refine Finset.sum_eq_zero fun f _ => ?_
  split_ifs
  · exact siteAxial_trace α
  · exact Matrix.trace_zero _ _

/-- The anticommutator `{axialGen f₀ α, R.D U}` isolates flavor `f₀` and drops all `f ≠ f₀`. -/
theorem axialGen_anticomm_D (R : Regulator n F) (U : Grid n) (f₀ : Flavor F) (α : Site n → ℝ) :
    axialGen f₀ α * R.D U + R.D U * axialGen f₀ α =
      flavorEmbed f₀
        (siteAxial α * bareD R.t U (R.m f₀) + bareD R.t U (R.m f₀) * siteAxial α) := by
  unfold axialGen flavorEmbed Regulator.D
  rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_add]
  congr 1
  funext f
  by_cases hf : f = f₀
  · subst hf; simp
  · simp [hf]

/-- Finite single-flavor local axial transformation `exp(z * axialGen f₀ α)` for any complex
parameter `z : ℂ` (real `ε` gives `exp(ε α(x) g5)`, imaginary `i * ε` gives unitary
`exp(i ε α(x) g5)`). -/
noncomputable def axialExp (f₀ : Flavor F) (α : Site n → ℝ) (z : ℂ) :
    Matrix (Modes n F) (Modes n F) ℂ :=
  Matrix.diagonal fun m : Modes n F =>
    if m.2 = f₀ then Complex.exp (z * (α m.1.1 : ℂ) * (g5Diag m.1.2.1 : ℂ)) else 1

/-- Closed-form block decomposition of `axialExp f₀ α z`: acts as `1` on flavors `f ≠ f₀` and as
`cosh(z α(x)) • 1 + sinh(z α(x)) • g5` at each site `x` on flavor `f₀`. -/
theorem axialExp_eq_blockDiagonal (f₀ : Flavor F) (α : Site n → ℝ) (z : ℂ) :
    axialExp f₀ α z =
      Matrix.blockDiagonal (fun f : Flavor F =>
        if f = f₀ then
          rides (Equiv.refl (Site n))
            (fun x => wave (Complex.cosh (z * (α x : ℂ)) • (1 : Spike) +
              Complex.sinh (z * (α x : ℂ)) • g5))
        else 1) := by
  ext ⟨⟨x, p, h⟩, f⟩ ⟨⟨y, p', h'⟩, f'⟩
  simp only [axialExp, Matrix.diagonal_apply, Matrix.blockDiagonal_apply]
  by_cases hff : f = f'
  · subst hff
    simp only [if_true]
    by_cases hf0 : f = f₀
    · subst hf0
      simp only [if_true, rides, Matrix.of_apply, Equiv.refl_apply, wave,
        Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      rw [g5_eq_diagonal]
      by_cases hxy : x = y
      · subst hxy
        simp only [if_true, Matrix.diagonal_apply]
        by_cases hpp : p = p'
        · subst hpp
          by_cases hhh : h = h'
          · subst hhh
            simp only [if_true, mul_one]
            rcases p with ⟨p₁, p₂⟩
            by_cases hp1 : p₁ = 0
            · simp only [g5Diag, hp1, if_true, Complex.ofReal_one, mul_one]
              exact (Complex.cosh_add_sinh _).symm
            · simp only [g5Diag, hp1, if_false, Complex.ofReal_neg, Complex.ofReal_one,
                mul_neg_one]
              rw [← sub_eq_add_neg]
              exact (Complex.cosh_sub_sinh _).symm
          · simp [hhh]
        · simp [hpp]
      · simp [hxy]
    · simp only [if_false, hf0, Matrix.one_apply]
      by_cases hxy : (x, p, h) = (y, p', h') <;> simp [hxy]
  · simp [hff]

theorem axialExp_zero (f₀ : Flavor F) (α : Site n → ℝ) :
    axialExp f₀ α 0 = 1 := by
  ext m₁ m₂
  simp only [axialExp, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem axialExp_add (f₀ : Flavor F) (α : Site n → ℝ) (z₁ z₂ : ℂ) :
    axialExp f₀ α z₁ * axialExp f₀ α z₂ = axialExp f₀ α (z₁ + z₂) := by
  unfold axialExp
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext m
  split_ifs
  · rw [← Complex.exp_add]; congr 1; ring
  · simp

theorem axialExp_transpose (f₀ : Flavor F) (α : Site n → ℝ) (z : ℂ) :
    (axialExp f₀ α z)ᵀ = axialExp f₀ α z := by
  unfold axialExp
  ext m₁ m₂
  by_cases h : m₁ = m₂
  · subst h; simp
  · simp [Matrix.transpose_apply, h, Ne.symm h]

/-- Exact determinant of the finite single-flavor local axial rotation:
`(axialExp f₀ α z).det = 1` for every `n`, `F`, `f₀`, `α`, and `z : ℂ`. -/
theorem axialExp_det (f₀ : Flavor F) (α : Site n → ℝ) (z : ℂ) :
    (axialExp f₀ α z).det = 1 := by
  unfold axialExp
  rw [Matrix.det_diagonal]
  simp only [Fintype.prod_prod_type]
  refine Finset.prod_eq_one fun x _ => ?_
  rw [Fin.prod_univ_two, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p₂ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun h _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun f _ => ?_
  by_cases hf : f = f₀
  · subst hf
    simp only [if_true, g5Diag, show (1 : Fin 2) ≠ 0 by decide, if_false,
      Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg_one, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero]
  · simp [hf]

/-- For purely imaginary parameter `i * ε` (`ε : ℝ`), `axialExp f₀ α (Complex.I * (ε : ℂ))`
is unitary (`∈ unitary _`). -/
theorem axialExp_unitary (f₀ : Flavor F) (α : Site n → ℝ) (ε : ℝ) :
    axialExp f₀ α (Complex.I * (ε : ℂ)) ∈ unitary _ := by
  have hstar : star (axialExp f₀ α (Complex.I * (ε : ℂ))) =
      axialExp f₀ α (-(Complex.I * (ε : ℂ))) := by
    unfold axialExp
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext m
    by_cases hf : m.2 = f₀
    · simp only [hf, if_true, Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_I, Complex.conj_ofReal]
      congr 1; ring
    · simp [hf]
  constructor
  · rw [hstar, axialExp_add, neg_add_cancel, axialExp_zero]
  · rw [hstar, axialExp_add, add_neg_cancel, axialExp_zero]

/-- Entrywise derivative of `ε ↦ axialExp f₀ α (ε : ℂ)` at `0` recovers `axialGen f₀ α`. -/
theorem hasDerivAt_axialExp_entry (f₀ : Flavor F) (α : Site n → ℝ) (m₁ m₂ : Modes n F) :
    HasDerivAt (fun ε : ℝ => axialExp f₀ α (ε : ℂ) m₁ m₂) (axialGen f₀ α m₁ m₂) 0 := by
  have hgen :
      axialGen f₀ α m₁ m₂ =
        if m₁ = m₂ then
          if m₁.2 = f₀ then (α m₁.1.1 : ℂ) * (g5Diag m₁.1.2.1 : ℂ) else 0
        else 0 := by
    rcases m₁ with ⟨⟨x, p, h⟩, f⟩
    rcases m₂ with ⟨⟨y, p', h'⟩, f'⟩
    unfold axialGen flavorEmbed
    rw [siteAxial_eq_rides, Matrix.blockDiagonal_apply]
    by_cases hff : f = f'
    · subst hff
      simp only [if_true]
      by_cases hf0 : f = f₀
      · subst hf0
        simp only [if_true, rides, Matrix.of_apply, Equiv.refl_apply, wave,
          Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [g5_eq_diagonal]
        by_cases hxy : x = y
        · subst hxy
          by_cases hpp : p = p'
          · subst hpp
            by_cases hhh : h = h'
            · subst hhh; simp
            · simp [hhh]
          · simp [hpp]
        · simp [hxy]
      · simp only [if_false, hf0, Matrix.zero_apply]
        split_ifs <;> rfl
    · simp [hff]
  rw [hgen]
  unfold axialExp
  simp only [Matrix.diagonal_apply]
  by_cases h12 : m₁ = m₂
  · subst h12
    simp only [if_true]
    by_cases hf0 : m₁.2 = f₀
    · simp only [if_true, hf0]
      have hc : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      have harg :
          HasDerivAt (fun ε : ℝ => (ε : ℂ) * (α m₁.1.1 : ℂ) * (g5Diag m₁.1.2.1 : ℂ))
            ((α m₁.1.1 : ℂ) * (g5Diag m₁.1.2.1 : ℂ)) 0 := by
        simpa using (hc.mul_const (α m₁.1.1 : ℂ)).mul_const (g5Diag m₁.1.2.1 : ℂ)
      simpa using harg.cexp
    · simp only [if_false, hf0]
      exact hasDerivAt_const (0 : ℝ) (1 : ℂ)
  · simp only [if_false, h12]
    exact hasDerivAt_const (0 : ℝ) (0 : ℂ)

/-- Exact Berezin Jacobian of the finite single-flavor local axial change of variables:
`ber (Modes n F) (adapter (axialExp f₀ α z) (axialExp f₀ α z) x) = ber (Modes n F) x`
for every `f₀`, `α`, `z : ℂ`, and `x : Fields n F` (since `det(axialExp) * det(axialExp) = 1 * 1 = 1`). -/
theorem ber_axial_jacobian (f₀ : Flavor F) (α : Site n → ℝ) (z : ℂ) (x : Fields n F) :
    ber (Modes n F) (adapter (axialExp f₀ α z) (axialExp f₀ α z) x) = ber (Modes n F) x := by
  rw [volume_map, axialExp_det, one_mul, one_mul]

end AxialGeneratorAndRotation

/-! ## 3. Explicit decomposition of `bareD` and its anticommutator with `siteAxial α` -/

section BareDDecomposition

variable {n : Side}

/-- Bare mass part of `bareD t U m`: `massOp m := (m : ℂ) • 1`. -/
noncomputable def massOp (m : ℝ) : Sheet n := (m : ℂ) • (1 : Sheet n)

/-- Directional naive Dirac hopping part of `1 - singleHop t U a`:
`diracHopOp t U a := (2 : ℂ)⁻¹ • (onSpin n (gamma a) * (shift t U a - star (shift t U a)))`. -/
noncomputable def diracHopOp (t : Site n) (U : Grid n) (a : Axis) : Sheet n :=
  (2 : ℂ)⁻¹ • (onSpin n (gamma a) * (shift t U a - star (shift t U a)))

/-- Full naive Dirac hopping part of `bareD t U m`. -/
noncomputable def diracOp (t : Site n) (U : Grid n) : Sheet n :=
  ∑ a : Axis, diracHopOp t U a

/-- Directional Wilson term of `1 - singleHop t U a`:
`wilsonHopOp t U a := 1 - (2 : ℂ)⁻¹ • (shift t U a + star (shift t U a))`. -/
noncomputable def wilsonHopOp (t : Site n) (U : Grid n) (a : Axis) : Sheet n :=
  (1 : Sheet n) - (2 : ℂ)⁻¹ • (shift t U a + star (shift t U a))

/-- Full explicit Wilson term of `bareD t U m`. -/
noncomputable def wilsonOp (t : Site n) (U : Grid n) : Sheet n :=
  ∑ a : Axis, wilsonHopOp t U a

theorem on_spin_smul (c : ℂ) (Y : Spike) : onSpin n (c • Y) = c • onSpin n Y := by
  unfold onSpin
  rw [ride_smul]
  congr 1
  funext _
  unfold wave
  exact Matrix.smul_kronecker c Y (1 : Mat)

theorem on_spin_sub (Y Z : Spike) : onSpin n (Y - Z) = onSpin n Y - onSpin n Z := by
  unfold onSpin
  rw [ride_sub]
  congr 1
  funext _
  dsimp only [Pi.sub_apply]
  unfold wave
  rw [sub_eq_add_neg, Matrix.add_kronecker, YM.QCD.Lat.kron_neg, ← sub_eq_add_neg]

theorem on_spin_neg (Y : Spike) : onSpin n (-Y) = -(onSpin n Y) := by
  have h := on_spin_smul (n := n) (-1 : ℂ) Y
  simpa using h

/-- Exact decomposition of `1 - singleHop t U a` into its Dirac-hopping and Wilson parts. -/
theorem one_sub_singleHop_eq (t : Site n) (U : Grid n) (a : Axis) :
    (1 : Sheet n) - singleHop t U a = diracHopOp t U a + wilsonHopOp t U a := by
  have hlo : onSpin n (lo a) = (2 : ℂ)⁻¹ • ((1 : Sheet n) - onSpin n (gamma a)) := by
    rw [lo, on_spin_smul, on_spin_sub, on_spin_one]
  have hhi : onSpin n (hi a) = (2 : ℂ)⁻¹ • ((1 : Sheet n) + onSpin n (gamma a)) := by
    rw [hi, on_spin_smul, ← on_spin_add, on_spin_one]
  unfold singleHop diracHopOp wilsonHopOp
  rw [hlo, hhi]
  simp only [smul_mul_assoc, sub_mul, add_mul, one_mul, mul_sub, smul_sub, smul_add]
  abel

/-- Exact decomposition of `bareD t U m` into mass, Dirac-hopping, and explicit Wilson terms. -/
theorem bareD_eq_mass_dirac_wilson (t : Site n) (U : Grid n) (m : ℝ) :
    bareD t U m = massOp m + diracOp t U + wilsonOp t U := by
  unfold bareD massOp diracOp wilsonOp
  simp_rw [one_sub_singleHop_eq, Finset.sum_add_distrib]
  abel

/-- Site-difference diagonal matrix `(siteDiffDiag α a)_{x,x} = α(x + step a) - α(x)`. -/
noncomputable def siteDiffDiag (α : Site n → ℝ) (a : Axis) : Sheet n :=
  siteDiag (fun x => α (x + step a) - α x)

/-- Site-sum diagonal matrix `(siteSumDiag α a)_{x,x} = α(x) + α(x + step a)`. -/
noncomputable def siteSumDiag (α : Site n → ℝ) (a : Axis) : Sheet n :=
  siteDiag (fun x => α x + α (x + step a))

theorem siteDiag_add (α β : Site n → ℝ) :
    siteDiag (fun x => α x + β x) = siteDiag α + siteDiag β := by
  unfold siteDiag
  rw [ride_add]
  congr 1
  funext x
  simp [Complex.ofReal_add, add_smul]

theorem siteDiag_sub (α β : Site n → ℝ) :
    siteDiag (fun x => α x - β x) = siteDiag α - siteDiag β := by
  unfold siteDiag
  rw [ride_sub]
  congr 1
  funext x
  simp [Complex.ofReal_sub, sub_smul]

theorem siteDiag_const (c : ℝ) : siteDiag (n := n) (fun _ => c) = (c : ℂ) • (1 : Sheet n) := by
  ext ⟨x, f₁⟩ ⟨y, f₂⟩
  by_cases hxy : x = y <;> simp [siteDiag, rides, Matrix.one_apply, hxy]

theorem shift_chirality (t : Site n) (U : Grid n) (a : Axis) :
    shift t U a * chirality n = chirality n * shift t U a :=
  (shift_spin g5 t U a).eq

theorem back_chirality (t : Site n) (U : Grid n) (a : Axis) :
    star (shift t U a) * chirality n = chirality n * star (shift t U a) :=
  (back_spin g5 t U a).eq

/-- Exact shift commutation: `shift t U a * siteDiag α = siteDiag (fun x => α (x + step a)) * shift t U a`. -/
theorem shift_mul_siteDiag (t : Site n) (U : Grid n) (a : Axis) (α : Site n → ℝ) :
    shift t U a * siteDiag α = siteDiag (fun x => α (x + step a)) * shift t U a := by
  unfold shift siteDiag
  rw [ride_mul, ride_mul]
  congr 1
  funext x
  simp only [YM.QCD.Lat.hop, Equiv.refl_apply, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- Exact backward-shift commutation:
`siteDiag α * star (shift t U a) = star (shift t U a) * siteDiag (fun x => α (x + step a))`. -/
theorem siteDiag_mul_shift_star (t : Site n) (U : Grid n) (a : Axis) (α : Site n → ℝ) :
    siteDiag α * star (shift t U a) =
      star (shift t U a) * siteDiag (fun x => α (x + step a)) := by
  rw [opp]
  unfold siteDiag
  rw [ride_mul, ride_mul]
  congr 1
  funext y
  simp only [Equiv.refl_apply, YM.QCD.Lat.back, sub_add_cancel, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one]

/-- Mass contribution to `{siteAxial α, bareD t U m}`:
`siteAxial α * massOp m + massOp m * siteAxial α = (2 * (m : ℂ)) • siteAxial α`. -/
theorem siteAxial_anticomm_massOp (α : Site n → ℝ) (m : ℝ) :
    siteAxial α * massOp m + massOp m * siteAxial α = (2 * (m : ℂ)) • siteAxial α := by
  unfold massOp
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, ← add_smul, two_mul]

/-- Dirac-hopping contribution to `{siteAxial α, bareD t U m}` along axis `a`:
depends purely on the forward site difference `α(x + step a) - α(x)`. -/
theorem siteAxial_anticomm_diracHopOp (t : Site n) (U : Grid n) (a : Axis) (α : Site n → ℝ) :
    siteAxial α * diracHopOp t U a + diracHopOp t U a * siteAxial α =
      (2 : ℂ)⁻¹ •
        (onSpin n (gamma a * g5) *
          (siteDiffDiag α a * shift t U a + star (shift t U a) * siteDiffDiag α a)) := by
  have hanti : chirality n * onSpin n (gamma a) = -(onSpin n (gamma a * g5)) := by
    unfold chirality
    rw [on_spin_mul, show g5 * gamma a = -(gamma a * g5) by rw [five, neg_neg], on_spin_neg]
  have hprod : onSpin n (gamma a) * chirality n = onSpin n (gamma a * g5) := by
    unfold chirality
    rw [on_spin_mul]
  have hleft :
      siteAxial α * (onSpin n (gamma a) * (shift t U a - star (shift t U a))) =
        -(onSpin n (gamma a * g5) *
          (siteDiag α * shift t U a - siteDiag α * star (shift t U a))) := by
    rw [siteAxial_eq_chirality_mul_siteDiag, Matrix.mul_assoc,
      ← Matrix.mul_assoc (siteDiag α) (onSpin n (gamma a)),
      (siteDiag_comm_onSpin α (gamma a)).eq, Matrix.mul_assoc (onSpin n (gamma a)),
      ← Matrix.mul_assoc (chirality n), hanti, Matrix.neg_mul, mul_sub]
  have hright :
      (onSpin n (gamma a) * (shift t U a - star (shift t U a))) * siteAxial α =
        onSpin n (gamma a * g5) *
          (shift t U a * siteDiag α - star (shift t U a) * siteDiag α) := by
    rw [siteAxial_eq_chirality_mul_siteDiag, ← Matrix.mul_assoc,
      Matrix.mul_assoc (onSpin n (gamma a)),
      sub_mul, shift_chirality, back_chirality, ← mul_sub,
      ← Matrix.mul_assoc (onSpin n (gamma a)), hprod, Matrix.mul_assoc, sub_mul]
  have hdiff1 :
      shift t U a * siteDiag α - siteDiag α * shift t U a =
        siteDiffDiag α a * shift t U a := by
    rw [shift_mul_siteDiag, ← sub_mul, ← siteDiag_sub]; rfl
  have hdiff2 :
      siteDiag α * star (shift t U a) - star (shift t U a) * siteDiag α =
        star (shift t U a) * siteDiffDiag α a := by
    rw [siteDiag_mul_shift_star, ← mul_sub, ← siteDiag_sub]; rfl
  unfold diracHopOp
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hleft, hright]
  congr 1
  rw [← hdiff1, ← hdiff2]
  simp only [mul_add, mul_sub, neg_sub]
  abel

/-- For constant `α ≡ c`, the naive Dirac hopping anticommutator vanishes identically. -/
theorem siteAxial_anticomm_diracOp_const (t : Site n) (U : Grid n) (c : ℝ) :
    siteAxial (fun _ => c) * diracOp t U + diracOp t U * siteAxial (fun _ => c) = 0 := by
  unfold diracOp
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [siteAxial_anticomm_diracHopOp]
  have h0 : siteDiffDiag (n := n) (fun _ => c) a = 0 := by
    unfold siteDiffDiag siteDiag
    ext ⟨x, f₁⟩ ⟨y, f₂⟩
    simp [rides]
  rw [h0, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_zero, smul_zero]

/-- Explicit Wilson contribution to `{siteAxial α, bareD t U m}` along axis `a`:
`chirality n * (2 • siteDiag α - (1/2) • (siteSumDiag α a * shift t U a + star (shift t U a) * siteSumDiag α a))`. -/
theorem siteAxial_anticomm_wilsonHopOp (t : Site n) (U : Grid n) (a : Axis) (α : Site n → ℝ) :
    siteAxial α * wilsonHopOp t U a + wilsonHopOp t U a * siteAxial α =
      chirality n *
        ((2 : ℂ) • siteDiag α -
          (2 : ℂ)⁻¹ • (siteSumDiag α a * shift t U a + star (shift t U a) * siteSumDiag α a)) := by
  have hsum1 :
      siteDiag α * shift t U a + shift t U a * siteDiag α =
        siteSumDiag α a * shift t U a := by
    rw [shift_mul_siteDiag, ← add_mul, ← siteDiag_add]; rfl
  have hsum2 :
      siteDiag α * star (shift t U a) + star (shift t U a) * siteDiag α =
        star (shift t U a) * siteSumDiag α a := by
    rw [siteDiag_mul_shift_star, ← mul_add, ← siteDiag_add]
    unfold siteSumDiag
    congr 2; funext x; exact add_comm (α (x + step a)) (α x)
  have hshift_comm : (shift t U a + star (shift t U a)) * chirality n =
      chirality n * (shift t U a + star (shift t U a)) := by
    rw [add_mul, mul_add, shift_chirality, back_chirality]
  unfold wilsonHopOp
  rw [siteAxial_eq_chirality_mul_siteDiag]
  have hL :
      chirality n * siteDiag α * (1 - (2 : ℂ)⁻¹ • (shift t U a + star (shift t U a))) =
        chirality n * (siteDiag α - (2 : ℂ)⁻¹ • (siteDiag α * shift t U a + siteDiag α * star (shift t U a))) := by
    rw [Matrix.mul_assoc, mul_sub, mul_one, mul_smul_comm, mul_add]
  have hR :
      (1 - (2 : ℂ)⁻¹ • (shift t U a + star (shift t U a))) * (chirality n * siteDiag α) =
        chirality n * (siteDiag α - (2 : ℂ)⁻¹ • (shift t U a * siteDiag α + star (shift t U a) * siteDiag α)) := by
    rw [sub_mul, one_mul, smul_mul_assoc, ← Matrix.mul_assoc, hshift_comm, Matrix.mul_assoc,
      add_mul, ← mul_smul_comm, ← mul_sub]
  rw [hL, hR, ← mul_add]
  congr 1
  rw [← hsum1, ← hsum2]
  simp only [smul_add, two_smul]
  abel

/-- For constant `α ≡ c`, the Wilson anticommutator simplifies to
`(2 * (c : ℂ)) • (chirality n * wilsonOp t U)`. -/
theorem siteAxial_anticomm_wilsonOp_const (t : Site n) (U : Grid n) (c : ℝ) :
    siteAxial (fun _ => c) * wilsonOp t U + wilsonOp t U * siteAxial (fun _ => c) =
      (2 * (c : ℂ)) • (chirality n * wilsonOp t U) := by
  have hcomm : wilsonOp t U * chirality n = chirality n * wilsonOp t U := by
    unfold wilsonOp wilsonHopOp
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      shift_chirality, back_chirality]
  rw [siteAxial_eq_chirality_mul_siteDiag, siteDiag_const, mul_smul_comm, mul_one,
    smul_mul_assoc, mul_smul_comm, hcomm, ← add_smul, two_mul]

/-- Explicit nonvanishing of the Wilson anticommutator for constant `α ≡ c ≠ 0` on any lattice
with `2 ≤ n.val` (regardless of the gauge configuration `U : Grid n`). -/
theorem siteAxial_anticomm_wilsonOp_const_ne_zero (hn : 2 ≤ n.val) (t : Site n) (U : Grid n)
    {c : ℝ} (hc : c ≠ 0) :
    siteAxial (fun _ => c) * wilsonOp t U + wilsonOp t U * siteAxial (fun _ => c) ≠ 0 := by
  rw [siteAxial_anticomm_wilsonOp_const]
  intro hzero
  let r₀ : Row n := (0, ((0, 0), 0))
  have hentry := congrFun (congrFun hzero r₀) r₀
  simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hentry
  have hstep_ne : ∀ a : Axis, (step a : Site n) ≠ 0 := fun a h => by
    have h0 := congrFun h a
    simp only [Pi.zero_apply, YM.Lattice.step_apply, if_true] at h0
    haveI : Fact (1 < n.val) := ⟨by omega⟩
    exact one_ne_zero h0
  have hdiag : (chirality n * wilsonOp t U) r₀ r₀ = 4 := by
    have hch : chirality n * wilsonOp t U =
        ∑ a : Axis, chirality n * wilsonHopOp t U a := by
      unfold wilsonOp; rw [Matrix.mul_sum]
    rw [hch, Matrix.sum_apply]
    have hterm : ∀ a : Axis, (chirality n * wilsonHopOp t U a) r₀ r₀ = 1 := fun a => by
      have h1 : chirality n * wilsonHopOp t U a =
          chirality n - (2 : ℂ)⁻¹ • (chirality n * shift t U a + chirality n * star (shift t U a)) := by
        unfold wilsonHopOp; rw [mul_sub, mul_one, mul_smul_comm, mul_add]
      rw [h1, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have hc0 : chirality n r₀ r₀ = 1 := by
        unfold chirality onSpin
        simp [r₀, rides, wave, g5, YM.QCD.Lat.sz, Matrix.kroneckerMap_apply]
      have hs1 : (chirality n * shift t U a) r₀ r₀ = 0 := by
        unfold chirality onSpin shift
        rw [ride_mul]
        simp [r₀, rides, YM.QCD.Lat.hop, hstep_ne a]
      have hs2 : (chirality n * star (shift t U a)) r₀ r₀ = 0 := by
        rw [opp]
        unfold chirality onSpin
        rw [ride_mul]
        simp [r₀, rides, YM.QCD.Lat.back, hstep_ne a]
      rw [hc0, hs1, hs2]
      ring
    simp [hterm]
  rw [hdiag] at hentry
  have h8 : (2 * (c : ℂ)) * 4 ≠ 0 := by
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc') (by norm_num)
  exact h8 hentry

/-- Complete operator-level anticommutator decomposition of `bareD t U m`:
mass + Dirac-hopping + explicit Wilson. -/
theorem siteAxial_anticomm_bareD (t : Site n) (U : Grid n) (m : ℝ) (α : Site n → ℝ) :
    siteAxial α * bareD t U m + bareD t U m * siteAxial α =
      (siteAxial α * massOp m + massOp m * siteAxial α) +
      (siteAxial α * diracOp t U + diracOp t U * siteAxial α) +
      (siteAxial α * wilsonOp t U + wilsonOp t U * siteAxial α) := by
  rw [bareD_eq_mass_dirac_wilson]
  simp only [mul_add, add_mul]
  abel

end BareDDecomposition

/-! ## 4. Explicit Grassmann bilinears and fixed-gauge-configuration identities -/

section FixedGaugeIdentities

variable {n : Side} {F : ℕ}

/-- Local pseudoscalar bilinear for flavor `f₀` at site `x` in the upstream `psi * bar` order:
`∑ p p' h, g5 p p' • (psi ((x, (p', h)), f₀) * bar ((x, (p, h)), f₀))`. -/
noncomputable def pseudoBilinear (f₀ : Flavor F) (x : Site n) : Fields n F :=
  ∑ p : Pinor, ∑ p' : Pinor, ∑ h : Hue,
    g5 p p' • (psi ((x, (p', h)), f₀) * bar ((x, (p, h)), f₀))

/-- Link axial-current bilinear for flavor `f₀` on the link `(x, a)` in the upstream `psi * bar`
order:
`(1/2) • ∑ p p' h h', (gamma a * g5) p p' • (thread h h' • psi(x+a) bar(x) + (thread*) h h' • psi(x) bar(x+a))`. -/
noncomputable def axialCurrentBilinear (t : Site n) (U : Grid n) (f₀ : Flavor F)
    (a : Axis) (x : Site n) : Fields n F :=
  (2 : ℂ)⁻¹ •
    ∑ p : Pinor, ∑ p' : Pinor, ∑ h : Hue, ∑ h' : Hue,
      (gamma a * g5) p p' •
        (thread t U a x h h' • (psi ((x + step a, (p', h')), f₀) * bar ((x, (p, h)), f₀)) +
          (star (thread t U a x)) h h' • (psi ((x, (p', h')), f₀) * bar ((x + step a, (p, h)), f₀)))

/-- Symmetric link bilinear entering the explicit Wilson axial term on link `(x, a)`. -/
noncomputable def wilsonLinkBilinear (t : Site n) (U : Grid n) (f₀ : Flavor F)
    (a : Axis) (x : Site n) : Fields n F :=
  ∑ p : Pinor, ∑ p' : Pinor, ∑ h : Hue, ∑ h' : Hue,
    g5 p p' •
      (thread t U a x h h' • (psi ((x + step a, (p', h')), f₀) * bar ((x, (p, h)), f₀)) +
        (star (thread t U a x)) h h' • (psi ((x, (p', h')), f₀) * bar ((x + step a, (p, h)), f₀)))

/-- Explicit site-localized Wilson axial bilinear at site `x` for flavor `f₀`. -/
noncomputable def wilsonSiteBilinear (t : Site n) (U : Grid n) (f₀ : Flavor F)
    (x : Site n) : Fields n F :=
  (8 : ℂ) • pseudoBilinear f₀ x -
    (2 : ℂ)⁻¹ • ∑ a : Axis, (wilsonLinkBilinear t U f₀ a x + wilsonLinkBilinear t U f₀ a (x - step a))

/-- Master expansion lemma: `form (flavorEmbed f₀ (rides e W))` sums directly over sites and fibers. -/
theorem form_flavorEmbed_rides (f₀ : Flavor F) (e : Equiv.Perm (Site n))
    (W : Site n → Bundle) :
    form (flavorEmbed f₀ (rides e W)) =
      ∑ x : Site n, ∑ p : Pinor, ∑ p' : Pinor, ∑ h : Hue, ∑ h' : Hue,
        W x (p, h) (p', h') • (psi ((e x, (p', h')), f₀) * bar ((x, (p, h)), f₀)) := by
  unfold form flavorEmbed
  rw [Fintype.sum_prod_type]
  have h1 :
      (∑ r₁ : Row n, ∑ f : Flavor F, ∑ m₂ : Modes n F,
        Matrix.blockDiagonal (fun f : Flavor F => if f = f₀ then rides e W else 0) (r₁, f) m₂ •
          (psi m₂ * bar (r₁, f))) =
      ∑ r₁ : Row n, ∑ r₂ : Row n,
        rides e W r₁ r₂ • (psi (r₂, f₀) * bar (r₁, f₀)) := by
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_eq_single f₀]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Finset.sum_eq_single f₀]
      · simp [Matrix.blockDiagonal_apply]
      · intro f' _ hf'; simp [Matrix.blockDiagonal_apply, Ne.symm hf']
      · simp
    · intro f _ hf
      refine Finset.sum_eq_zero fun ⟨r₂, f'⟩ _ => ?_
      by_cases hff : f = f'
      · subst hff; simp [Matrix.blockDiagonal_apply, hf]
      · simp [Matrix.blockDiagonal_apply, hff]
    · simp
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  have hy_collapse :
      (∑ p : Pinor, ∑ h : Hue, ∑ r₂ : Row n,
        rides e W (x, p, h) r₂ • (psi (r₂, f₀) * bar ((x, p, h), f₀))) =
      ∑ p : Pinor, ∑ h : Hue, ∑ p' : Pinor, ∑ h' : Hue,
        W x (p, h) (p', h') • (psi ((e x, p', h'), f₀) * bar ((x, p, h), f₀)) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (e x)]
    · rw [Fintype.sum_prod_type]
      simp [rides]
    · intro y _ hy
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun h' _ => ?_
      simp [rides, Ne.symm hy]
    · simp
  rw [hy_collapse]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

/-- Mass bilinear form:
`form (flavorEmbed f₀ {siteAxial α, massOp m}) = (2 * m) • ∑ x, α(x) • pseudoBilinear f₀ x`. -/
theorem form_mass_anticomm (f₀ : Flavor F) (m : ℝ) (α : Site n → ℝ) :
    form (flavorEmbed f₀ (siteAxial α * massOp m + massOp m * siteAxial α)) =
      (2 * (m : ℂ)) • ∑ x : Site n, (α x : ℂ) • pseudoBilinear f₀ x := by
  rw [siteAxial_anticomm_massOp, flavorEmbed_smul, form_smul, siteAxial_eq_rides,
    form_flavorEmbed_rides]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold pseudoBilinear
  simp only [Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, wave, Matrix.kroneckerMap_apply,
    Matrix.one_apply, smul_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ =>
    Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single h]
  · simp
  · intro h' _ hh'; simp [Ne.symm hh']
  · simp

/-- Dirac-hopping bilinear form in forward-difference form:
`∑ a, ∑ x, (α(x + step a) - α(x)) • axialCurrentBilinear t U f₀ a x`. -/
theorem form_dirac_anticomm (t : Site n) (U : Grid n) (f₀ : Flavor F) (α : Site n → ℝ) :
    form (flavorEmbed f₀ (siteAxial α * diracOp t U + diracOp t U * siteAxial α)) =
      ∑ a : Axis, ∑ x : Site n,
        ((α (x + step a) - α x : ℝ) : ℂ) • axialCurrentBilinear t U f₀ a x := by
  have hsum_op :
      siteAxial α * diracOp t U + diracOp t U * siteAxial α =
        ∑ a : Axis, (siteAxial α * diracHopOp t U a + diracHopOp t U a * siteAxial α) := by
    unfold diracOp; rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  have hFE_sum : ∀ (g : Axis → Sheet n),
      form (flavorEmbed f₀ (∑ a : Axis, g a)) = ∑ a : Axis, form (flavorEmbed f₀ (g a)) := by
    intro g
    have : flavorEmbed f₀ (∑ a : Axis, g a) = ∑ a : Axis, flavorEmbed f₀ (g a) := by
      unfold flavorEmbed
      ext ⟨r₁, f₁⟩ ⟨r₂, f₂⟩
      simp only [Matrix.blockDiagonal_apply, Matrix.sum_apply]
      split_ifs <;> simp [Matrix.sum_apply]
    rw [this, form_sum]
  rw [hsum_op, hFE_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [siteAxial_anticomm_diracHopOp, flavorEmbed_smul, form_smul, mul_add, flavorEmbed_add,
    form_add]
  have h1_mat :
      onSpin n (gamma a * g5) * (siteDiffDiag α a * shift t U a) =
        rides (forward a) (fun x =>
          ((α (x + step a) - α x : ℝ) : ℂ) • (wave (gamma a * g5) * touch (thread t U a x))) := by
    unfold onSpin siteDiffDiag siteDiag shift
    rw [ride_mul, ride_mul]
    congr 1
    funext x
    simp only [Equiv.refl_apply, smul_mul_assoc, mul_smul_comm, one_mul]
  have h2_mat :
      onSpin n (gamma a * g5) * (star (shift t U a) * siteDiffDiag α a) =
        rides (forward a).symm (fun y =>
          ((α y - α (y - step a) : ℝ) : ℂ) •
            (wave (gamma a * g5) * touch (star (thread t U a (y - step a))))) := by
    rw [opp]
    unfold onSpin siteDiffDiag siteDiag
    rw [ride_mul, ride_mul]
    congr 1
    funext y
    simp only [Equiv.refl_apply, YM.QCD.Lat.back, sub_add_cancel, mul_smul_comm, mul_one]
  rw [h1_mat, h2_mat, form_flavorEmbed_rides, form_flavorEmbed_rides]
  have h2_reindex :
      (∑ y : Site n, ∑ p : Pinor, ∑ p' : Pinor, ∑ h : Hue, ∑ h' : Hue,
        (((α y - α (y - step a) : ℝ) : ℂ) •
          (wave (gamma a * g5) * touch (star (thread t U a (y - step a))))) (p, h) (p', h') •
          (psi (((forward a).symm y, p', h'), f₀) * bar ((y, p, h), f₀))) =
      ∑ x : Site n, ∑ p : Pinor, ∑ p' : Pinor, ∑ h : Hue, ∑ h' : Hue,
        (((α (x + step a) - α x : ℝ) : ℂ) •
          (wave (gamma a * g5) * touch (star (thread t U a x)))) (p, h) (p', h') •
          (psi ((x, p', h'), f₀) * bar ((x + step a, p, h), f₀)) := by
    rw [← Equiv.sum_comp (forward a)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [YM.QCD.Lat.hop, YM.QCD.Lat.back, add_sub_cancel_right]
  rw [h2_reindex, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold axialCurrentBilinear
  simp only [← Finset.sum_add_distrib, Finset.smul_sum, YM.QCD.Lat.hop, YM.QCD.Lat.lace,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, smul_add, smul_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  congr 1 <;> congr 1 <;> ring

/-- Discrete summation-by-parts rewriting of the Dirac-hopping bilinear form as the negative
site-weighted backward divergence of `axialCurrentBilinear`:
`form (flavorEmbed f₀ {siteAxial α, diracOp t U}) = - ∑ x, α(x) • ∑ a, (J_a(x) - J_a(x - step a))`. -/
theorem form_dirac_anticomm_divergence (t : Site n) (U : Grid n) (f₀ : Flavor F)
    (α : Site n → ℝ) :
    form (flavorEmbed f₀ (siteAxial α * diracOp t U + diracOp t U * siteAxial α)) =
      -(∑ x : Site n, (α x : ℂ) •
        ∑ a : Axis,
          (axialCurrentBilinear t U f₀ a x - axialCurrentBilinear t U f₀ a (x - step a))) := by
  rw [form_dirac_anticomm]
  have haxis (a : Axis) :
      (∑ x : Site n, ((α (x + step a) - α x : ℝ) : ℂ) • axialCurrentBilinear t U f₀ a x) =
        -(∑ x : Site n, (α x : ℂ) •
          (axialCurrentBilinear t U f₀ a x - axialCurrentBilinear t U f₀ a (x - step a))) := by
    have hshift :
        (∑ x : Site n, (α (x + step a) : ℂ) • axialCurrentBilinear t U f₀ a x) =
          ∑ y : Site n, (α y : ℂ) • axialCurrentBilinear t U f₀ a (y - step a) := by
      symm
      rw [← Equiv.sum_comp (forward a)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [YM.QCD.Lat.hop, add_sub_cancel_right]
    simp only [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, smul_sub, neg_sub]
    rw [hshift]
  simp_rw [haxis]
  rw [Finset.sum_neg_distrib]
  refine congrArg Neg.neg ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum]

/-- Explicit Wilson bilinear form in symmetric link-average presentation. -/
theorem form_wilson_anticomm (t : Site n) (U : Grid n) (f₀ : Flavor F) (α : Site n → ℝ) :
    form (flavorEmbed f₀ (siteAxial α * wilsonOp t U + wilsonOp t U * siteAxial α)) =
      ∑ a : Axis, ∑ x : Site n,
        ((2 * (α x : ℂ)) • pseudoBilinear f₀ x -
          ((2 : ℂ)⁻¹ * ((α x : ℂ) + (α (x + step a) : ℂ))) • wilsonLinkBilinear t U f₀ a x) := by
  have hsum_op :
      siteAxial α * wilsonOp t U + wilsonOp t U * siteAxial α =
        ∑ a : Axis, (siteAxial α * wilsonHopOp t U a + wilsonHopOp t U a * siteAxial α) := by
    unfold wilsonOp; rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  have hFE_sum : ∀ (g : Axis → Sheet n),
      form (flavorEmbed f₀ (∑ a : Axis, g a)) = ∑ a : Axis, form (flavorEmbed f₀ (g a)) := by
    intro g
    have : flavorEmbed f₀ (∑ a : Axis, g a) = ∑ a : Axis, flavorEmbed f₀ (g a) := by
      unfold flavorEmbed
      ext ⟨r₁, f₁⟩ ⟨r₂, f₂⟩
      simp only [Matrix.blockDiagonal_apply, Matrix.sum_apply]
      split_ifs <;> simp [Matrix.sum_apply]
    rw [this, form_sum]
  rw [hsum_op, hFE_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [siteAxial_anticomm_wilsonHopOp, mul_sub, mul_smul_comm, mul_smul_comm, mul_add]
  have hsub_fe : ∀ S T : Sheet n,
      form (flavorEmbed f₀ (S - T)) = form (flavorEmbed f₀ S) - form (flavorEmbed f₀ T) := by
    intro S T
    have : flavorEmbed f₀ (S - T) = flavorEmbed f₀ S - flavorEmbed f₀ T := by
      rw [sub_eq_add_neg, flavorEmbed_add, ← neg_one_smul ℂ T, flavorEmbed_smul, neg_one_smul,
        ← sub_eq_add_neg]
    rw [this, form_sub]
  rw [hsub_fe, flavorEmbed_smul, form_smul, flavorEmbed_smul, form_smul, flavorEmbed_add, form_add]
  have h0_mat :
      chirality n * siteDiag α = rides (Equiv.refl (Site n)) (fun x => (α x : ℂ) • wave g5) := by
    rw [← siteAxial_eq_chirality_mul_siteDiag, siteAxial_eq_rides]
  have h1_mat :
      chirality n * (siteSumDiag α a * shift t U a) =
        rides (forward a) (fun x =>
          ((α x + α (x + step a) : ℝ) : ℂ) • (wave g5 * touch (thread t U a x))) := by
    unfold chirality onSpin siteSumDiag siteDiag shift
    rw [ride_mul, ride_mul]
    congr 1
    funext x
    simp only [Equiv.refl_apply, smul_mul_assoc, mul_smul_comm, one_mul]
  have h2_mat :
      chirality n * (star (shift t U a) * siteSumDiag α a) =
        rides (forward a).symm (fun y =>
          ((α (y - step a) + α y : ℝ) : ℂ) •
            (wave g5 * touch (star (thread t U a (y - step a))))) := by
    rw [opp]
    unfold chirality onSpin siteSumDiag siteDiag
    rw [ride_mul, ride_mul]
    congr 1
    funext y
    simp only [Equiv.refl_apply, YM.QCD.Lat.back, sub_add_cancel, mul_smul_comm, mul_one]
  rw [h0_mat, h1_mat, h2_mat, form_flavorEmbed_rides, form_flavorEmbed_rides, form_flavorEmbed_rides]
  have h0_eq :
      (∑ x : Site n, ∑ p : Pinor, ∑ p' : Pinor, ∑ h : Hue, ∑ h' : Hue,
        ((α x : ℂ) • wave g5) (p, h) (p', h') •
          (psi ((Equiv.refl (Site n) x, p', h'), f₀) * bar ((x, p, h), f₀))) =
      ∑ x : Site n, (α x : ℂ) • pseudoBilinear f₀ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold pseudoBilinear
    simp only [Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, wave, Matrix.kroneckerMap_apply,
      Matrix.one_apply, smul_smul, Equiv.refl_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ =>
      Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single h]
    · simp
    · intro h' _ hh'; simp [Ne.symm hh']
    · simp
  have h2_reindex :
      (∑ y : Site n, ∑ p : Pinor, ∑ p' : Pinor, ∑ h : Hue, ∑ h' : Hue,
        (((α (y - step a) + α y : ℝ) : ℂ) •
          (wave g5 * touch (star (thread t U a (y - step a))))) (p, h) (p', h') •
          (psi (((forward a).symm y, p', h'), f₀) * bar ((y, p, h), f₀))) =
      ∑ x : Site n, ∑ p : Pinor, ∑ p' : Pinor, ∑ h : Hue, ∑ h' : Hue,
        (((α x + α (x + step a) : ℝ) : ℂ) •
          (wave g5 * touch (star (thread t U a x)))) (p, h) (p', h') •
          (psi ((x, p', h'), f₀) * bar ((x + step a, p, h), f₀)) := by
    rw [← Equiv.sum_comp (forward a)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [YM.QCD.Lat.hop, YM.QCD.Lat.back, add_sub_cancel_right]
  rw [h0_eq, h2_reindex, ← Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul]
  congr 1
  unfold wilsonLinkBilinear
  simp only [← Finset.sum_add_distrib, Finset.smul_sum, YM.QCD.Lat.hop]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  simp only [YM.QCD.Lat.lace, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, smul_add,
    smul_smul, Complex.ofReal_add]
  congr 1 <;> congr 1 <;> ring

/-- Site-factored form of the explicit Wilson axial bilinear:
`form (flavorEmbed f₀ {siteAxial α, wilsonOp t U}) = ∑ x, α(x) • wilsonSiteBilinear t U f₀ x`. -/
theorem form_wilson_anticomm_site (t : Site n) (U : Grid n) (f₀ : Flavor F) (α : Site n → ℝ) :
    form (flavorEmbed f₀ (siteAxial α * wilsonOp t U + wilsonOp t U * siteAxial α)) =
      ∑ x : Site n, (α x : ℂ) • wilsonSiteBilinear t U f₀ x := by
  rw [form_wilson_anticomm]
  have hpart1 :
      (∑ _a : Axis, ∑ x : Site n, (2 * (α x : ℂ)) • pseudoBilinear f₀ x) =
        ∑ x : Site n, (α x : ℂ) • ((8 : ℂ) • pseudoBilinear f₀ x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ 4,
      smul_smul, smul_smul]
    congr 1; norm_num; ring
  have hpart2 :
      (∑ a : Axis, ∑ x : Site n,
        ((2 : ℂ)⁻¹ * ((α x : ℂ) + (α (x + step a) : ℂ))) • wilsonLinkBilinear t U f₀ a x) =
        ∑ x : Site n, (α x : ℂ) • ((2 : ℂ)⁻¹ • ∑ a : Axis,
          (wilsonLinkBilinear t U f₀ a x + wilsonLinkBilinear t U f₀ a (x - step a))) := by
    have haxis (a : Axis) :
        (∑ x : Site n, ((2 : ℂ)⁻¹ * ((α x : ℂ) + (α (x + step a) : ℂ))) •
          wilsonLinkBilinear t U f₀ a x) =
          ∑ x : Site n, ((2 : ℂ)⁻¹ * (α x : ℂ)) •
            (wilsonLinkBilinear t U f₀ a x + wilsonLinkBilinear t U f₀ a (x - step a)) := by
      have hshift :
          (∑ x : Site n, ((2 : ℂ)⁻¹ * (α (x + step a) : ℂ)) • wilsonLinkBilinear t U f₀ a x) =
            ∑ y : Site n, ((2 : ℂ)⁻¹ * (α y : ℂ)) • wilsonLinkBilinear t U f₀ a (y - step a) := by
        symm
        rw [← Equiv.sum_comp (forward a)]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [YM.QCD.Lat.hop, add_sub_cancel_right]
      simp only [mul_add, add_smul, smul_add, Finset.sum_add_distrib]
      rw [hshift]
    simp_rw [haxis]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; ring
  simp only [Finset.sum_sub_distrib]
  rw [hpart1, hpart2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold wilsonSiteBilinear
  rw [smul_sub]

/-- Exact finite-parameter single-flavor local axial identity at a fixed gauge configuration `U`:
holds for every `R : Regulator n F`, `U : Grid n`, `f₀ : Flavor F`, `α : Site n → ℝ`, `z : ℂ`,
and arbitrary `x : Fields n F` (no hypothesis on `R.β`, `R.m`, `R.Z`, or parity of `x`). -/
theorem ber_axial_finite (R : Regulator n F) (U : Grid n) (f₀ : Flavor F)
    (α : Site n → ℝ) (z : ℂ) (x : Fields n F) :
    ber (Modes n F)
      (gauss (axialExp f₀ α z * R.D U * axialExp f₀ α z) *
        adapter (axialExp f₀ α z) (axialExp f₀ α z) x) =
      ber (Modes n F) (gauss (R.D U) * x) := by
  have hmap :
      adapter (axialExp f₀ α z) (axialExp f₀ α z) (gauss (R.D U) * x) =
        gauss (axialExp f₀ α z * R.D U * axialExp f₀ α z) *
          adapter (axialExp f₀ α z) (axialExp f₀ α z) x := by
    rw [map_mul, gauss_map, axialExp_transpose, Matrix.mul_assoc]
  rw [← hmap, ber_axial_jacobian]

/-- Equivalent factored form of `ber_axial_finite` relative to the original Gaussian weight
`gauss (R.D U)`. -/
theorem ber_axial_finite_factored (R : Regulator n F) (U : Grid n) (f₀ : Flavor F)
    (α : Site n → ℝ) (z : ℂ) (x : Fields n F) :
    ber (Modes n F)
      (gauss (R.D U) *
        (gauss (axialExp f₀ α z * R.D U * axialExp f₀ α z - R.D U) *
          adapter (axialExp f₀ α z) (axialExp f₀ α z) x)) =
      ber (Modes n F) (gauss (R.D U) * x) := by
  rw [← mul_assoc, ← gauss_add, add_sub_cancel, ber_axial_finite]

/-- Exact infinitesimal single-flavor local axial identity at fixed gauge configuration `U`
(derived via `general_axial_ibp_identity` using `YM.QCD.Grass.integration`, `YM.QCD.Grass.answer`,
and `(axialGen f₀ α).trace = 0`). -/
theorem ber_axial_infinitesimal (R : Regulator n F) (U : Grid n) (f₀ : Flavor F)
    (α : Site n → ℝ) (x : Fields n F) :
    ber (Modes n F) (gauss (R.D U) * (form (axialGen f₀ α * R.D U + R.D U * axialGen f₀ α) * x)) +
      ber (Modes n F) (gauss (R.D U) * deltaOp (axialGen f₀ α) x) = 0 := by
  have h := general_axial_ibp_identity (axialGen f₀ α) (R.D U) x
  rw [axialGen_trace, mul_zero, zero_mul] at h
  exact h

/-- Explicit four-term decomposition of the fixed-gauge-configuration single-flavor local axial
identity, separating the mass term, the discrete axial-current divergence, the explicit Wilson
term, and the insertion variation `deltaOp (axialGen f₀ α) x` (with zero Jacobian contribution). -/
theorem ber_axial_infinitesimal_decomposed (R : Regulator n F) (U : Grid n) (f₀ : Flavor F)
    (α : Site n → ℝ) (x : Fields n F) :
    ber (Modes n F)
        (gauss (R.D U) *
          (((2 * (R.m f₀ : ℂ)) • ∑ s : Site n, (α s : ℂ) • pseudoBilinear f₀ s) * x)) -
      ber (Modes n F)
        (gauss (R.D U) *
          ((∑ s : Site n, (α s : ℂ) •
            ∑ a : Axis,
              (axialCurrentBilinear R.t U f₀ a s -
                axialCurrentBilinear R.t U f₀ a (s - step a))) * x)) +
      ber (Modes n F)
        (gauss (R.D U) *
          ((∑ s : Site n, (α s : ℂ) • wilsonSiteBilinear R.t U f₀ s) * x)) +
      ber (Modes n F) (gauss (R.D U) * deltaOp (axialGen f₀ α) x) = 0 := by
  have h := ber_axial_infinitesimal R U f₀ α x
  rw [axialGen_anticomm_D, siteAxial_anticomm_bareD, flavorEmbed_add, flavorEmbed_add,
    form_add, form_add, form_mass_anticomm, form_dirac_anticomm_divergence,
    form_wilson_anticomm_site] at h
  simp only [add_mul, neg_mul, mul_add, mul_neg, map_add, map_neg] at h
  linear_combination h

/-- Divergence form of the fixed-gauge-configuration single-flavor local axial identity:
`⟨(∇*·J)(α) x⟩_U = ⟨mass(α) x⟩_U + ⟨wilson(α) x⟩_U + ⟨(δ_α x)⟩_U`. -/
theorem ber_axial_divergence_identity (R : Regulator n F) (U : Grid n) (f₀ : Flavor F)
    (α : Site n → ℝ) (x : Fields n F) :
    ber (Modes n F)
        (gauss (R.D U) *
          ((∑ s : Site n, (α s : ℂ) •
            ∑ a : Axis,
              (axialCurrentBilinear R.t U f₀ a s -
                axialCurrentBilinear R.t U f₀ a (s - step a))) * x)) =
      ber (Modes n F)
        (gauss (R.D U) *
          (((2 * (R.m f₀ : ℂ)) • ∑ s : Site n, (α s : ℂ) • pseudoBilinear f₀ s) * x)) +
      ber (Modes n F)
        (gauss (R.D U) *
          ((∑ s : Site n, (α s : ℂ) • wilsonSiteBilinear R.t U f₀ s) * x)) +
      ber (Modes n F) (gauss (R.D U) * deltaOp (axialGen f₀ α) x) := by
  linear_combination -(ber_axial_infinitesimal_decomposed R U f₀ α x)

/-- Pointwise single-site indicator function `δ_{x₀}(s) = if s = x₀ then 1 else 0`. -/
def siteIndicator (x₀ : Site n) : Site n → ℝ := fun s => if s = x₀ then 1 else 0

/-- Single-site local axial Ward identity at site `x₀ : Site n` and fixed gauge configuration `U`. -/
theorem ber_axial_site_identity (R : Regulator n F) (U : Grid n) (f₀ : Flavor F)
    (x₀ : Site n) (x : Fields n F) :
    ber (Modes n F)
        (gauss (R.D U) *
          ((∑ a : Axis,
            (axialCurrentBilinear R.t U f₀ a x₀ -
              axialCurrentBilinear R.t U f₀ a (x₀ - step a))) * x)) =
      (2 * (R.m f₀ : ℂ)) *
        ber (Modes n F) (gauss (R.D U) * (pseudoBilinear f₀ x₀ * x)) +
      ber (Modes n F) (gauss (R.D U) * (wilsonSiteBilinear R.t U f₀ x₀ * x)) +
      ber (Modes n F) (gauss (R.D U) * deltaOp (axialGen f₀ (siteIndicator x₀)) x) := by
  have h := ber_axial_divergence_identity R U f₀ (siteIndicator x₀) x
  have hsum_ind : ∀ (g : Site n → Fields n F),
      (∑ s : Site n, (siteIndicator x₀ s : ℂ) • g s) = g x₀ := fun g => by
    rw [Finset.sum_eq_single x₀]
    · simp [siteIndicator]
    · intro s _ hs; simp [siteIndicator, hs]
    · simp
  rw [hsum_ind, hsum_ind, hsum_ind, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul] at h
  exact h

end FixedGaugeIdentities

/-! ## 5. Integrated identities for `Regulator.raw` (and `Regulator.average`) -/

section RegulatorRawIdentities

variable {n : Side} {F : ℕ}

/-- Continuity of `U ↦ thread t U a x h h'`. -/
theorem continuous_thread_entry (t : Site n) (a : Axis) (x : Site n) (h h' : Hue) :
    Continuous fun U : Grid n => thread t U a x h h' := by
  unfold thread
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact continuous_const.mul ((continuous_apply h').comp ((continuous_apply h).comp
    (YM.QCD.Lat.colour_cont.comp (continuous_apply (x, a)))))

/-- Continuity of `U ↦ (star (thread t U a x)) h h'`. -/
theorem continuous_star_thread_entry (t : Site n) (a : Axis) (x : Site n) (h h' : Hue) :
    Continuous fun U : Grid n => (star (thread t U a x)) h h' := by
  have hstar : ∀ U : Grid n, (star (thread t U a x)) h h' = star (thread t U a x h' h) :=
    fun _ => rfl
  simp_rw [hstar]
  exact continuous_star.comp (continuous_thread_entry t a x h' h)

theorem continuous_smul_fields {f : Grid n → ℂ} {g : Grid n → Fields n F}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun U : Grid n => f U • g U :=
  hf.smul hg

theorem continuous_const_smul_fields (c : ℂ) {g : Grid n → Fields n F} (hg : Continuous g) :
    Continuous fun U : Grid n => c • g U :=
  (continuous_const : Continuous fun _ : Grid n => c).smul hg

theorem continuous_axialCurrentBilinear (t : Site n) (f₀ : Flavor F) (a : Axis) (x : Site n) :
    Continuous fun U : Grid n => axialCurrentBilinear t U f₀ a x := by
  unfold axialCurrentBilinear
  refine continuous_const_smul_fields _ (continuous_finsetSum _ fun p _ =>
    continuous_finsetSum _ fun p' _ =>
    continuous_finsetSum _ fun h _ =>
    continuous_finsetSum _ fun h' _ =>
    continuous_const_smul_fields _
      ((continuous_smul_fields (continuous_thread_entry t a x h h') continuous_const).add
        (continuous_smul_fields (continuous_star_thread_entry t a x h h') continuous_const)))

theorem continuous_wilsonLinkBilinear (t : Site n) (f₀ : Flavor F) (a : Axis) (x : Site n) :
    Continuous fun U : Grid n => wilsonLinkBilinear t U f₀ a x := by
  unfold wilsonLinkBilinear
  refine continuous_finsetSum _ fun p _ =>
    continuous_finsetSum _ fun p' _ =>
    continuous_finsetSum _ fun h _ =>
    continuous_finsetSum _ fun h' _ =>
    continuous_const_smul_fields _
      ((continuous_smul_fields (continuous_thread_entry t a x h h') continuous_const).add
        (continuous_smul_fields (continuous_star_thread_entry t a x h h') continuous_const))

theorem continuous_wilsonSiteBilinear (t : Site n) (f₀ : Flavor F) (x : Site n) :
    Continuous fun U : Grid n => wilsonSiteBilinear t U f₀ x := by
  unfold wilsonSiteBilinear
  exact continuous_const.sub (continuous_const_smul_fields _ (continuous_finsetSum _ fun a _ =>
    (continuous_wilsonLinkBilinear t f₀ a x).add
      (continuous_wilsonLinkBilinear t f₀ a (x - step a))))

/-- Continuous insertion for the finite axial rotation relative to `R.density`. -/
noncomputable def axialFiniteIns (R : Regulator n F) (f₀ : Flavor F) (α : Site n → ℝ) (z : ℂ)
    (x : Insertion n F) : Insertion n F :=
  ⟨fun U =>
      gauss (axialExp f₀ α z * R.D U * axialExp f₀ α z - R.D U) *
        adapter (axialExp f₀ α z) (axialExp f₀ α z) (x U),
    (continuous_gauss.comp
      (((continuous_const.mul R.continuous_D).mul continuous_const).sub R.continuous_D)).mul
      (((adapter (axialExp f₀ α z) (axialExp f₀ α z)).toLinearMap.continuous_of_finiteDimensional).comp
        x.continuous)⟩

/-- Continuous insertion for the mass contribution `2 m_{f₀} (∑_s α(s) P_5(s)) * x`. -/
noncomputable def axialMassIns (R : Regulator n F) (f₀ : Flavor F) (α : Site n → ℝ)
    (x : Insertion n F) : Insertion n F :=
  ⟨fun U => ((2 * (R.m f₀ : ℂ)) • ∑ s : Site n, (α s : ℂ) • pseudoBilinear f₀ s) * x U,
    continuous_const.mul x.continuous⟩

/-- Continuous insertion for the discrete axial-current divergence
`(∑_s α(s) ∑_a (J_a(s) - J_a(s - step a))) * x`. -/
noncomputable def axialDivergenceIns (R : Regulator n F) (f₀ : Flavor F) (α : Site n → ℝ)
    (x : Insertion n F) : Insertion n F :=
  ⟨fun U =>
      (∑ s : Site n, (α s : ℂ) •
        ∑ a : Axis,
          (axialCurrentBilinear R.t U f₀ a s -
            axialCurrentBilinear R.t U f₀ a (s - step a))) * x U,
    (continuous_finsetSum _ fun s _ =>
      continuous_const_smul_fields (α s : ℂ) (continuous_finsetSum _ fun a _ =>
        (continuous_axialCurrentBilinear R.t f₀ a s).sub
          (continuous_axialCurrentBilinear R.t f₀ a (s - step a)))).mul x.continuous⟩

/-- Continuous insertion for the explicit Wilson axial term
`(∑_s α(s) wilsonSiteBilinear(s)) * x`. -/
noncomputable def axialWilsonIns (R : Regulator n F) (f₀ : Flavor F) (α : Site n → ℝ)
    (x : Insertion n F) : Insertion n F :=
  ⟨fun U => (∑ s : Site n, (α s : ℂ) • wilsonSiteBilinear R.t U f₀ s) * x U,
    (continuous_finsetSum _ fun s _ =>
      continuous_const_smul_fields (α s : ℂ) (continuous_wilsonSiteBilinear R.t f₀ s)).mul
      x.continuous⟩

/-- Continuous insertion for the infinitesimal axial variation of `x`: `U ↦ deltaOp (axialGen f₀ α) (x U)`. -/
noncomputable def axialDeltaIns (f₀ : Flavor F) (α : Site n → ℝ)
    (x : Insertion n F) : Insertion n F :=
  ⟨fun U => deltaOp (axialGen f₀ α) (x U),
    (deltaOp (axialGen f₀ α)).continuous_of_finiteDimensional.comp x.continuous⟩

/-- Exact finite-parameter single-flavor local axial identity for `Regulator.raw`:
holds unconditionally for every `R : Regulator n F`, `f₀ : Flavor F`, `α : Site n → ℝ`,
`z : ℂ`, and continuous insertion `x : Insertion n F`. -/
theorem raw_axial_finite (R : Regulator n F) (f₀ : Flavor F) (α : Site n → ℝ) (z : ℂ)
    (x : Insertion n F) :
    R.raw (axialFiniteIns R f₀ α z x) = R.raw x := by
  change (∫ U : Grid n, ber (Modes n F) ((R.density * axialFiniteIns R f₀ α z x) U) ∂YM.Wilson.prior su n) =
    ∫ U : Grid n, ber (Modes n F) ((R.density * x) U) ∂YM.Wilson.prior su n
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [ContinuousMap.mul_apply, Regulator.density_apply, axialFiniteIns, ContinuousMap.coe_mk,
    smul_mul_assoc, map_smul]
  rw [ber_axial_finite_factored]

/-- Exact four-term infinitesimal single-flavor local axial identity for `Regulator.raw`:
holds unconditionally for every `R : Regulator n F`, `f₀ : Flavor F`, `α : Site n → ℝ`,
and continuous insertion `x : Insertion n F` (without hypotheses on `R.β`, `R.m`, `R.Z`, or parity). -/
theorem raw_axial_infinitesimal_decomposed (R : Regulator n F) (f₀ : Flavor F) (α : Site n → ℝ)
    (x : Insertion n F) :
    R.raw (axialMassIns R f₀ α x) - R.raw (axialDivergenceIns R f₀ α x) +
      R.raw (axialWilsonIns R f₀ α x) + R.raw (axialDeltaIns f₀ α x) = 0 := by
  have hcomb :
      R.raw (axialMassIns R f₀ α x) - R.raw (axialDivergenceIns R f₀ α x) +
        R.raw (axialWilsonIns R f₀ α x) + R.raw (axialDeltaIns f₀ α x) =
      R.raw (axialMassIns R f₀ α x - axialDivergenceIns R f₀ α x +
        axialWilsonIns R f₀ α x + axialDeltaIns f₀ α x) := by
    simp only [map_add, map_sub]
  rw [hcomb]
  change (∫ U : Grid n,
      ber (Modes n F) ((R.density *
        (axialMassIns R f₀ α x - axialDivergenceIns R f₀ α x +
          axialWilsonIns R f₀ α x + axialDeltaIns f₀ α x)) U)
      ∂YM.Wilson.prior su n) = 0
  have hzero : ∀ U : Grid n,
      ber (Modes n F) ((R.density *
        (axialMassIns R f₀ α x - axialDivergenceIns R f₀ α x +
          axialWilsonIns R f₀ α x + axialDeltaIns f₀ α x)) U) = 0 := fun U => by
    change ber (Modes n F) (((YM.Wilson.bare R.β U : ℂ) • gauss (R.D U)) *
      ((axialMassIns R f₀ α x) U - (axialDivergenceIns R f₀ α x) U +
        (axialWilsonIns R f₀ α x) U + (axialDeltaIns f₀ α x) U)) = 0
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
    have hinner :
        ber (Modes n F) (gauss (R.D U) *
          ((axialMassIns R f₀ α x) U - (axialDivergenceIns R f₀ α x) U +
            (axialWilsonIns R f₀ α x) U + (axialDeltaIns f₀ α x) U)) = 0 := by
      simp only [mul_add, mul_sub, map_add, map_sub]
      exact ber_axial_infinitesimal_decomposed R U f₀ α (x U)
    rw [hinner, mul_zero]
  simp_rw [hzero]
  exact integral_zero _ _

/-- Divergence form of the single-flavor local axial identity for `Regulator.raw`:
`R.raw (axialDivergenceIns) = R.raw (axialMassIns) + R.raw (axialWilsonIns) + R.raw (axialDeltaIns)`. -/
theorem raw_axial_divergence_identity (R : Regulator n F) (f₀ : Flavor F) (α : Site n → ℝ)
    (x : Insertion n F) :
    R.raw (axialDivergenceIns R f₀ α x) =
      R.raw (axialMassIns R f₀ α x) +
      R.raw (axialWilsonIns R f₀ α x) +
      R.raw (axialDeltaIns f₀ α x) := by
  linear_combination -(raw_axial_infinitesimal_decomposed R f₀ α x)

/-- Single-site local axial identity for `Regulator.raw` at site `x₀ : Site n` (specializing
`α := siteIndicator x₀`). -/
theorem raw_axial_site_identity (R : Regulator n F) (f₀ : Flavor F) (x₀ : Site n)
    (x : Insertion n F) :
    R.raw (axialDivergenceIns R f₀ (siteIndicator x₀) x) =
      R.raw (axialMassIns R f₀ (siteIndicator x₀) x) +
      R.raw (axialWilsonIns R f₀ (siteIndicator x₀) x) +
      R.raw (axialDeltaIns f₀ (siteIndicator x₀) x) :=
  raw_axial_divergence_identity R f₀ (siteIndicator x₀) x

/-- Global (constant-`α`) specialization for `Regulator.raw`: the discrete axial-current
divergence insertion vanishes identically (`axialDivergenceIns R f₀ (fun _ => c) x = 0`), leaving
the exact sum of the mass term, explicit Wilson term, and insertion variation equal to `0`. -/
theorem raw_axial_global_identity (R : Regulator n F) (f₀ : Flavor F) (c : ℝ)
    (x : Insertion n F) :
    axialDivergenceIns R f₀ (fun _ => c) x = 0 ∧
    R.raw (axialMassIns R f₀ (fun _ => c) x) +
      R.raw (axialWilsonIns R f₀ (fun _ => c) x) +
      R.raw (axialDeltaIns f₀ (fun _ => c) x) = 0 := by
  have hsum0 : ∀ U : Grid n,
      (∑ s : Site n, (c : ℂ) •
        ∑ a : Axis,
          (axialCurrentBilinear R.t U f₀ a s -
            axialCurrentBilinear R.t U f₀ a (s - step a))) = 0 := fun U => by
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hinner :
        (∑ a : Axis, ∑ s : Site n,
          (axialCurrentBilinear R.t U f₀ a s -
            axialCurrentBilinear R.t U f₀ a (s - step a))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_sub_distrib]
      have hshift :
          (∑ s : Site n, axialCurrentBilinear R.t U f₀ a (s - step a)) =
            ∑ s : Site n, axialCurrentBilinear R.t U f₀ a s := by
        simp_rw [← YM.QCD.Lat.back]
        exact Equiv.sum_comp (forward a).symm (fun s => axialCurrentBilinear R.t U f₀ a s)
      rw [hshift, sub_self]
    rw [hinner, smul_zero]
  have hdiv0 : axialDivergenceIns R f₀ (fun _ => c) x = 0 := by
    apply ContinuousMap.ext
    intro U
    change (∑ s : Site n, (c : ℂ) •
      ∑ a : Axis,
        (axialCurrentBilinear R.t U f₀ a s -
          axialCurrentBilinear R.t U f₀ a (s - step a))) * x U = 0
    rw [hsum0 U, zero_mul]
  refine ⟨hdiv0, ?_⟩
  have h := raw_axial_infinitesimal_decomposed R f₀ (fun _ => c) x
  rw [hdiv0, map_zero, sub_zero] at h
  exact h

/-- Normalized `Regulator.average` corollary under explicit `hZ : R.Z ≠ 0` (together with
`R.average 1 = 1` confirming non-degenerate normalization). -/
theorem average_axial_divergence_identity (R : Regulator n F) (f₀ : Flavor F) (α : Site n → ℝ)
    (x : Insertion n F) (hZ : R.Z ≠ 0) :
    R.average 1 = 1 ∧
    R.average (axialDivergenceIns R f₀ α x) =
      R.average (axialMassIns R f₀ α x) +
      R.average (axialWilsonIns R f₀ α x) +
      R.average (axialDeltaIns f₀ α x) := by
  refine ⟨R.average_one hZ, ?_⟩
  change R.Z⁻¹ * R.raw (axialDivergenceIns R f₀ α x) =
    R.Z⁻¹ * R.raw (axialMassIns R f₀ α x) +
    R.Z⁻¹ * R.raw (axialWilsonIns R f₀ α x) +
    R.Z⁻¹ * R.raw (axialDeltaIns f₀ α x)
  rw [raw_axial_divergence_identity R f₀ α x]
  ring

/-- Degenerate `R.Z = 0` collapse for `Regulator.average`: every insertion evaluates to `0` by
Lean's totalized `0⁻¹ = 0` (so `R.raw` is the unconditional primary identity). -/
theorem average_eq_zero_of_Z_eq_zero (R : Regulator n F) (hZ : R.Z = 0) (x : Insertion n F) :
    R.average x = 0 := by
  change R.Z⁻¹ * R.raw x = 0
  rw [hZ, inv_zero, zero_mul]

end RegulatorRawIdentities

/-! ## 6. Signed upstream provenance record -/

/-- Pinned upstream declarations cited and used in `T002_19`. -/
def t002_19_sources : LeanProvenance where
  localDecl := ``raw_axial_divergence_identity
  sources := [
    { moduleName := `YM.Space.Index, declaration := ``YM.Axis },
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Side },
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Site },
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.step },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.Hue },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.QCD.Matter, declaration := ``YM.QCD.Flavor },
    { moduleName := `YM.QCD.Grass.Foundation, declaration := ``YM.QCD.Grass.atom_flip },
    { moduleName := `YM.QCD.Grass.Super, declaration := ``YM.QCD.Grass.Minus.slides },
    { moduleName := `YM.QCD.Grass.Berezin, declaration := ``YM.QCD.Grass.psi },
    { moduleName := `YM.QCD.Grass.Berezin, declaration := ``YM.QCD.Grass.bar },
    { moduleName := `YM.QCD.Grass.Berezin, declaration := ``YM.QCD.Grass.ber },
    { moduleName := `YM.QCD.Grass.Gauss, declaration := ``YM.QCD.Grass.adapter },
    { moduleName := `YM.QCD.Grass.Gauss, declaration := ``YM.QCD.Grass.volume_map },
    { moduleName := `YM.QCD.Grass.Gauss, declaration := ``YM.QCD.Grass.form },
    { moduleName := `YM.QCD.Grass.Gauss, declaration := ``YM.QCD.Grass.gauss },
    { moduleName := `YM.QCD.Grass.Gauss, declaration := ``YM.QCD.Grass.gauss_add },
    { moduleName := `YM.QCD.Grass.Gauss, declaration := ``YM.QCD.Grass.gauss_map },
    { moduleName := `YM.QCD.Grass.Gauss, declaration := ``YM.QCD.Grass.continuous_gauss },
    { moduleName := `YM.QCD.Grass.SD, declaration := ``YM.QCD.Grass.vary },
    { moduleName := `YM.QCD.Grass.SD, declaration := ``YM.QCD.Grass.integration },
    { moduleName := `YM.QCD.Grass.SD, declaration := ``YM.QCD.Grass.answer },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.gamma },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.g5 },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.five },
    { moduleName := `YM.QCD.Lattice.Monomial, declaration := ``YM.QCD.Lat.rides },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.shift },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.singleHop },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.bareD },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.chirality },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.Modes },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.Insertion },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.D },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.density },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.raw },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average_one }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_19_sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_19
