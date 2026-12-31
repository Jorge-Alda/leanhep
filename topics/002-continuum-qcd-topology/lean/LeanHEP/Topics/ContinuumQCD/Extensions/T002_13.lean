/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_12
import YM.QCD.Revolve.Wrap

/-!
# T002-13: Signed lattice symmetries of the gauge weight and constraints on `firstMoment`

Consults `YM.Massive.Regulator.gaugeRate` in `YM.Massive.Finite.Core`,
`YM.Wilson.bare_pull` in `YM.Wilson.Law`, `YM.Wilson.prior_pull` in `YM.Wilson.Symmetry`,
`YM.QCD.Lat.bareD` in `YM.QCD.Lattice.Stencil`, and the unitary spin-lift and seam-cocycle
covariance machinery in `YM.QCD.Revolve` (`YM.QCD.Revolve.Pin`, `YM.QCD.Revolve.Shade`,
`YM.QCD.Revolve.Wrap`), applying the resulting gauge-weight invariance to `firstMoment` from
`LeanHEP.Topics.ContinuumQCD.Extensions.T002_12`.

Fix a finite torus side `n : YM.Lattice.Side`, flavor count `F : ℕ`, and finite regulator
`R : YM.Massive.Regulator n F` (arbitrary real coupling `R.β : ℝ`, arbitrary antiperiodic
seam location `R.t : YM.Lattice.Site n`, and arbitrary real bare masses
`R.m : YM.QCD.Flavor F → ℝ` — with no restriction on sign, vanishing, or degeneracy).

Main results proved in this file (at fixed finite regulator; no claim is made about
continuum or infinite-volume limits, topological quantization of `Q`, or the sign/vanishing
of `R.gaugeRate` or `R.Z`):

1. **Unitary covariance of `bareD` and full signed-lattice invariance of `R.gaugeRate`:**
   For every signed lattice permutation `s : YM.Signed` (including both orientation-preserving
   rotations and orientation-reversing reflections), every lattice translation `b : Site n`,
   arbitrary antiperiodic seam locations `t t' : Site n`, and every real bare mass `m : ℝ`,
   combining `YM.QCD.Revolve.shades s t t' b` (seam cocycle `Glare s t t' b l`) with
   `YM.QCD.Revolve.Swing.goes s` (spin lift `Swing s P`) yields the unitary matrix
   `W := YM.QCD.Revolve.hues b s l P` (`YM.QCD.Revolve.colour_wheel`) satisfying
   - `singleHop t (pull s b U) a = W * singleHop t' U (s.perm a) * star W` for every `a : Axis`
     (in both cases `s.flip a = false` and `s.flip a = true`, the projector swap `lo ↔ hi`
     cancels the hop-orientation swap `shift ↔ star shift`),
   - `bareD t (pull s b U) m = W * bareD t' U m * star W`,
   - `(bareD t (pull s b U) m).det = (bareD t' U m).det` in `ℂ`, and in particular
     `(bareD t U m).det = (bareD t' U m).det` (seam-location independence).
   Combining this with `YM.Wilson.bare_pull` gives pointwise gauge-weight invariance
   `R.gaugeRate (pull s b U) = R.gaugeRate U` (and across seams,
   `R.gaugeRate (pull s b U) = { R with t := t' }.gaugeRate U` and `R.Z = { R with t := t' }.Z`)
   for all `s : Signed`, `b t' : Site n`, and `U : Grid n`.

2. **Pullback invariance and complete affine classification for `firstMoment R Q`:**
   Combining `gaugeRate_pull` with `YM.Wilson.prior_pull s b` gives unconditional invariance
   of the unnormalized charge integral `R.raw (chargeInsertion (pullCharge s b Q)) = R.raw (chargeInsertion Q)`
   and of `firstMoment R (pullCharge s b Q) = firstMoment R Q` for every continuous real charge
   `Q : C(Grid n, ℝ)` and every `(s, b)`.
   For an affine transformation law holding almost everywhere on `{U | R.gaugeRate U ≠ 0}`
   (`∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → Q (pull s b U) = α * Q U + β`):
   - **Master raw identity (no `R.Z ≠ 0` or `0 ≤ R.gaugeRate` needed):**
     `((1 - α : ℝ) : ℂ) * R.raw (chargeInsertion Q) = (β : ℂ) * R.Z`.
   - **Odd charge (`α = -1, β = 0`):** Both `R.raw (chargeInsertion Q) = 0` (genuine cancellation,
     without requiring `R.Z ≠ 0` or `0 ≤ R.gaugeRate`) and `firstMoment R Q = 0`. When in addition
     `hZ : R.Z ≠ 0` and `hV : 0 < V`, `T002_12.vacuumEnergyDensity_curvature_of_firstMoment_eq_zero`
     gives `HasDerivAt (vacuumEnergyDensity R Q V) 0 0`,
     `HasDerivAt (deriv (vacuumEnergyDensity R Q V)) (secondMoment R Q / (V : ℂ)) 0`, and
     `iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = secondMoment R Q / (V : ℂ)`.
   - **General affine case (`α ≠ 1`):** `R.raw (chargeInsertion Q) = ((β / (1 - α) : ℝ) : ℂ) * R.Z`,
     so `firstMoment R Q = ((β / (1 - α) : ℝ) : ℂ)` when `R.Z ≠ 0`, whereas `firstMoment R Q = 0`
     when `R.Z = 0` (differing from `β / (1 - α)` whenever `β ≠ 0` due to `0⁻¹ = 0`).
   - **Rigidity of `|α| ≠ 1` and impossibility of nonzero pure shifts (`α = 1, β ≠ 0`):**
     For any continuous `Q : C(Grid n, ℝ)`, if `∀ᵐ U ∂prior su n, Q (pull s b U) = Q U + β`
     then `β = 0` (independent of `R.Z` and `R.gaugeRate`); and if `|α| ≠ 1` and
     `∀ U, Q (pull s b U) = α * Q U + β`, then full open support of `prior su n` forces `Q` to be
     identically constant `Q U = β / (1 - α)` everywhere on `Grid n`. Thus, among pointwise affine
     laws on `Grid n` when `R.Z ≠ 0`, `α = -1` is the only scaling factor not ruled out from
     constraining `firstMoment R Q` on a non-constant continuous charge (the odd family
     `f - pullCharge (Signed.mirror a) 0 f` is constructed below, though non-constancy for a
     specific `f` is not separately proved in Lean).
   - **Concrete realizations:** For any axis `a : Axis`, `pull (Signed.mirror a) 0` is an
     involution, so `f - pullCharge (Signed.mirror a) 0 f` is odd for every `f : C(Grid n, ℝ)`
     and satisfies `R.raw (chargeInsertion _) = 0` and `firstMoment R _ = 0`. Conversely, for any
     `R` with `R.Z ≠ 0` and any `c : ℝ`, the constant charge `ContinuousMap.const _ c` is invariant
     under every `pull s b` (`α = 1, β = 0`) and realizes `firstMoment R Q = (c : ℂ)`.

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_13

open Filter MeasureTheory Set Topology
open YM (Axis Signed)
open YM.Lattice (Side Site pull pull_id pull_pull affine)
open YM.QCD (su Flavor)
open YM.QCD.Lat (Grid Sheet Spike lo hi gamma onSpin shift singleHop bareD)
open YM.QCD.Revolve (Glare Swing shades hues colour_wheel hue_march hue_gamma)
open YM.Wilson (prior bare bare_pull prior_pull continuous_pull)
open YM.Massive
open LeanHEP.Topics.ContinuumQCD
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_11
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_12

/-! ## 1. Unitary covariance of `bareD` and invariance of `R.gaugeRate` under `pull s b` -/

section Covariance

variable {n : Side} {s : Signed} {b t t' : Site n} {l : Site n → ℂ} {P : Spike}

/-- Explicit spin-projector identity `onSpin n (lo c) = 2⁻¹ • (1 - onSpin n (gamma c))`. -/
theorem onSpin_lo_eq (c : Axis) :
    onSpin n (lo c) = (2 : ℂ)⁻¹ • ((1 : Sheet n) - onSpin n (gamma c)) := by
  unfold lo onSpin
  ext ⟨x, ⟨i1, i2⟩⟩ ⟨y, ⟨j1, j2⟩⟩
  by_cases hxy : x = y
  · subst hxy
    by_cases h2 : i2 = j2 <;> by_cases h1 : i1 = j1 <;>
      simp [YM.QCD.Lat.rides, YM.QCD.Lat.wave, h1, h2]
  · simp [YM.QCD.Lat.rides, hxy]

/-- Explicit spin-projector identity `onSpin n (hi c) = 2⁻¹ • (1 + onSpin n (gamma c))`. -/
theorem onSpin_hi_eq (c : Axis) :
    onSpin n (hi c) = (2 : ℂ)⁻¹ • ((1 : Sheet n) + onSpin n (gamma c)) := by
  unfold hi onSpin
  ext ⟨x, ⟨i1, i2⟩⟩ ⟨y, ⟨j1, j2⟩⟩
  by_cases hxy : x = y
  · subst hxy
    by_cases h2 : i2 = j2
    · subst h2
      by_cases h1 : i1 = j1
      · subst h1
        simp [YM.QCD.Lat.rides, YM.QCD.Lat.wave]
        ring
      · simp [YM.QCD.Lat.rides, YM.QCD.Lat.wave, h1]
    · simp [YM.QCD.Lat.rides, YM.QCD.Lat.wave, h2]
  · simp [YM.QCD.Lat.rides, hxy]

/-- Given a seam cocycle `Glare s t t' b l` and spin lift `Swing s P`, conjugation of
`onSpin n (lo a)` by the unitary matrix `hues b s l P` maps `lo a` to `lo (s.perm a)` when
`s.flip a = false` and flips it to `hi (s.perm a)` when `s.flip a = true`. -/
theorem onSpin_lo_hues (h : Glare s t t' b l) (hp : Swing s P) (a : Axis) :
    onSpin n (lo a) =
      hues b s l P *
        (if s.flip a then onSpin n (hi (s.perm a)) else onSpin n (lo (s.perm a))) *
        star (hues b s l P) := by
  let W : Sheet n := hues b s l P
  have hW : W * star W = 1 := (colour_wheel h hp).2
  rw [onSpin_lo_eq a, hue_gamma h hp a]
  cases s.flip a
  · simp only [Bool.false_eq_true, ↓reduceIte, onSpin_lo_eq (s.perm a)]
    change (2 : ℂ)⁻¹ • (1 - W * onSpin n (gamma (s.perm a)) * star W) =
      W * ((2 : ℂ)⁻¹ • (1 - onSpin n (gamma (s.perm a)))) * star W
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_one, hW]
  · simp only [↓reduceIte, onSpin_hi_eq (s.perm a)]
    change (2 : ℂ)⁻¹ • (1 - W * (-onSpin n (gamma (s.perm a))) * star W) =
      W * ((2 : ℂ)⁻¹ • (1 + onSpin n (gamma (s.perm a)))) * star W
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, hW,
      mul_neg, neg_mul, sub_neg_eq_add]

/-- Given `Glare s t t' b l` and `Swing s P`, conjugation of `onSpin n (hi a)` by the unitary
matrix `hues b s l P` maps `hi a` to `hi (s.perm a)` when `s.flip a = false` and flips it to
`lo (s.perm a)` when `s.flip a = true`. -/
theorem onSpin_hi_hues (h : Glare s t t' b l) (hp : Swing s P) (a : Axis) :
    onSpin n (hi a) =
      hues b s l P *
        (if s.flip a then onSpin n (lo (s.perm a)) else onSpin n (hi (s.perm a))) *
        star (hues b s l P) := by
  let W : Sheet n := hues b s l P
  have hW : W * star W = 1 := (colour_wheel h hp).2
  rw [onSpin_hi_eq a, hue_gamma h hp a]
  cases s.flip a
  · simp only [Bool.false_eq_true, ↓reduceIte, onSpin_hi_eq (s.perm a)]
    change (2 : ℂ)⁻¹ • (1 + W * onSpin n (gamma (s.perm a)) * star W) =
      W * ((2 : ℂ)⁻¹ • (1 + onSpin n (gamma (s.perm a)))) * star W
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, hW]
  · simp only [↓reduceIte, onSpin_lo_eq (s.perm a)]
    change (2 : ℂ)⁻¹ • (1 + W * (-onSpin n (gamma (s.perm a))) * star W) =
      W * ((2 : ℂ)⁻¹ • (1 - onSpin n (gamma (s.perm a)))) * star W
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_one, hW,
      mul_neg, neg_mul, sub_eq_add_neg]

/-- Given `Glare s t t' b l` and `Swing s P`, unitary covariance of a single Wilson hop
`singleHop t (pull s b U) a = hues b s l P * singleHop t' U (s.perm a) * star (hues b s l P)`:
when `s.flip a = true`, the projector swap `lo ↔ hi` cancels the link-orientation swap
`shift ↔ star shift`. -/
theorem singleHop_pull_hues (h : Glare s t t' b l) (hp : Swing s P)
    (U : Grid n) (a : Axis) :
    singleHop t (pull s b U) a =
      hues b s l P * singleHop t' U (s.perm a) * star (hues b s l P) := by
  let W : Sheet n := hues b s l P
  have hWu : star W * W = 1 := (colour_wheel h hp).1
  have hconj_mul : ∀ A B : Sheet n, (W * A * star W) * (W * B * star W) = W * (A * B) * star W :=
    fun A B => by
      calc
        (W * A * star W) * (W * B * star W)
            = W * A * (star W * W) * B * star W := by simp [Matrix.mul_assoc]
        _ = W * A * 1 * B * star W := by rw [hWu]
        _ = W * (A * B) * star W := by simp [Matrix.mul_assoc]
  have hstar_march :
      star (shift t (pull s b U) a) =
        W * (if s.flip a then shift t' U (s.perm a) else star (shift t' U (s.perm a))) * star W := by
    rw [hue_march h hp U a]
    cases s.flip a <;> simp [W, star_mul, Matrix.mul_assoc]
  unfold singleHop
  rw [onSpin_lo_hues h hp a, onSpin_hi_hues h hp a, hstar_march, hue_march h hp U a]
  cases s.flip a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change (W * onSpin n (lo (s.perm a)) * star W) * (W * shift t' U (s.perm a) * star W) +
        (W * onSpin n (hi (s.perm a)) * star W) * (W * star (shift t' U (s.perm a)) * star W) =
      W * (onSpin n (lo (s.perm a)) * shift t' U (s.perm a) +
        onSpin n (hi (s.perm a)) * star (shift t' U (s.perm a))) * star W
    rw [hconj_mul, hconj_mul, mul_add, add_mul]
  · simp only [↓reduceIte]
    change (W * onSpin n (hi (s.perm a)) * star W) * (W * star (shift t' U (s.perm a)) * star W) +
        (W * onSpin n (lo (s.perm a)) * star W) * (W * shift t' U (s.perm a) * star W) =
      W * (onSpin n (lo (s.perm a)) * shift t' U (s.perm a) +
        onSpin n (hi (s.perm a)) * star (shift t' U (s.perm a))) * star W
    rw [hconj_mul, hconj_mul, add_comm, mul_add, add_mul]

/-- Given `Glare s t t' b l` and `Swing s P`, unitary covariance of the Wilson Dirac stencil
`bareD` under any signed lattice map `pull s b`, arbitrary real bare mass `m : ℝ`, and arbitrary
antiperiodic seams `t, t'`. -/
theorem bareD_pull_hues (h : Glare s t t' b l) (hp : Swing s P)
    (U : Grid n) (m : ℝ) :
    bareD t (pull s b U) m = hues b s l P * bareD t' U m * star (hues b s l P) := by
  have hhop : ∀ a : Axis,
      singleHop t (pull s b U) a =
        hues b s l P * singleHop t' U (s.perm a) * star (hues b s l P) :=
    fun a => singleHop_pull_hues h hp U a
  have hW : hues b s l P * star (hues b s l P) = 1 := (colour_wheel h hp).2
  generalize hues b s l P = W at hhop hW ⊢
  unfold bareD
  have hsum :
      (∑ a : Axis, ((1 : Sheet n) - singleHop t (pull s b U) a)) =
        W * (∑ c : Axis, ((1 : Sheet n) - singleHop t' U c)) * star W := by
    have hterm : ∀ a : Axis,
        (1 : Sheet n) - singleHop t (pull s b U) a =
          W * ((1 : Sheet n) - singleHop t' U (s.perm a)) * star W := fun a => by
      rw [hhop a, mul_sub, sub_mul, mul_one, hW]
    calc
      (∑ a : Axis, ((1 : Sheet n) - singleHop t (pull s b U) a))
          = ∑ a : Axis, (W * ((1 : Sheet n) - singleHop t' U (s.perm a)) * star W) :=
        Finset.sum_congr rfl fun a _ => hterm a
      _ = W * (∑ a : Axis, ((1 : Sheet n) - singleHop t' U (s.perm a))) * star W := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = W * (∑ c : Axis, ((1 : Sheet n) - singleHop t' U c)) * star W :=
        congrArg (fun X : Sheet n => W * X * star W)
          (Equiv.sum_comp s.perm (fun c : Axis => (1 : Sheet n) - singleHop t' U c))
  rw [hsum, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hW]

/-- Exact complex determinant invariance of `bareD` under every signed lattice map `pull s b`
(proper or improper), arbitrary real bare mass `m : ℝ`, and arbitrary antiperiodic seams
`t, t' : Site n`. -/
theorem det_bareD_pull (s : Signed) (t t' b : Site n) (U : Grid n) (m : ℝ) :
    (bareD t (pull s b U) m).det = (bareD t' U m).det := by
  obtain ⟨l, hl⟩ := shades s t t' b
  obtain ⟨P, hP⟩ := Swing.goes s
  rw [bareD_pull_hues hl hP U m, Matrix.det_mul, Matrix.det_mul]
  have hdetW : (hues b s l P).det * (star (hues b s l P)).det = 1 := by
    rw [← Matrix.det_mul, (colour_wheel hl hP).2, Matrix.det_one]
  calc
    (hues b s l P).det * (bareD t' U m).det * (star (hues b s l P)).det
        = ((hues b s l P).det * (star (hues b s l P)).det) * (bareD t' U m).det := by ring
    _ = 1 * (bareD t' U m).det := by rw [hdetW]
    _ = (bareD t' U m).det := one_mul _

/-- Independence of `(bareD t U m).det` from the antiperiodic seam location `t : Site n`,
obtained by specializing `det_bareD_pull` to `s = 1, b = 0`. -/
theorem det_bareD_seam_indep (t t' : Site n) (U : Grid n) (m : ℝ) :
    (bareD t U m).det = (bareD t' U m).det := by
  have h := det_bareD_pull (1 : Signed) t t' (0 : Site n) U m
  have hid : pull (1 : Signed) (0 : Site n) U = U :=
    pull_id (R := YM.Lattice.Per n) (K := su.El) U
  rwa [hid] at h

variable {F : ℕ}

/-- Pointwise invariance of `Regulator.gaugeRate` under every signed lattice map `pull s b`
simultaneously with changing the antiperiodic seam from `R.t` to any `t' : Site n`, for
arbitrary real coupling `R.β` and arbitrary real flavor masses `R.m : Flavor F → ℝ`. -/
theorem gaugeRate_pull_seam (R : Regulator n F) (s : Signed) (b t' : Site n) (U : Grid n) :
    R.gaugeRate (pull s b U) = ({ R with t := t' } : Regulator n F).gaugeRate U := by
  unfold Regulator.gaugeRate
  rw [bare_pull]
  exact congrArg (fun x : ℝ => bare R.β U * x) <|
    Finset.prod_congr rfl fun i _ => by
      dsimp only
      rw [det_bareD_pull s R.t t' b U (R.m i)]

/-- Pointwise invariance of `Regulator.gaugeRate` under every signed lattice map `pull s b`
(`s : Signed`, `b : Site n`) at fixed regulator `R : Regulator n F` (arbitrary real bare
masses `R.m` and arbitrary antiperiodic seam `R.t`). -/
theorem gaugeRate_pull (R : Regulator n F) (s : Signed) (b : Site n) (U : Grid n) :
    R.gaugeRate (pull s b U) = R.gaugeRate U :=
  gaugeRate_pull_seam R s b R.t U

/-- Pointwise seam-location independence of `Regulator.gaugeRate`. -/
theorem gaugeRate_seam_indep (R : Regulator n F) (t' : Site n) (U : Grid n) :
    R.gaugeRate U = ({ R with t := t' } : Regulator n F).gaugeRate U := by
  have h := gaugeRate_pull_seam R (1 : Signed) (0 : Site n) t' U
  have hid : pull (1 : Signed) (0 : Site n) U = U :=
    pull_id (R := YM.Lattice.Per n) (K := su.El) U
  rwa [hid] at h

/-- Partition function `R.Z` is independent of the antiperiodic seam location `R.t`. -/
theorem Z_seam_indep (R : Regulator n F) (t' : Site n) :
    R.Z = ({ R with t := t' } : Regulator n F).Z := by
  rw [Regulator.partition, Regulator.partition]
  exact congrArg (fun x : ℝ => (x : ℂ)) <|
    congrArg (fun f : Grid n → ℝ => ∫ U, f U ∂prior su n) <|
      funext fun U => gaugeRate_seam_indep R t' U

end Covariance

/-! ## 2. Pullback invariance and affine classification for `firstMoment` -/

section FirstMoment

variable {n : Side} {F : ℕ}

/-- Continuous pullback of a continuous real charge `Q : C(Grid n, ℝ)` along `pull s b`. -/
noncomputable def pullCharge (s : Signed) (b : Site n) (Q : C(Grid n, ℝ)) : C(Grid n, ℝ) :=
  Q.comp ⟨pull s b, continuous_pull s b⟩

@[simp]
theorem pullCharge_apply (s : Signed) (b : Site n) (Q : C(Grid n, ℝ)) (U : Grid n) :
    pullCharge s b Q U = Q (pull s b U) := rfl

/-- Change-of-variables helper for continuous real integrands on `Grid n` under `pull s b`. -/
theorem integral_pull_continuous (s : Signed) (b : Site n) {f : Grid n → ℝ}
    (hf : Continuous f) :
    (∫ U : Grid n, f (pull s b U) ∂prior su n) = ∫ U : Grid n, f U ∂prior su n := by
  have hmp : MeasurePreserving (pull s b (K := su.El)) (prior su n) (prior su n) :=
    prior_pull s b
  have hi := integral_map (μ := prior su n) (φ := pull s b (K := su.El)) (f := f)
    hmp.aemeasurable (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at hi
  exact hi.symm

/-- Explicit real-integral form of the unnormalized first charge moment `R.raw (chargeInsertion Q)`. -/
theorem raw_chargeInsertion_eq_integral (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    R.raw (chargeInsertion Q) =
      ((∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n : ℝ) : ℂ) := by
  have hmul : chargeInsertion (F := F) Q = chargeInsertion Q * 1 := (mul_one _).symm
  rw [hmul, raw_charge_mul_eq_integral]
  have hsd : ∀ U : Grid n, scalarDensity R (1 : YM.QCD.Lat.Insertion n F) U = (R.gaugeRate U : ℂ) := by
    intro U
    change YM.QCD.Grass.ber _ ((R.density * 1) U) = (R.gaugeRate U : ℂ)
    rw [mul_one, ← R.gaugeRate_complex]
  simp only [hsd, ← Complex.ofReal_mul, integral_complex_ofReal]

/-- Unconditional invariance of the unnormalized charge integral `R.raw (chargeInsertion Q)`
under every signed lattice pullback `pullCharge s b`. -/
theorem raw_chargeInsertion_pull (R : Regulator n F) (s : Signed) (b : Site n)
    (Q : C(Grid n, ℝ)) :
    R.raw (chargeInsertion (pullCharge s b Q)) = R.raw (chargeInsertion Q) := by
  rw [raw_chargeInsertion_eq_integral, raw_chargeInsertion_eq_integral]
  congr 1
  have hcont : Continuous (fun U : Grid n => Q U * R.gaugeRate U) :=
    Q.continuous.mul R.continuous_gaugeRate
  have hrew :
      (fun U : Grid n => pullCharge s b Q U * R.gaugeRate U) =
        fun U : Grid n => Q (pull s b U) * R.gaugeRate (pull s b U) := by
    funext U
    rw [pullCharge_apply, gaugeRate_pull R s b U]
  rw [hrew]
  exact integral_pull_continuous s b hcont

/-- Unconditional invariance of `firstMoment R Q` under every signed lattice pullback
`pullCharge s b`. -/
theorem firstMoment_pull (R : Regulator n F) (s : Signed) (b : Site n)
    (Q : C(Grid n, ℝ)) :
    firstMoment R (pullCharge s b Q) = firstMoment R Q := by
  unfold firstMoment
  rw [Regulator.average, LinearMap.smul_apply, LinearMap.smul_apply, raw_chargeInsertion_pull]

/-- Master raw-moment identity under a support-a.e. affine transformation law
`Q (pull s b U) = α * Q U + β` on `{U | R.gaugeRate U ≠ 0}`: holds without assuming
`R.Z ≠ 0` or `0 ≤ R.gaugeRate`. -/
theorem raw_chargeInsertion_affine_law (R : Regulator n F) (s : Signed) (b : Site n)
    (Q : C(Grid n, ℝ)) (α β : ℝ)
    (haff : ∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → Q (pull s b U) = α * Q U + β) :
    ((1 - α : ℝ) : ℂ) * R.raw (chargeInsertion Q) = (β : ℂ) * R.Z := by
  have hint_Q : Integrable (fun U : Grid n => Q U * R.gaugeRate U) (prior su n) :=
    (Q.continuous.mul R.continuous_gaugeRate).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_gr : Integrable R.gaugeRate (prior su n) :=
    R.continuous_gaugeRate.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hae :
      (fun U : Grid n => pullCharge s b Q U * R.gaugeRate U) =ᵐ[prior su n]
        fun U : Grid n => α * (Q U * R.gaugeRate U) + β * R.gaugeRate U := by
    filter_upwards [haff] with U hU
    by_cases hgr : R.gaugeRate U = 0
    · simp [hgr]
    · simp only [pullCharge_apply, hU hgr]
      ring
  have hpull_real :
      (∫ U : Grid n, pullCharge s b Q U * R.gaugeRate U ∂prior su n) =
        ∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n := by
    have h := raw_chargeInsertion_pull R s b Q
    rw [raw_chargeInsertion_eq_integral, raw_chargeInsertion_eq_integral] at h
    exact Complex.ofReal_injective h
  have hreal :
      (∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n) =
        α * (∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n) +
          β * (∫ U : Grid n, R.gaugeRate U ∂prior su n) := by
    calc
      (∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n)
          = ∫ U : Grid n, pullCharge s b Q U * R.gaugeRate U ∂prior su n := hpull_real.symm
      _ = ∫ U : Grid n, (α * (Q U * R.gaugeRate U) + β * R.gaugeRate U) ∂prior su n :=
        integral_congr_ae hae
      _ = (∫ U : Grid n, α * (Q U * R.gaugeRate U) ∂prior su n) +
            ∫ U : Grid n, β * R.gaugeRate U ∂prior su n :=
        integral_add (hint_Q.const_mul α) (hint_gr.const_mul β)
      _ = α * (∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n) +
            β * (∫ U : Grid n, R.gaugeRate U ∂prior su n) := by
        rw [integral_const_mul, integral_const_mul]
  rw [raw_chargeInsertion_eq_integral, Regulator.partition, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  linarith

/-- Odd-charge vanishing under support-a.e. antisymmetry under some signed lattice map
`pull s b`: both the unnormalized charge integral `R.raw (chargeInsertion Q)` and
`firstMoment R Q` vanish (without assuming `R.Z ≠ 0` or `0 ≤ R.gaugeRate`). -/
theorem firstMoment_eq_zero_of_odd_ae (R : Regulator n F) (s : Signed) (b : Site n)
    (Q : C(Grid n, ℝ))
    (hodd : ∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → Q (pull s b U) = -Q U) :
    R.raw (chargeInsertion Q) = 0 ∧ firstMoment R Q = 0 := by
  have haff : ∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → Q (pull s b U) = (-1 : ℝ) * Q U + 0 := by
    filter_upwards [hodd] with U hU hgr
    simpa using hU hgr
  have hmaster := raw_chargeInsertion_affine_law R s b Q (-1) 0 haff
  have htwo : ((1 - (-1 : ℝ) : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  rw [htwo, Complex.ofReal_zero, zero_mul] at hmaster
  have hraw : R.raw (chargeInsertion Q) = 0 :=
    (mul_eq_zero.mp hmaster).resolve_left (by norm_num)
  have hm1 : firstMoment R Q = 0 := by
    unfold firstMoment
    rw [Regulator.average, LinearMap.smul_apply, hraw, smul_zero]
  exact ⟨hraw, hm1⟩

/-- Pointwise odd-charge vanishing and direct consequence for `T002_12`'s finite vacuum-energy
density: if `Q (pull s b U) = -Q U` for all `U`, then `R.raw (chargeInsertion Q) = 0` and
`firstMoment R Q = 0`; when additionally `hZ : R.Z ≠ 0` and `hV : 0 < V`, `t = 0` is a
stationary point (`HasDerivAt (vacuumEnergyDensity R Q V) 0 0`),
`HasDerivAt (deriv (vacuumEnergyDensity R Q V)) (secondMoment R Q / (V : ℂ)) 0`, and
`iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = secondMoment R Q / (V : ℂ)`. -/
theorem firstMoment_and_curvature_of_odd (R : Regulator n F) (s : Signed) (b : Site n)
    (Q : C(Grid n, ℝ)) (hodd : ∀ U : Grid n, Q (pull s b U) = -Q U) :
    R.raw (chargeInsertion Q) = 0 ∧
    firstMoment R Q = 0 ∧
    ∀ (V : ℝ), R.Z ≠ 0 → 0 < V →
      HasDerivAt (vacuumEnergyDensity R Q V) 0 0 ∧
      HasDerivAt (deriv (vacuumEnergyDensity R Q V)) (secondMoment R Q / (V : ℂ)) 0 ∧
      iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = secondMoment R Q / (V : ℂ) := by
  have ⟨hraw, hm1⟩ := firstMoment_eq_zero_of_odd_ae R s b Q
    (Eventually.of_forall fun U _ => hodd U)
  refine ⟨hraw, hm1, fun V hZ hV =>
    vacuumEnergyDensity_curvature_of_firstMoment_eq_zero R Q V hZ hV hm1⟩

/-- General support-a.e. non-unit-scaling affine law (`α ≠ 1`) on `{U | R.gaugeRate U ≠ 0}`:
determines `R.raw (chargeInsertion Q)` unconditionally as `(β / (1 - α)) * R.Z`, fixes
`firstMoment R Q = β / (1 - α)` when `R.Z ≠ 0`, and records the totalized collapse
`firstMoment R Q = 0` when `R.Z = 0` (which differs from `β / (1 - α)` whenever `β ≠ 0`). -/
theorem firstMoment_of_affine (R : Regulator n F) (s : Signed) (b : Site n)
    (Q : C(Grid n, ℝ)) (α β : ℝ) (hα : α ≠ 1)
    (haff : ∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → Q (pull s b U) = α * Q U + β) :
    R.raw (chargeInsertion Q) = ((β / (1 - α) : ℝ) : ℂ) * R.Z ∧
    (R.Z ≠ 0 → firstMoment R Q = ((β / (1 - α) : ℝ) : ℂ)) ∧
    (R.Z = 0 → firstMoment R Q = 0) := by
  have h1α : (1 - α : ℝ) ≠ 0 := sub_ne_zero.mpr hα.symm
  have h1αc : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α
  have hmaster := raw_chargeInsertion_affine_law R s b Q α β haff
  have hraw : R.raw (chargeInsertion Q) = ((β / (1 - α) : ℝ) : ℂ) * R.Z := by
    apply mul_left_cancel₀ h1αc
    rw [hmaster, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ β h1α]
  refine ⟨hraw, ?_, ?_⟩
  · intro hZ
    unfold firstMoment
    rw [Regulator.average, LinearMap.smul_apply, smul_eq_mul, hraw, ← mul_assoc,
      mul_comm R.Z⁻¹, mul_assoc, inv_mul_cancel₀ hZ, mul_one]
  · intro hZ
    unfold firstMoment
    rw [Regulator.average, LinearMap.smul_apply, smul_eq_mul, hZ, inv_zero, zero_mul]

/-- Impossibility of a nonzero pure shift law (`α = 1, β ≠ 0`) for any continuous real charge
on `Grid n`: because `pull s b` preserves the probability measure `prior su n`,
`∀ᵐ U ∂prior su n, Q (pull s b U) = Q U + β` forces `β = 0` (independent of `R.Z` and
`R.gaugeRate`). -/
theorem shift_constant_eq_zero_of_ae (s : Signed) (b : Site n)
    (Q : C(Grid n, ℝ)) (β : ℝ)
    (hshift : ∀ᵐ U ∂prior su n, Q (pull s b U) = Q U + β) :
    β = 0 := by
  have hint_Q : Integrable Q (prior su n) :=
    Q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_c : Integrable (fun _ : Grid n => β) (prior su n) := integrable_const β
  have hpull : (∫ U : Grid n, Q (pull s b U) ∂prior su n) = ∫ U : Grid n, Q U ∂prior su n :=
    integral_pull_continuous s b Q.continuous
  have hadd :
      (∫ U : Grid n, Q (pull s b U) ∂prior su n) =
        (∫ U : Grid n, Q U ∂prior su n) + β := by
    rw [integral_congr_ae hshift, integral_add hint_Q hint_c, integral_const]
    simp
  linarith

/-- Rigidity for `|α| ≠ 1`: because `prior su n` is a `Measure.IsOpenPosMeasure` preserved by
`pull s b` and `Q : C(Grid n, ℝ)` is continuous, any pointwise affine law
`∀ U, Q (pull s b U) = α * Q U + β` with `|α| ≠ 1` forces `Q` to be identically constant
`Q U = β / (1 - α)` everywhere on `Grid n`. Hence, among pointwise affine laws on `Grid n`,
only `|α| = 1` (`α = 1` or `α = -1`) is not forced to be identically constant. -/
theorem charge_const_of_abs_ne_one (s : Signed) (b : Site n)
    (Q : C(Grid n, ℝ)) (α β : ℝ) (habs : |α| ≠ 1)
    (haff : ∀ U : Grid n, Q (pull s b U) = α * Q U + β) :
    ∀ U : Grid n, Q U = β / (1 - α) := by
  have hα : α ≠ 1 := by
    intro h
    apply habs
    rw [h, abs_one]
  have h1α : (1 - α : ℝ) ≠ 0 := sub_ne_zero.mpr hα.symm
  let c : ℝ := β / (1 - α)
  let g : Grid n → ℝ := fun U => |Q U - c|
  have hg_cont : Continuous g := (Q.continuous.sub continuous_const).abs
  have hg_nonneg : ∀ U : Grid n, 0 ≤ g U := fun U => abs_nonneg _
  have hg_int : Integrable g (prior su n) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_pull : ∀ U : Grid n, g (pull s b U) = |α| * g U := fun U => by
    dsimp only [g, c]
    have hsub : Q (pull s b U) - β / (1 - α) = α * (Q U - β / (1 - α)) := by
      rw [haff U]
      field_simp [h1α]
      ring
    rw [hsub, abs_mul]
  have hint_eq : (∫ U : Grid n, g U ∂prior su n) = |α| * (∫ U : Grid n, g U ∂prior su n) := by
    have h1 := integral_pull_continuous s b hg_cont
    have h2 : (∫ U : Grid n, g (pull s b U) ∂prior su n) = |α| * ∫ U : Grid n, g U ∂prior su n := by
      simp_rw [hg_pull]
      exact integral_const_mul |α| g
    linarith
  have hint0 : ∫ U : Grid n, g U ∂prior su n = 0 := by
    have hsub : (1 - |α|) * ∫ U : Grid n, g U ∂prior su n = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr habs.symm)
  have hsupp_zero : prior su n (Function.support g) = 0 := by
    by_contra hne
    have hpos : 0 < prior su n (Function.support g) := pos_iff_ne_zero.mpr hne
    have hipos : 0 < ∫ U : Grid n, g U ∂prior su n :=
      (integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr hpos
    linarith
  have hopen : IsOpen (Function.support g) := isOpen_ne_fun hg_cont continuous_const
  haveI : Measure.IsOpenPosMeasure (prior su n) := by
    unfold prior
    infer_instance
  intro U
  have hgU0 : g U = 0 := by
    by_contra hne
    have hpos : 0 < prior su n (Function.support g) :=
      hopen.measure_pos (prior su n) ⟨U, hne⟩
    exact hpos.ne' hsupp_zero
  exact sub_eq_zero.mp (abs_eq_zero.mp hgU0)

/-- Reflection along a single axis (`Signed.mirror a`) with zero translation is an involution
on `Grid n`: `pull (Signed.mirror a) 0 (pull (Signed.mirror a) 0 U) = U`. -/
theorem pull_mirror_involutive (a : Axis) (U : Grid n) :
    pull (Signed.mirror a) (0 : Site n) (pull (Signed.mirror a) (0 : Site n) U) = U := by
  rw [pull_pull]
  have hsq : Signed.mirror a * Signed.mirror a = 1 := by
    refine Signed.ext rfl ?_
    funext i
    simp [Signed.mirror, Signed.mul_flip]
  have haff : affine (Signed.mirror a) (0 : Site n) (0 : Site n) = 0 := by
    simp [affine]
  rw [hsq, haff, pull_id]

/-- Explicit odd-charge construction: for any axis `a : Axis` and any continuous
`f : C(Grid n, ℝ)`, the mirror-antisymmetrized continuous charge
`Q := f - pullCharge (Signed.mirror a) 0 f` obeys `Q (pull (Signed.mirror a) 0 U) = -Q U`
for all `U`, hence has `R.raw (chargeInsertion Q) = 0` and `firstMoment R Q = 0`. -/
theorem mirror_antisymmetrized_charge_firstMoment_zero (R : Regulator n F) (a : Axis)
    (f : C(Grid n, ℝ)) :
    let Q : C(Grid n, ℝ) := f - pullCharge (Signed.mirror a) (0 : Site n) f
    (∀ U : Grid n, Q (pull (Signed.mirror a) (0 : Site n) U) = -Q U) ∧
    R.raw (chargeInsertion Q) = 0 ∧
    firstMoment R Q = 0 := by
  intro Q
  have hodd : ∀ U : Grid n, Q (pull (Signed.mirror a) (0 : Site n) U) = -Q U := fun U => by
    simp only [Q, ContinuousMap.sub_apply, pullCharge_apply, pull_mirror_involutive]
    ring
  have ⟨hraw, hm1, _⟩ := firstMoment_and_curvature_of_odd R (Signed.mirror a) (0 : Site n) Q hodd
  exact ⟨hodd, hraw, hm1⟩

/-- Invariance (`α = 1, β = 0`) places no constraint on `firstMoment R Q`: for any regulator `R`
with `hZ : R.Z ≠ 0` and any real number `c : ℝ`, the constant continuous charge
`Q := ContinuousMap.const _ c` is invariant under every signed lattice map `pull s b` and
achieves `firstMoment R Q = (c : ℂ)`. -/
theorem invariant_charge_unconstrained (R : Regulator n F) (hZ : R.Z ≠ 0) (c : ℝ) :
    let Q : C(Grid n, ℝ) := ContinuousMap.const _ c
    (∀ (s : Signed) (b : Site n) (U : Grid n), Q (pull s b U) = Q U) ∧
    firstMoment R Q = (c : ℂ) := by
  intro Q
  refine ⟨fun _ _ _ => rfl, ?_⟩
  have hcharge : chargeInsertion (F := F) Q = (c : ℂ) • (1 : YM.QCD.Lat.Insertion n F) := by
    ext U
    rfl
  unfold firstMoment
  rw [hcharge, map_smul, R.average_one hZ, smul_eq_mul, mul_one]

end FirstMoment

/-! ## 3. Signed upstream provenance record -/

/-- Pinned upstream declarations cited and used in `T002_13`. -/
def t002_13_sources : LeanProvenance where
  localDecl := ``firstMoment_and_curvature_of_odd
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average_one },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.bare },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.bare_pull },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.Wilson.Symmetry, declaration := ``YM.Wilson.prior_pull },
    { moduleName := `YM.Wilson.Symmetry, declaration := ``YM.Wilson.continuous_pull },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.bareD },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.singleHop },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.onSpin },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.lo },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.hi },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.gamma },
    { moduleName := `YM.QCD.Revolve.Pin, declaration := ``YM.QCD.Revolve.Swing },
    { moduleName := `YM.QCD.Revolve.Pin, declaration := ``YM.QCD.Revolve.Swing.goes },
    { moduleName := `YM.QCD.Revolve.Shade, declaration := ``YM.QCD.Revolve.Glare },
    { moduleName := `YM.QCD.Revolve.Shade, declaration := ``YM.QCD.Revolve.shades },
    { moduleName := `YM.QCD.Revolve.Wrap, declaration := ``YM.QCD.Revolve.hues },
    { moduleName := `YM.QCD.Revolve.Wrap, declaration := ``YM.QCD.Revolve.colour_wheel },
    { moduleName := `YM.QCD.Revolve.Wrap, declaration := ``YM.QCD.Revolve.hue_march },
    { moduleName := `YM.QCD.Revolve.Wrap, declaration := ``YM.QCD.Revolve.hue_gamma },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.pull },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.pull_id },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.pull_pull },
    { moduleName := `YM.Space.Index, declaration := ``YM.Signed.mirror }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_13_sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_13
