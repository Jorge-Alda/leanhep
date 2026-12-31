/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# T002-21: Signs of the six-flavor gauge weight for pairwise distinct bare masses

Consults `YM.Massive.Regulator.gaugeRate`, `YM.Massive.Regulator.Z`,
`YM.Massive.Regulator.partition`, `YM.Massive.Regulator.Z_real`, and
`YM.Massive.Regulator.continuous_gaugeRate` in `YM.Massive.Finite.Core`,
`YM.QCD.Lat.det_sign`, `YM.QCD.Lat.det_strict`, `YM.QCD.Lat.realD`, and `YM.QCD.Lat.bareD`
in `YM.QCD.Lattice.Coercion` / `YM.QCD.Lattice.Stencil`, `YM.Wilson.bare_pos` in
`YM.Wilson.Law`, and `YM.Massive.Sequence.Path.separate` / `YM.Massive.Run.regulator` /
`YM.Massive.Run.Actual` in `YM.Massive.Target.Tower`.

Replaces the flavor-pairing hypothesis of `T002-03` by pairwise distinct bare masses
(`Function.Injective R.m`, matching `YM.Massive.Sequence.Path.separate`), and determines the
signs taken by `R.gaugeRate U` and the consequences for `R.Z` across **all** finite lattice
sides `n : YM.Lattice.Side` (`n.val ≥ 1`, both even and odd, covering in particular all
`Sequence.Path` sides with `Even n.val ∧ 4 ≤ n.val`), all seam locations `t : Site n`, and
all couplings `β : ℝ`:

1. **Spectral sign domain and `m = 0` kernel (Section 1 — all `n : Side`):**
   - Outside `(-8, 0)` every single-flavor determinant is nonnegative (`m ≤ -8` or `0 ≤ m`)
     and strictly positive for `m < -8` or `0 < m` (`det_pos_of_lt_neg_eight`,
     `det_nonneg_of_le_neg_eight`, `neg_det_implies_mem_Ioo`). Hence negative determinants
     can occur only when `m ∈ (-8, 0)`.
   - Exact `m = 0` kernel characterization (`bareD_zero_mulVec_eq_zero_iff`):
     `bareD t U 0 *ᵥ v = 0 ↔ ∀ a : Axis, shift t U a *ᵥ v = v`.
   - At the flat identity configuration `U = 1`, antiperiodic seams force `(shift t 1 0)^n = -1`,
     so `0 < (bareD t 1 0).det.re` for all `n : Side` and `t : Site n` (`det_bareD_one_zero_pos`).
   - At the explicit seam-twisted flat configuration `zeroModeConfig t` (placing
     `diag(-1, -1, 1) ∈ SU(3)` on seam links `x a + 1 = t a` and `1` elsewhere), the constant
     color-0 mode lies in the kernel, so `(bareD t (zeroModeConfig t) 0).det.re = 0` for all
     `n : Side` and `t : Site n` (`det_bareD_zeroModeConfig_zero`).

2. **Case A — Nonnegative bare masses (`∀ i, 0 ≤ R.m i`) (Section 2 — all `n : Side`):**
   - `∀ U, 0 ≤ R.gaugeRate U` (`gaugeRate_nonneg_of_nonneg`) and `0 < R.gaugeRate 1`
     (`gaugeRate_one_pos_of_nonneg`), holding with or without `Function.Injective R.m`.
   - If `∀ i, 0 < R.m i`, then `∀ U, 0 < R.gaugeRate U` (`gaugeRate_pos_of_pos`).
   - If `∃ i, R.m i = 0`, then `R.gaugeRate (zeroModeConfig R.t) = 0`
     (`gaugeRate_zeroModeConfig_eq_zero`); under `Function.Injective R.m` at most one flavor
     vanishes, and `R.gaugeRate` achieves both `> 0` and `= 0` (never `< 0`).
   - **Partition function:** For every `n : Side`, `β : ℝ`, `t : Site n`, and every
     `R : Regulator n 6` with `∀ i, 0 ≤ R.m i` (even when one mass equals `0`), continuity of
     `R.gaugeRate`, `0 < R.gaugeRate 1`, and `IsOpenPosMeasure (prior su n)` yield
     `0 < R.Z.re`, `R.Z ≠ 0`, and `(0 : ℂ) < R.Z` (`partition_re_pos_of_nonneg`,
     `gaugeRate_nonneg_signs_summary`).

3. **Unitary seam-DFT factorization for constant configurations (Section 3 — all `n : Side`):**
   - Constructs the unitary matrix `dftSeam n t` diagonalizing every constant `SU(3)`
     configuration across `Site n`, yielding
     `(bareD t (fun e => U_ax e.2) m).det = ∏ k : Site n, (blockD n U_ax k m).det`
     (`det_bareD_const_eq_prod`).
   - For any diagonal `SU(3)` constant configuration, each `(k, c)` `4 × 4` spinor block has
     determinant `((M^2 + ∑_a s_a^2)^2 : ℂ)` (`det_dirac_four`, `det_blockD_diagonal`).
   - Instantiating on `alwaysPosConfig n` (`diag(exp(i π/(4n)), exp(i π/(4n)), exp(-i π/(2n)))`),
     `0 < (bareD t (alwaysPosConfig n) m).det.re` for **all** `n : Side`, `t : Site n`, and
     **all** `m : ℝ` (`det_bareD_alwaysPosConfig_pos`). Consequently, whenever all six masses
     satisfy `R.m i ≤ -8 ∨ 0 ≤ R.m i`, `∀ U, 0 ≤ R.gaugeRate U`, `0 < R.Z.re`, `R.Z ≠ 0`, and
     `(0 : ℂ) < R.Z` (`partition_re_pos_of_outside_Ioo`).

4. **Case B — General real injective bare masses (Section 4 — explicit `n = 1` witness and
   uniform lift to all `n : Side`, including all `Sequence.Path` sides):**
   - Defines the continuous 1-parameter `SU(3)` family `W_config n θ` for every `n : Side`
     and `θ : ℝ`.
   - **Explicit `n = 1` witness (`θ = π / 2`, entries in `{0, ±1, i}`):**
     For every `t : Site 1` and `m : ℝ`,
     `(bareD t (W_config 1 (Real.pi / 2)) m).det = ((m + 4) * (m + 6)^5 * ((m + 5)^2 + 3)^2 * ((m + 5)^2 + 7) : ℂ)`
     (`det_bareD_side_one_witness_poly`), giving
     `(bareD t (W_config 1 (Real.pi / 2)) (-5)).det.re = -63 < 0`
     (`det_bareD_side_one_witness_neg_five`).
   - **Exact `n = 1` sign dichotomy (`exists_neg_gaugeRate_iff_on_side_one`):**
     For `n = 1`, any `R : Regulator 1 6` with `Function.Injective R.m`,
     `(∃ U : Grid 1, R.gaugeRate U < 0) ↔ (∃ i : Flavor 6, -8 < R.m i ∧ R.m i < 0)`.
   - **All lattice sides `n : Side` (`exists_all_three_signs_of_injective_all_sides`):**
     Using the `1 ⊕ 2 ⊕ 2 ⊕ 7` block decomposition of the `k = 0` block of `W_config n θ` and
     strict positivity of the product of the `k ≠ 0` block determinants near `(θ, m) = (0, 0)`,
     proves that for **every** `n : Side` (`n.val ≥ 1`, both even and odd), every `t : Site n`,
     and every `β : ℝ`, there exists an injective `m : Flavor 6 → ℝ` such that `R.gaugeRate`
     (for `R := ⟨β, t, m⟩`) takes all three signs on `Grid n`:
     `∃ U_neg, R.gaugeRate U_neg < 0`, `∃ U_zero, R.gaugeRate U_zero = 0` (via 1D
     intermediate value theorem on `θ ↦ R.gaugeRate (W_config n θ)`), and
     `∃ U_pos, 0 < R.gaugeRate U_pos`.

5. **Consequences for `Sequence.Path.separate` and `R.Z` (Section 5):**
   - `Function.Injective R.m` (the bare-mass separation hypothesis of `Sequence.Path.separate`)
     does **not** force `∀ U, 0 ≤ R.gaugeRate U` on any lattice side `n : Side`, including all
     even sides `n.val ≥ 4` along a `Sequence.Path` (`separate_does_not_force_nonneg_gaugeRate`).
   - Along any `C : Sequence` satisfying `C.Path βRef ε`, for every `i : ℕ`, the UV regulator
     `(C.A i).regulator : Regulator (C.S.side (C.R i) (C.N i)) 6` satisfies both
     `Function.Injective (C.A i).regulator.m` (from `Sequence.Path.separate`) and
     `0 < (C.A i).regulator.Z` (from `Run.Actual.normal` and `Run.Actual.start`, not derived from
     `separate` alone) (`sequence_path_regulator_properties`).
   - Sign-changing `R.gaugeRate` does NOT automatically force `R.Z.re ≤ 0`: for every `n : Side`,
     `t : Site n`, `β : ℝ`, there exists an injective `m` with `-8 < m 0 ∧ m 0 < 0` where
     `R.gaugeRate` takes negative, zero, and positive values AND `0 < R.Z.re` still holds
     (`exists_sign_changing_gaugeRate_with_pos_partition`).
   - Conversely, replacing `Wilson.bare R.β` by an arbitrary continuous strictly positive weight
     `w : Grid n → ℝ` allows `∫ U, w U * ∏ i, (bareD t U (m i)).det.re ∂prior su n < 0`
     (`exists_neg_weighted_integral`), so injectivity of `m` plus positivity of a generic gauge
     weight cannot force positivity of the integral. Whether `R.Z.re ≤ 0` can occur for the
     specific Wilson plaquette weight `Wilson.bare R.β` at some injective `m : Flavor 6 → ℝ` is
     **not** decided in this file.

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_21

open Finset Function MeasureTheory Topology
open YM YM.Lattice YM.Wilson YM.QCD YM.QCD.Lat YM.Massive
open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator ComplexOrder

/-! ## 1. Spectral sign domain outside `(-8, 0)` and exact `m = 0` kernel -/

section SignDomainAndKernel

variable {n : Side}

/-- `Fintype.card (Row n) = 12 * n.val ^ 4`, which is always even. -/
theorem even_card_row (n : Side) : Even (Fintype.card (Row n)) := by
  have hcard : Fintype.card (Row n) = n.val ^ 4 * 12 := by
    simp [Row, Fiber, Pinor, Hue]
  rw [hcard]
  exact ⟨n.val ^ 4 * 6, by ring⟩

/-- Determinant of `-bareD t U m` equals that of `bareD t U m` because `Row n` has even cardinality. -/
theorem det_neg_bareD (t : Site n) (U : Grid n) (m : ℝ) :
    (-bareD t U m).det = (bareD t U m).det := by
  rw [Matrix.det_neg, (even_card_row n).neg_one_pow, one_mul]

/-- Coercivity floor for `-bareD t U m`: `Cost.Floor (-m - 8) (-bareD t U m)`. -/
theorem floor_neg_bareD (t : Site n) (U : Grid n) (m : ℝ) :
    Cost.Floor (-m - 8) (-bareD t U m) := by
  intro x
  have hform : Cost.form (-bareD t U m) x = -Cost.form (bareD t U m) x := by
    have h1 : -bareD t U m = ((-1 : ℝ) : ℂ) • bareD t U m := by simp
    rw [h1, Cost.real_form]
    ring
  rw [hform, realpart]
  have hdiff : ∀ a : Axis, ‖diff t U a x‖ ^ 2 / 2 ≤ 2 * ‖x‖ ^ 2 := fun a => by
    unfold diff
    have hshift : ‖Cost.op (shift t U a) x‖ = ‖x‖ :=
      Cost.unitary_moves (shift t U a) (shift_u t U a) x
    have hle : ‖Cost.op (1 - shift t U a) x‖ ≤ 2 * ‖x‖ := by
      rw [map_sub, map_one, sub_apply, one_apply_eq_self]
      calc ‖x - Cost.op (shift t U a) x‖ ≤ ‖x‖ + ‖Cost.op (shift t U a) x‖ := norm_sub_le _ _
        _ = 2 * ‖x‖ := by rw [hshift]; ring
    have hsq : ‖Cost.op (1 - shift t U a) x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith
  have hsum : ∑ a : Axis, ‖diff t U a x‖ ^ 2 / 2 ≤ 8 * ‖x‖ ^ 2 := by
    calc ∑ a : Axis, ‖diff t U a x‖ ^ 2 / 2
        ≤ ∑ _a : Axis, (2 * ‖x‖ ^ 2) := Finset.sum_le_sum fun a _ => hdiff a
      _ = 8 * ‖x‖ ^ 2 := by simp [Axis]; ring
  linarith

/-- `-bareD t U m` satisfies the same `γ₅`-chirality relation as `bareD t U m`. -/
theorem chiral_neg_bareD (t : Site n) (U : Grid n) (m : ℝ) :
    Cost.Chiral (chirality n) (-bareD t U m) := by
  have h := Cost.gradient chi_sq (gamma5 t U m) (-1) 0
  simpa using h

/-- Strict positivity of `(bareD t U m).det.re` for every `m < -8`, every `n : Side`, `t`, `U`. -/
theorem det_pos_of_lt_neg_eight (t : Site n) (U : Grid n) {m : ℝ} (hm : m < -8) :
    0 < (bareD t U m).det.re := by
  have hpos := Cost.det_pos chi_sq (chiral_neg_bareD t U m) (show 0 < -m - 8 by linarith)
    (floor_neg_bareD t U m)
  rwa [det_neg_bareD] at hpos

/-- Nonnegativity of `(bareD t U m).det.re` for every `m ≤ -8`, every `n : Side`, `t`, `U`. -/
theorem det_nonneg_of_le_neg_eight (t : Site n) (U : Grid n) {m : ℝ} (hm : m ≤ -8) :
    0 ≤ (bareD t U m).det.re := by
  have hnn := Cost.det_closed chi_sq (chiral_neg_bareD t U m)
    ((floor_neg_bareD t U m).lower (by linarith))
  rwa [det_neg_bareD] at hnn

/-- A strictly negative single-flavor determinant `(bareD t U m).det.re < 0` can occur ONLY for
bare mass `m ∈ (-8, 0)` (all `n : Side`, `t`, `U`). -/
theorem neg_det_implies_mem_Ioo (t : Site n) (U : Grid n) {m : ℝ}
    (hneg : (bareD t U m).det.re < 0) :
    -8 < m ∧ m < 0 := by
  constructor
  · by_contra hle
    push Not at hle
    linarith [det_nonneg_of_le_neg_eight t U hle]
  · by_contra hge
    push Not at hge
    linarith [det_sign t U hge]

/-- Exact kernel characterization at `m = 0` (all `n : Side`, `t`, `U`):
`bareD t U 0 *ᵥ v = 0 ↔ ∀ a : Axis, shift t U a *ᵥ v = v`. -/
theorem bareD_zero_mulVec_eq_zero_iff (t : Site n) (U : Grid n) (v : Row n → ℂ) :
    bareD t U 0 *ᵥ v = 0 ↔ ∀ a : Axis, shift t U a *ᵥ v = v := by
  let x : Cost.Vec (Row n) := WithLp.toLp 2 v
  constructor
  · intro hv a
    have h0 : Cost.op (bareD t U 0) x = 0 := by
      ext i; exact congr_fun hv i
    have hform : Cost.form (bareD t U 0) x = 0 := by
      simp [Cost.form, h0]
    rw [realpart, zero_mul, zero_add] at hform
    have hterm : ‖diff t U a x‖ ^ 2 / 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by positivity).mp hform a (Finset.mem_univ a)
    have hdiff0 : diff t U a x = 0 := by
      have hsq0 : ‖diff t U a x‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hvec : (1 - shift t U a) *ᵥ v = 0 := by
      ext i; exact congr_fun (congrArg WithLp.ofLp hdiff0) i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hvec
    exact hvec.symm
  · intro hshift
    have hstar : ∀ a : Axis, star (shift t U a) *ᵥ v = v := fun a => by
      calc star (shift t U a) *ᵥ v = star (shift t U a) *ᵥ (shift t U a *ᵥ v) := by rw [hshift a]
        _ = (star (shift t U a) * shift t U a) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = (1 : Sheet n) *ᵥ v := by rw [(shift_u t U a).1]
        _ = v := Matrix.one_mulVec v
    have hhop : ∀ a : Axis, singleHop t U a *ᵥ v = v := fun a => by
      unfold singleHop
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hshift a, hstar a,
        ← Matrix.add_mulVec, on_spin_add, projectors, on_spin_one, Matrix.one_mulVec]
    unfold bareD
    rw [Complex.ofReal_zero, zero_smul, zero_add]
    have hsum : ∀ s : Finset Axis,
        (∑ a ∈ s, (1 - singleHop t U a)) *ᵥ v = ∑ a ∈ s, (1 - singleHop t U a) *ᵥ v := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]
    rw [hsum]
    apply Finset.sum_eq_zero
    intro a _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hhop a, sub_self]

/-- Helper for iterating `shift t 1 0` on `Row n`: shifting `k` times along axis `0` multiplies
by the product of seam signs along the `k` traversed links. -/
theorem shift_one_pow_mulVec (t : Site n) (v : Row n → ℂ) (k : ℕ) (x : Site n) (f : Fiber) :
    ((shift t 1 0 ^ k) *ᵥ v) (x, f) =
      (∏ j ∈ Finset.range k, seam t (x + j • step 0) 0) * v (x + k • step 0, f) := by
  induction k generalizing x with
  | zero =>
    simp [Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hstep : (shift t 1 0 *ᵥ ((shift t 1 0 ^ k) *ᵥ v)) (x, f) =
        seam t x 0 * ((shift t 1 0 ^ k) *ᵥ v) (x + step 0, f) := by
      rw [shift, ride_vec]
      have hthr : thread t 1 0 x = seam t x 0 • (1 : Mat) := by
        unfold thread colour
        rfl
      have htouch : touch (thread t 1 0 x) = seam t x 0 • (1 : Bundle) := by
        rw [hthr, touch, Matrix.kronecker_smul, Matrix.one_kronecker_one]
      rw [htouch, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hstep, ih (x + step 0)]
    have hprod : seam t x 0 * ∏ j ∈ Finset.range k, seam t (x + step 0 + j • step 0) 0 =
        ∏ j ∈ Finset.range (k + 1), seam t (x + j • step 0) 0 := by
      rw [Finset.prod_range_succ']
      simp only [zero_smul, add_zero, mul_comm (seam t x 0)]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      rw [add_assoc, succ_nsmul']
    have hadd : x + step 0 + k • step 0 = x + (k + 1) • step 0 := by
      rw [add_assoc, succ_nsmul']
    rw [← mul_assoc, hprod, hadd]

/-- Product of the `n.val` seam signs along a full loop in axis `0` is always `-1` (for every
`n : Side` and every `t, x : Site n`). -/
theorem prod_seam_loop (t x : Site n) :
    (∏ j ∈ Finset.range n.val, seam t (x + j • step 0) 0) = -1 := by
  haveI : NeZero n.val := ⟨n.pos.ne'⟩
  let j₀ : ℕ := (t 0 - x 0 - 1 : Per n).val
  have hj₀_mem : j₀ ∈ Finset.range n.val := Finset.mem_range.mpr (ZMod.val_lt _)
  have hhit : ∀ j ∈ Finset.range n.val,
      (x + j • step (S := Per n) 0) 0 + 1 = t 0 ↔ j = j₀ := fun j hj => by
    have hj_lt : j < n.val := Finset.mem_range.mp hj
    have hval : (x + j • step (S := Per n) 0) 0 = x 0 + (j : Per n) := by
      simp [step_apply]
    rw [hval]
    constructor
    · intro h
      have heq : (j : Per n) = t 0 - x 0 - 1 := by
        rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
        linear_combination h
      have h1 : ((j : Per n)).val = j := ZMod.val_natCast_of_lt hj_lt
      rw [← h1, heq]
    · intro h
      subst h
      simp only [j₀, ZMod.natCast_zmod_val]
      ring
  rw [Finset.prod_eq_single j₀]
  · unfold seam
    rw [if_pos ((hhit j₀ hj₀_mem).mpr rfl)]
  · intro j hj hne
    unfold seam
    rw [if_neg (fun hc => hne ((hhit j hj).mp hc))]
  · intro hnot; exact absurd hj₀_mem hnot

/-- Strict positivity of `(bareD t 1 0).det.re` at the flat identity configuration `1 : Grid n`
for **every** lattice side `n : Side` and **every** `t : Site n`. -/
theorem det_bareD_one_zero_pos (t : Site n) : 0 < (bareD t 1 0).det.re := by
  have hne : (bareD t 1 0).det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hshift := (bareD_zero_mulVec_eq_zero_iff t 1 v).mp hv0 0
    have hpow : ∀ k : ℕ, (shift t 1 0 ^ k) *ᵥ v = v := fun k => by
      induction k with
      | zero => simp [Matrix.one_mulVec]
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hshift]
    have hv_zero : v = 0 := by
      funext ⟨x, f⟩
      have h1 := congr_fun (hpow n.val) (x, f)
      rw [shift_one_pow_mulVec, prod_seam_loop] at h1
      have hstep_n : x + n.val • step (S := Per n) 0 = x := by
        ext a
        simp only [Pi.add_apply, Pi.smul_apply]
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero]
      rw [hstep_n] at h1
      have h2 : v (x, f) + v (x, f) = 0 := by linear_combination -h1
      have h3 : (2 : ℂ) * v (x, f) = 0 := by linear_combination h2
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    exact hv_ne hv_zero
  have hnn : 0 ≤ (bareD t 1 0).det.re := det_sign t 1 (le_refl 0)
  have hre_ne : (bareD t 1 0).det.re ≠ 0 := by
    intro hre0
    apply hne
    rw [← realD, hre0, Complex.ofReal_zero]
  exact lt_of_le_of_ne hnn (Ne.symm hre_ne)

/-- Diagonal `SU(3)` matrix `diag(-1, -1, 1)` used to cancel the antiperiodic fermion seam on
color channel `0` (and `1`). -/
def diagNegNegOneMat : Mat := Matrix.diagonal ![-1, -1, 1]

/-- `diagNegNegOneMat` as an element of `su.El` (`SU(3)`). -/
def diagNegNegOne : su.El :=
  ⟨⟨diagNegNegOneMat, by
    rw [Matrix.mem_unitaryGroup_iff]
    change (diagNegNegOneMat * star diagNegNegOneMat : Mat) = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagNegNegOneMat, Matrix.mul_apply, Fin.sum_univ_three]⟩,
   by
    change diagNegNegOneMat.det = 1
    rw [diagNegNegOneMat, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num [Matrix.cons_val_two]⟩

/-- Explicit seam-twisted flat configuration on any `n : Side`: places `diag(-1, -1, 1) ∈ SU(3)`
on every seam link `x a + 1 = t a` and `1` elsewhere. -/
def zeroModeConfig (t : Site n) : Grid n :=
  fun e => if e.1 e.2 + 1 = t e.2 then diagNegNegOne else 1

/-- At `m = 0`, `bareD t (zeroModeConfig t) 0` has determinant `0` for **every** `n : Side`
and **every** `t : Site n`. -/
theorem det_bareD_zeroModeConfig_zero (t : Site n) :
    (bareD t (zeroModeConfig t) 0).det.re = 0 := by
  let v : Row n → ℂ := fun r => if r.2 = ((0, 0), 0) then 1 else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 (0, ((0, 0), 0))
    simp [v] at h1
  have hshift : ∀ a : Axis, shift t (zeroModeConfig t) a *ᵥ v = v := fun a => by
    funext ⟨x, ⟨p, c⟩⟩
    rw [shift, ride_vec]
    have hthr0 : (thread t (zeroModeConfig t) a x) c 0 = if c = 0 then 1 else 0 := by
      unfold thread seam zeroModeConfig colour
      by_cases h : x a + 1 = t a
      · rw [if_pos h, if_pos h]
        fin_cases c <;> simp [diagNegNegOne, diagNegNegOneMat, Gauge.mat]
      · rw [if_neg h, if_neg h]
        change (1 : ℂ) * (1 : Mat) c 0 = _
        rw [one_mul, Matrix.one_apply]
    rw [Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type (f := fun f : Fiber =>
        touch (thread t (zeroModeConfig t) a x) (p, c) f * v (forward a x, f))]
    rw [Finset.sum_eq_single ((0, 0) : Pinor)]
    · rw [Finset.sum_eq_single (0 : Hue)]
      · simp only [v, touch, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, hthr0]
        by_cases hp : p = (0, 0) <;> by_cases hc : c = 0 <;> simp [hp, hc]
      · intro c' _ hc'; simp [v, hc']
      · simp
    · intro p' _ hp'; refine Finset.sum_eq_zero fun c' _ => ?_; simp [v, hp']
    · simp
  have hv0 : bareD t (zeroModeConfig t) 0 *ᵥ v = 0 :=
    (bareD_zero_mulVec_eq_zero_iff t (zeroModeConfig t) v).mpr hshift
  have hdet0 : (bareD t (zeroModeConfig t) 0).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv0⟩
  rw [hdet0, Complex.zero_re]

end SignDomainAndKernel

/-! ## 2. Case A: Nonnegative bare masses (`∀ i, 0 ≤ R.m i`) on all lattice sides -/

section NonnegativeMasses

variable {n : Side}

/-- Every nonnegative bare-mass assignment yields a pointwise nonnegative gauge weight
(all `n : Side`, with or without injectivity). -/
theorem gaugeRate_nonneg_of_nonneg (R : Regulator n 6) (hm : ∀ i : Flavor 6, 0 ≤ R.m i)
    (U : Grid n) :
    0 ≤ R.gaugeRate U :=
  mul_nonneg (bare_pos R.β U).le (Finset.prod_nonneg fun i _ => det_sign R.t U (hm i))

/-- Every strictly positive bare-mass assignment yields a strictly positive gauge weight at
every configuration `U : Grid n` (all `n : Side`). -/
theorem gaugeRate_pos_of_pos (R : Regulator n 6) (hm : ∀ i : Flavor 6, 0 < R.m i)
    (U : Grid n) :
    0 < R.gaugeRate U :=
  mul_pos (bare_pos R.β U) (Finset.prod_pos fun i _ => det_strict R.t U (hm i))

/-- For any nonnegative bare-mass assignment (even if some masses equal `0`), the gauge weight
is strictly positive at the identity configuration `1 : Grid n` (all `n : Side`). -/
theorem gaugeRate_one_pos_of_nonneg (R : Regulator n 6) (hm : ∀ i : Flavor 6, 0 ≤ R.m i) :
    0 < R.gaugeRate 1 := by
  refine mul_pos (bare_pos R.β 1) (Finset.prod_pos fun i _ => ?_)
  rcases (hm i).eq_or_lt with h0 | hpos
  · rw [← h0]; exact det_bareD_one_zero_pos R.t
  · exact det_strict R.t 1 hpos

/-- Whenever some bare mass equals `0`, `R.gaugeRate` vanishes at `zeroModeConfig R.t`
(all `n : Side`). -/
theorem gaugeRate_zeroModeConfig_eq_zero (R : Regulator n 6) (h0 : ∃ i : Flavor 6, R.m i = 0) :
    R.gaugeRate (zeroModeConfig R.t) = 0 := by
  rcases h0 with ⟨i₀, hi₀⟩
  unfold Regulator.gaugeRate
  have hprod0 : (∏ i : Flavor 6, (bareD R.t (zeroModeConfig R.t) (R.m i)).det.re) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [hi₀]
    exact det_bareD_zeroModeConfig_zero R.t
  rw [hprod0, mul_zero]

/-- `prior su n` has full support (`IsOpenPosMeasure`), so any continuous nonnegative function on
`Grid n` that is strictly positive at some point has strictly positive integral. -/
theorem integral_pos_of_continuous_nonneg_of_pos_at {f : Grid n → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ U : Grid n, 0 ≤ f U)
    {U₀ : Grid n} (hpos : 0 < f U₀) :
    0 < ∫ U : Grid n, f U ∂prior su n := by
  haveI : Measure.IsOpenPosMeasure (prior su n) := by
    unfold prior
    infer_instance
  have hint : Integrable f (prior su n) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_pos_iff_support_of_nonneg hf_nn hint]
  have hopen : IsOpen {U : Grid n | 0 < f U} := isOpen_lt continuous_const hf_cont
  have hsub : {U : Grid n | 0 < f U} ⊆ Function.support f := fun U hU => ne_of_gt hU
  exact lt_of_lt_of_le (hopen.measure_pos (prior su n) ⟨U₀, hpos⟩) (measure_mono hsub)

/-- **Partition function positivity in Case A (all `n : Side`):**
For every `R : Regulator n 6` with nonnegative bare masses `∀ i, 0 ≤ R.m i` (even if one or more
masses vanish), `0 < R.Z.re`, `R.Z ≠ 0`, and `(0 : ℂ) < R.Z` in `ComplexOrder`. -/
theorem partition_re_pos_of_nonneg (R : Regulator n 6) (hm : ∀ i : Flavor 6, 0 ≤ R.m i) :
    0 < R.Z.re ∧ R.Z ≠ 0 ∧ (0 : ℂ) < R.Z := by
  have hre : 0 < R.Z.re := by
    rw [R.partition, Complex.ofReal_re]
    exact integral_pos_of_continuous_nonneg_of_pos_at R.continuous_gaugeRate
      (gaugeRate_nonneg_of_nonneg R hm) (gaugeRate_one_pos_of_nonneg R hm)
  have hne : R.Z ≠ 0 := fun h0 => hre.ne' (by rw [h0, Complex.zero_re])
  have hord : (0 : ℂ) < R.Z := by
    rw [R.Z_real, Complex.lt_def]
    exact ⟨by simpa using hre, by simp⟩
  exact ⟨hre, hne, hord⟩

/-- **Complete Case A summary (injective nonnegative bare masses on every lattice side `n : Side`):**
If `R : Regulator n 6` has `Function.Injective R.m` and `∀ i, 0 ≤ R.m i`:
1. `R.gaugeRate U ≥ 0` for all `U : Grid n`;
2. `R.gaugeRate 1 > 0` and `0 < R.Z.re`, `R.Z ≠ 0`, `(0 : ℂ) < R.Z`;
3. if `∀ i, 0 < R.m i`, then `R.gaugeRate U > 0` for every `U : Grid n`;
4. if `∃ i, R.m i = 0`, then the zero-mass flavor is unique (`∃! i, R.m i = 0`) and
   `R.gaugeRate` achieves `0` at `zeroModeConfig R.t` (as well as `> 0` at `1`, never `< 0`). -/
theorem gaugeRate_nonneg_signs_summary (R : Regulator n 6)
    (hinj : Injective R.m) (hm : ∀ i : Flavor 6, 0 ≤ R.m i) :
    (∀ U : Grid n, 0 ≤ R.gaugeRate U) ∧
    0 < R.gaugeRate 1 ∧
    (0 < R.Z.re ∧ R.Z ≠ 0 ∧ (0 : ℂ) < R.Z) ∧
    ((∀ i : Flavor 6, 0 < R.m i) → ∀ U : Grid n, 0 < R.gaugeRate U) ∧
    ((∃ i : Flavor 6, R.m i = 0) →
      (∃! i : Flavor 6, R.m i = 0) ∧ R.gaugeRate (zeroModeConfig R.t) = 0) := by
  refine ⟨gaugeRate_nonneg_of_nonneg R hm, gaugeRate_one_pos_of_nonneg R hm,
    partition_re_pos_of_nonneg R hm, fun hpos U => gaugeRate_pos_of_pos R hpos U, fun h0 => ?_⟩
  rcases h0 with ⟨i₀, hi₀⟩
  exact ⟨⟨i₀, hi₀, fun j hj => hinj (hj.trans hi₀.symm)⟩,
    gaugeRate_zeroModeConfig_eq_zero R ⟨i₀, hi₀⟩⟩

end NonnegativeMasses

/-! ## 3. Unitary seam-DFT factorization for constant configurations on all lattice sides -/

section SeamDFT

/-- 1D root-of-unity orthogonality on `ZMod n.val`:
`∑ r : ZMod n.val, exp (i * (2π / n) * (k₂.val - k₁.val) * r.val) = if k₁ = k₂ then n else 0`. -/
theorem sum_exp_zmod_ortho (n : Side) (k₁ k₂ : Per n) :
    (∑ r : Per n,
      Complex.exp (Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        (((k₂.val : ℂ) - (k₁.val : ℂ)) * (r.val : ℂ)))) =
      if k₁ = k₂ then (n.val : ℂ) else 0 := by
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast n.pos
  haveI : NeZero n.val := ⟨n.pos.ne'⟩
  let ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
    ((k₂.val : ℂ) - (k₁.val : ℂ)))
  have hsum_fin : (∑ r : Per n,
      Complex.exp (Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        (((k₂.val : ℂ) - (k₁.val : ℂ)) * (r.val : ℂ)))) =
      ∑ r ∈ Finset.range n.val, ω ^ r := by
    let e : Fin n.val ≃ Per n :=
      { toFun := fun r => (r.val : Per n)
        invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
        left_inv := fun r => Fin.ext (ZMod.val_natCast_of_lt r.isLt)
        right_inv := fun x => ZMod.natCast_zmod_val x }
    rw [← e.sum_comp, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hrval : (e r).val = r.val := ZMod.val_natCast_of_lt r.isLt
    rw [hrval, ← Complex.exp_nat_mul]
    congr 1; ring
  rw [hsum_fin]
  split_ifs with hk
  · subst hk
    have hω1 : ω = 1 := by simp [ω]
    simp [hω1]
  · have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have harg : (2 * Real.pi / (n.val : ℝ) : ℝ) * ((k₂.val : ℝ) - (k₁.val : ℝ)) =
          (m : ℝ) * (2 * Real.pi) := by
        have h' : Complex.I * (((2 * Real.pi / (n.val : ℝ) * ((k₂.val : ℝ) - (k₁.val : ℝ)) : ℝ) : ℂ)) =
            Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
          push_cast at hm ⊢
          linear_combination hm
        exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h')
      have hdiv : (k₂.val : ℝ) - (k₁.val : ℝ) = (m : ℝ) * (n.val : ℝ) := by
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have h1' : ((k₂.val : ℝ) - (k₁.val : ℝ)) / (n.val : ℝ) = (m : ℝ) := by
          have : (2 * Real.pi) * (((k₂.val : ℝ) - (k₁.val : ℝ)) / (n.val : ℝ)) =
              (2 * Real.pi) * (m : ℝ) := by
            linear_combination harg
          exact mul_left_cancel₀ h2pi this
        exact (div_eq_iff hn_pos.ne').mp h1'
      have hlt1 : (k₁.val : ℝ) < (n.val : ℝ) := by exact_mod_cast ZMod.val_lt k₁
      have hlt2 : (k₂.val : ℝ) < (n.val : ℝ) := by exact_mod_cast ZMod.val_lt k₂
      have hm_lt : |(m : ℝ)| < 1 := by
        have habs : |(k₂.val : ℝ) - (k₁.val : ℝ)| < (n.val : ℝ) := by
          rw [abs_lt]
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k₁.val, Nat.cast_nonneg (α := ℝ) k₂.val]
        rw [hdiv, abs_mul, abs_of_pos hn_pos] at habs
        exact (mul_lt_iff_lt_one_left hn_pos).mp habs
      have hm0 : m = 0 := by
        have hmint : |m| < 1 := by exact_mod_cast hm_lt
        rcases abs_lt.mp hmint with ⟨h1, h2⟩
        omega
      rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hdiv
      have hval_eq : k₂.val = k₁.val := by exact_mod_cast hdiv
      exact hk ((ZMod.val_injective n.val hval_eq).symm)
    have hω_pow : ω ^ n.val = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(k₂.val : ℤ) - (k₁.val : ℤ), ?_⟩
      have hn_ne : (n.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      push_cast
      field_simp [hn_ne]
    rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div]

/-- Unitary seam-adapted discrete Fourier matrix on `Site n` with seam at `t`. -/
noncomputable def dftSeam (n : Side) (t : Site n) : Matrix (Site n) (Site n) ℂ :=
  Matrix.of fun x k =>
    ((n.val : ℂ)⁻¹ ^ 2) *
      Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        ∑ b : Axis, ((2 * (k b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ))

/-- `star (dftSeam n t) * dftSeam n t = 1` for every `n : Side` and `t : Site n`. -/
theorem star_mul_dftSeam (n : Side) (t : Site n) :
    star (dftSeam n t) * dftSeam n t = 1 := by
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast n.pos
  have hn_ne : (n.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ x : Site n,
      (star (dftSeam n t)) k₁ x * dftSeam n t x k₂ =
        ((n.val : ℂ)⁻¹ ^ 4) *
          ∏ b : Axis, Complex.exp (Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
            (((k₂ b).val : ℂ) - ((k₁ b).val : ℂ)) * (((x b - t b).val : ℕ) : ℂ)) := fun x => by
    change star (dftSeam n t x k₁) * dftSeam n t x k₂ = _
    unfold dftSeam
    simp only [Matrix.of_apply, star_mul', star_pow, Complex.star_def, map_inv₀,
      Complex.conj_natCast, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_sum, Complex.conj_natCast]
    set E1 : ℂ := Complex.exp (-(Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
      ∑ b : Axis, ((2 * (k₁ b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ)))
    set E2 : ℂ := Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
      ∑ b : Axis, ((2 * (k₂ b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ))
    have harg1 :
        -Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
          ∑ b : Axis, ((2 * (k₁ b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ) =
        -(Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
          ∑ b : Axis, ((2 * (k₁ b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ)) := by
      ring
    have hrearr : (((n.val : ℂ)⁻¹) ^ 2 * E1) * (((n.val : ℂ)⁻¹) ^ 2 * E2) =
        ((n.val : ℂ)⁻¹) ^ 4 * (E1 * E2) := by ring
    rw [harg1]
    change (((n.val : ℂ)⁻¹) ^ 2 * E1) * (((n.val : ℂ)⁻¹) ^ 2 * E2) = _
    rw [hrearr]
    congr 1
    dsimp only [E1, E2]
    rw [← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    have h1 : ∀ b : Axis,
        -(Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
            (((2 * (k₁ b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ))) +
        Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
            (((2 * (k₂ b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ)) =
        Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
          (((k₂ b).val : ℂ) - ((k₁ b).val : ℂ)) * (((x b - t b).val : ℕ) : ℂ) :=
      fun b => by push_cast; ring
    have h2 : ∑ b : Axis,
        (-(Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
            (((2 * (k₁ b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ))) +
        Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
            (((2 * (k₂ b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ))) =
        ∑ b : Axis, Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
          (((k₂ b).val : ℂ) - ((k₁ b).val : ℂ)) * (((x b - t b).val : ℕ) : ℂ) :=
      Finset.sum_congr rfl fun b _ => h1 b
    have h3 : -(Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        ∑ b : Axis, ((2 * (k₁ b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ)) +
        Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        ∑ b : Axis, ((2 * (k₂ b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ) =
        ∑ b : Axis,
          (-(Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
              (((2 * (k₁ b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ))) +
          Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
              (((2 * (k₂ b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact h3.trans h2
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  let eshift : Site n ≃ Site n := Equiv.subRight t
  have hshift_sum :
      (∑ x : Site n, ∏ b : Axis, Complex.exp (Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        (((k₂ b).val : ℂ) - ((k₁ b).val : ℂ)) * (((x b - t b).val : ℕ) : ℂ))) =
      ∑ y : Site n, ∏ b : Axis, Complex.exp (Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        (((k₂ b).val : ℂ) - ((k₁ b).val : ℂ)) * ((y b).val : ℂ)) :=
    Equiv.sum_comp eshift (fun y : Site n =>
      ∏ b : Axis, Complex.exp (Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        (((k₂ b).val : ℂ) - ((k₁ b).val : ℂ)) * ((y b).val : ℂ)))
  rw [hshift_sum]
  rw [← Fintype.prod_sum (f := fun (b : Axis) (r : Per n) =>
    Complex.exp (Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
      (((k₂ b).val : ℂ) - ((k₁ b).val : ℂ)) * (r.val : ℂ)))]
  have hfactor : ∀ b : Axis,
      (∑ r : Per n, Complex.exp (Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        (((k₂ b).val : ℂ) - ((k₁ b).val : ℂ)) * (r.val : ℂ))) =
      if k₁ b = k₂ b then (n.val : ℂ) else 0 := fun b => by
    have h := sum_exp_zmod_ortho n (k₁ b) (k₂ b)
    simpa only [mul_assoc] using h
  simp_rw [hfactor]
  by_cases heq : k₁ = k₂
  · subst heq
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp [hn_ne]
  · rw [if_neg heq]
    obtain ⟨b, hb⟩ : ∃ b : Axis, k₁ b ≠ k₂ b := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    have hprod0 : (∏ a : Axis, if k₁ a = k₂ a then (n.val : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)
    rw [hprod0, mul_zero]

/-- `dftSeam n t * star (dftSeam n t) = 1`. -/
theorem dftSeam_mul_star (n : Side) (t : Site n) :
    dftSeam n t * star (dftSeam n t) = 1 :=
  mul_eq_one_comm.mp (star_mul_dftSeam n t)

/-- Phase eigenvalue `exp (i * (π / n) * (2 * (k a).val + 1))` of the antiperiodic shift on
momentum mode `k : Site n` along axis `a : Axis`. -/
noncomputable def modePhase (n : Side) (k : Site n) (a : Axis) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) * ((2 * (k a).val + 1 : ℕ) : ℂ))

/-- Exact seam-shift eigenfunction identity for `dftSeam n t`. -/
theorem seam_mul_dftSeam_step (n : Side) (t x k : Site n) (a : Axis) :
    seam t x a * dftSeam n t (x + step a) k = modePhase n k a * dftSeam n t x k := by
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast n.pos
  have hn_ne : (n.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  haveI : NeZero n.val := ⟨n.pos.ne'⟩
  unfold dftSeam modePhase
  simp only [Matrix.of_apply]
  have hcoord : ∀ b : Axis, b ≠ a → (x + step (S := Per n) a) b - t b = x b - t b := fun b hb => by
    simp [step_apply, hb]
  let y : Per n := x a - t a
  have hy_step : (x + step (S := Per n) a) a - t a = y + 1 := by
    simp [y, step_apply]; ring
  have hsum_diff :
      (∑ b : Axis, ((2 * (k b).val + 1 : ℕ) : ℂ) * ((((x + step (S := Per n) a) b - t b).val : ℕ) : ℂ)) -
      (∑ b : Axis, ((2 * (k b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ)) =
      ((2 * (k a).val + 1 : ℕ) : ℂ) * (((y + 1).val : ℂ) - (y.val : ℂ)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
    · rw [hy_step]; ring
    · intro b _ hb; rw [hcoord b hb, sub_self]
    · simp
  have hrewrite :
      Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        ∑ b : Axis, ((2 * (k b).val + 1 : ℕ) : ℂ) * ((((x + step (S := Per n) a) b - t b).val : ℕ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        (((2 * (k a).val + 1 : ℕ) : ℂ) * (((y + 1).val : ℂ) - (y.val : ℂ)))) *
      Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        ∑ b : Axis, ((2 * (k b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [← mul_add, ← hsum_diff]
    ring
  set E0 : ℂ := Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
    ∑ b : Axis, ((2 * (k b).val + 1 : ℕ) : ℂ) * (((x b - t b).val : ℕ) : ℂ))
  set Ediff : ℂ := Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
    (((2 * (k a).val + 1 : ℕ) : ℂ) * (((y + 1).val : ℂ) - (y.val : ℂ))))
  rw [hrewrite]
  change seam t x a * (((n.val : ℂ)⁻¹) ^ 2 * (Ediff * E0)) =
    Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) * ((2 * (k a).val + 1 : ℕ) : ℂ)) *
      (((n.val : ℂ)⁻¹) ^ 2 * E0)
  suffices hscalar : seam t x a * Ediff =
      Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) * ((2 * (k a).val + 1 : ℕ) : ℂ)) by
    calc seam t x a * (((n.val : ℂ)⁻¹) ^ 2 * (Ediff * E0))
        = (seam t x a * Ediff) * (((n.val : ℂ)⁻¹) ^ 2 * E0) := by ring
      _ = _ := by rw [hscalar]
  dsimp only [Ediff]
  unfold seam
  by_cases hhit : x a + 1 = t a
  · rw [if_pos hhit]
    have hy1_zero : y + 1 = 0 := by
      dsimp only [y]; linear_combination hhit
    have hy_val : y.val + 1 = n.val := by
      have hlt : y.val < n.val := ZMod.val_lt y
      have hmod : (y.val + 1) % n.val = 0 := by
        have hcast : ((y.val + 1 : ℕ) : Per n) = 0 := by
          push_cast; simpa only [ZMod.natCast_zmod_val] using hy1_zero
        have hv := congrArg ZMod.val hcast
        simpa only [ZMod.val_natCast, ZMod.val_zero] using hv
      have hdvd : n.val ∣ y.val + 1 := Nat.dvd_of_mod_eq_zero hmod
      exact le_antisymm hlt (Nat.le_of_dvd (Nat.succ_pos _) hdvd)
    have hdiff_c : ((y + 1).val : ℂ) - (y.val : ℂ) = 1 - (n.val : ℂ) := by
      rw [hy1_zero, ZMod.val_zero, Nat.cast_zero]
      have : (y.val : ℂ) + 1 = (n.val : ℂ) := by exact_mod_cast hy_val
      linear_combination -this
    rw [hdiff_c]
    have harg : Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) *
        (((2 * (k a).val + 1 : ℕ) : ℂ) * (1 - (n.val : ℂ))) =
        Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) * ((2 * (k a).val + 1 : ℕ) : ℂ) -
        ((2 * (k a).val + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast; field_simp [hn_ne]
    rw [harg, Complex.exp_sub]
    have hexp_odd : Complex.exp (((2 * (k a).val + 1 : ℕ) : ℂ) * (Real.pi * Complex.I)) = -1 := by
      rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I, pow_add, pow_mul, pow_one]
      norm_num
    rw [hexp_odd]
    ring
  · rw [if_neg hhit]
    have hy1_ne : y + 1 ≠ 0 := by
      intro hc; apply hhit
      dsimp only [y] at hc; linear_combination hc
    have hy_lt : y.val + 1 < n.val := by
      have hle : y.val + 1 ≤ n.val := ZMod.val_lt y
      rcases hle.eq_or_lt with heq | hlt
      · exfalso; apply hy1_ne
        have hcast : ((y.val + 1 : ℕ) : Per n) = 0 := by rw [heq]; exact ZMod.natCast_self n.val
        push_cast at hcast
        simpa only [ZMod.natCast_zmod_val] using hcast
      · exact hlt
    have hy1_val : (y + 1).val = y.val + 1 := by
      have hcast : y + 1 = ((y.val + 1 : ℕ) : Per n) := by push_cast; simp
      rw [hcast, ZMod.val_natCast_of_lt hy_lt]
    rw [hy1_val]
    have hsub1 : (((y.val + 1 : ℕ) : ℂ) - (y.val : ℂ)) = 1 := by push_cast; ring
    rw [hsub1, mul_one, one_mul]

/-- The `12 × 12` momentum-`k` block of `bareD` for a constant `SU(3)` link assignment
`U_ax : Axis → su.El`. -/
noncomputable def blockD (n : Side) (U_ax : Axis → su.El) (k : Site n) (m : ℝ) : Bundle :=
  (m : ℂ) • (1 : Bundle) +
    ∑ a : Axis,
      ((1 : Bundle) -
        (wave (lo a) * (modePhase n k a • touch (colour (U_ax a))) +
         wave (hi a) * (star (modePhase n k a) • touch (star (colour (U_ax a))))))

/-- Determinant of a site-diagonal matrix `rides (Equiv.refl (Site n)) B` equals the product of
its fiber-block determinants `∏ k : Site n, (B k).det`. -/
theorem det_rides_refl (n : Side) (B : Site n → Bundle) :
    (rides (Equiv.refl (Site n)) B).det = ∏ k : Site n, (B k).det := by
  let e : Fiber × Site n ≃ Site n × Fiber := Equiv.prodComm Fiber (Site n)
  have hsub : (rides (Equiv.refl (Site n)) B).submatrix e e = Matrix.blockDiagonal B := by
    ext ⟨f₁, k₁⟩ ⟨f₂, k₂⟩
    simp only [Matrix.submatrix_apply, e, Equiv.prodComm_apply, Prod.swap, rr,
      Equiv.refl_apply, Matrix.blockDiagonal_apply]
  rw [← Matrix.det_submatrix_equiv_self e (rides (Equiv.refl (Site n)) B), hsub,
    Matrix.det_blockDiagonal]

/-- **Exact momentum block-diagonalization for any constant configuration on any `n : Side`:**
For any `U_ax : Axis → su.El`, `t : Site n`, and `m : ℝ`,
`(bareD t (fun e => U_ax e.2) m).det = ∏ k : Site n, (blockD n U_ax k m).det`. -/
theorem det_bareD_const_eq_prod (n : Side) (t : Site n) (U_ax : Axis → su.El) (m : ℝ) :
    (bareD t (fun e => U_ax e.2) m).det = ∏ k : Site n, (blockD n U_ax k m).det := by
  let U_dft : Sheet n := dftSeam n t ⊗ₖ (1 : Bundle)
  have hU_left : star U_dft * U_dft = 1 := by
    dsimp only [U_dft]
    rw [star_kr, star_one, ← Matrix.mul_kronecker_mul, star_mul_dftSeam, mul_one,
      Matrix.one_kronecker_one]
  have hU_right : U_dft * star U_dft = 1 := by
    dsimp only [U_dft]
    rw [star_kr, star_one, ← Matrix.mul_kronecker_mul, dftSeam_mul_star, mul_one,
      Matrix.one_kronecker_one]
  have hshift_diag : ∀ a : Axis,
      star U_dft * shift t (fun e => U_ax e.2) a * U_dft =
        rides (Equiv.refl (Site n)) (fun k => modePhase n k a • touch (colour (U_ax a))) := by
    intro a
    have hmul : shift t (fun e => U_ax e.2) a * U_dft =
        U_dft * rides (Equiv.refl (Site n)) (fun k => modePhase n k a • touch (colour (U_ax a))) := by
      ext ⟨x, f₁⟩ ⟨k, f₂⟩
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hlhs :
          (∑ y : Site n, ∑ f : Fiber,
            shift t (fun e => U_ax e.2) a (x, f₁) (y, f) * U_dft (y, f) (k, f₂)) =
          seam t x a * dftSeam n t (x + step a) k * touch (colour (U_ax a)) f₁ f₂ := by
        rw [Finset.sum_eq_single (x + step a)]
        · rw [Finset.sum_eq_single f₂]
          · simp only [shift, rr, hop, thread, touch, Matrix.kronecker_smul,
              Matrix.smul_apply, smul_eq_mul, U_dft, Matrix.kroneckerMap_apply,
              Matrix.one_apply_eq, mul_one, ↓reduceIte]
            ring
          · intro f _ hf
            simp [U_dft, Matrix.kroneckerMap_apply, hf]
          · simp
        · intro y _ hy
          refine Finset.sum_eq_zero fun f _ => ?_
          simp [shift, rr, hop, Ne.symm hy]
        · simp
      have hrhs :
          (∑ y : Site n, ∑ f : Fiber,
            U_dft (x, f₁) (y, f) *
              rides (Equiv.refl (Site n)) (fun k => modePhase n k a • touch (colour (U_ax a)))
                (y, f) (k, f₂)) =
          dftSeam n t x k * (modePhase n k a * touch (colour (U_ax a)) f₁ f₂) := by
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single f₁]
          · simp [U_dft, Matrix.kroneckerMap_apply, rr, smul_eq_mul]
          · intro f _ hf
            simp [U_dft, Matrix.kroneckerMap_apply, Ne.symm hf]
          · simp
        · intro y _ hy
          refine Finset.sum_eq_zero fun f _ => ?_
          simp [rr, hy]
        · simp
      rw [hlhs, hrhs, seam_mul_dftSeam_step]
      ring
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, hU_left, one_mul]
  have hstar_diag : ∀ a : Axis,
      star U_dft * star (shift t (fun e => U_ax e.2) a) * U_dft =
        rides (Equiv.refl (Site n))
          (fun k => star (modePhase n k a) • touch (star (colour (U_ax a)))) := fun a => by
    have h := congrArg star (hshift_diag a)
    simp only [star_mul, star_star, Matrix.mul_assoc] at h
    rw [Matrix.mul_assoc, h, ride_ad]
    simp only [Equiv.refl_symm, Equiv.refl_apply, star_smul, touch_star]
  have honSpin_diag : ∀ Y : Spike,
      star U_dft * onSpin n Y * U_dft = rides (Equiv.refl (Site n)) (fun _ => wave Y) := fun Y => by
    have hcomm : onSpin n Y * U_dft = U_dft * onSpin n Y := by
      ext ⟨x, f₁⟩ ⟨k, f₂⟩
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x, Finset.sum_eq_single f₂]
      · rw [Finset.sum_eq_single k, Finset.sum_eq_single f₁]
        · simp [onSpin, rr, U_dft, Matrix.kroneckerMap_apply, mul_comm]
        · intro f _ hf; simp [U_dft, Matrix.kroneckerMap_apply, Ne.symm hf]
        · simp
        · intro y _ hy; refine Finset.sum_eq_zero fun f _ => by simp [onSpin, rr, hy]
        · simp
      · intro f _ hf; simp [U_dft, Matrix.kroneckerMap_apply, hf]
      · simp
      · intro y _ hy; refine Finset.sum_eq_zero fun f _ => by simp [onSpin, rr, Ne.symm hy]
      · simp
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hU_left, one_mul]
    rfl
  have hhop_diag : ∀ a : Axis,
      star U_dft * singleHop t (fun e => U_ax e.2) a * U_dft =
        rides (Equiv.refl (Site n)) (fun k =>
          wave (lo a) * (modePhase n k a • touch (colour (U_ax a))) +
          wave (hi a) * (star (modePhase n k a) • touch (star (colour (U_ax a))))) := fun a => by
    unfold singleHop
    rw [Matrix.mul_add, Matrix.add_mul]
    have h1 : star U_dft * (onSpin n (lo a) * shift t (fun e => U_ax e.2) a) * U_dft =
        (star U_dft * onSpin n (lo a) * U_dft) *
          (star U_dft * shift t (fun e => U_ax e.2) a * U_dft) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U_dft (star U_dft), hU_right, one_mul]
    have h2 : star U_dft * (onSpin n (hi a) * star (shift t (fun e => U_ax e.2) a)) * U_dft =
        (star U_dft * onSpin n (hi a) * U_dft) *
          (star U_dft * star (shift t (fun e => U_ax e.2) a) * U_dft) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U_dft (star U_dft), hU_right, one_mul]
    rw [h1, h2, honSpin_diag, honSpin_diag, hshift_diag, hstar_diag, ride_mul, ride_mul, ride_add]
    rfl
  have hbare_diag :
      star U_dft * bareD t (fun e => U_ax e.2) m * U_dft =
        rides (Equiv.refl (Site n)) (fun k => blockD n U_ax k m) := by
    unfold bareD blockD
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_left,
      Matrix.mul_sum, Matrix.sum_mul]
    have hsum_rides :
        (∑ a : Axis, star U_dft * (1 - singleHop t (fun e => U_ax e.2) a) * U_dft) =
        rides (Equiv.refl (Site n)) (fun k =>
          ∑ a : Axis, ((1 : Bundle) -
            (wave (lo a) * (modePhase n k a • touch (colour (U_ax a))) +
             wave (hi a) * (star (modePhase n k a) • touch (star (colour (U_ax a))))))) := by
      have hterm : ∀ a : Axis,
          star U_dft * (1 - singleHop t (fun e => U_ax e.2) a) * U_dft =
          rides (Equiv.refl (Site n)) (fun k => (1 : Bundle) -
            (wave (lo a) * (modePhase n k a • touch (colour (U_ax a))) +
             wave (hi a) * (star (modePhase n k a) • touch (star (colour (U_ax a)))))) := fun a => by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_left, hhop_diag a, ← ridden, ride_sub]
        rfl
      simp_rw [hterm]
      ext ⟨x₁, f₁⟩ ⟨x₂, f₂⟩
      simp only [Matrix.sum_apply, rr, Equiv.refl_apply]
      by_cases hx : x₁ = x₂
      · simp [hx]
      · simp [hx]
    rw [hsum_rides, ← ridden, ride_smul, ride_add]
    rfl
  have hdet_conj :
      (star U_dft * bareD t (fun e => U_ax e.2) m * U_dft).det =
        (bareD t (fun e => U_ax e.2) m).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (star U_dft).det, mul_assoc,
      ← Matrix.det_mul, hU_left, Matrix.det_one, mul_one]
  rw [← hdet_conj, hbare_diag, det_rides_refl]

/-- Explicit `4 × 4` spinor determinant formula:
`det (M • 1 + ∑ a, (i * s a) • gamma a) = (M^2 + ∑ a, (s a)^2)^2`. -/
theorem det_dirac_four (M : ℂ) (s : Axis → ℂ) :
    (M • (1 : Spike) + ∑ a : Axis, (Complex.I * s a) • gamma a).det =
      (M ^ 2 + ∑ a : Axis, s a ^ 2) ^ 2 := by
  let e : (Fin 2 ⊕ Fin 2) ≃ Pinor :=
    { toFun := fun x => match x with | Sum.inl j => (0, j) | Sum.inr j => (1, j)
      invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun p => by rcases p with ⟨i, j⟩; fin_cases i <;> rfl }
  let A : Pauli := M • (1 : Pauli)
  let B : Pauli := (Complex.I * s 0) • (1 : Pauli) + s 1 • sx + s 2 • sy + s 3 • sz
  let C : Pauli := (Complex.I * s 0) • (1 : Pauli) - s 1 • sx - s 2 • sy - s 3 • sz
  have hblock : (M • (1 : Spike) + ∑ a : Axis, (Complex.I * s a) • gamma a).submatrix e e =
      Matrix.fromBlocks A B C A := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [e, A, B, C, gamma, sx, sy, sz, Fin.sum_univ_four] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [← Matrix.det_submatrix_equiv_self e, hblock]
  have hBC : B * C = (-(∑ a : Axis, s a ^ 2)) • (1 : Pauli) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, C, sx, sy, sz, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have hCB : C * B = (-(∑ a : Axis, s a ^ 2)) • (1 : Pauli) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, C, sx, sy, sz, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  by_cases hM : M = 0
  · subst hM
    have hA0 : A = 0 := by simp [A]
    rw [hA0]
    let swapM : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks 0 1 1 0
    have hfac : Matrix.fromBlocks (0 : Pauli) B C 0 = swapM * Matrix.fromBlocks C 0 0 B := by
      rw [Matrix.fromBlocks_multiply]
      simp
    have hswap_det : swapM.det = 1 := by
      have hsub : swapM = (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).submatrix
          (Equiv.sumComm (Fin 2) (Fin 2)) id := by
        ext x y; rcases x with i | i <;> rcases y with j | j <;>
          simp [swapM, Matrix.one_apply]
      rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one]
      have hsign : Equiv.Perm.sign (Equiv.sumComm (Fin 2) (Fin 2)) = 1 := by decide
      rw [hsign]; simp
    rw [hfac, Matrix.det_mul, hswap_det, one_mul, Matrix.det_fromBlocks_zero₂₁, ← Matrix.det_mul,
      hCB, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    ring
  · letI : Invertible A :=
      ⟨M⁻¹ • (1 : Pauli),
        by dsimp only [A]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hM, one_smul],
        by dsimp only [A]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hM, one_smul]⟩
    rw [Matrix.det_fromBlocks₁₁]
    have hinvA : ⅟A = M⁻¹ • (1 : Pauli) := rfl
    have hschur : A - C * ⅟A * B = (M + M⁻¹ * ∑ a : Axis, s a ^ 2) • (1 : Pauli) := by
      rw [hinvA, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hCB]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    have hdetA : A.det = M ^ 2 := by
      simp [A, Matrix.det_one]
    rw [hschur, hdetA, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    field_simp [hM]

/-- Single-color block determinant when `U_ax` is diagonal with real phases `φ a c`
(`colour (U_ax a) = Matrix.diagonal (fun c => Complex.exp (Complex.I * (φ a c : ℂ)))`):
each momentum `k : Site n` block has determinant
`∏ c : Hue, (((m + ∑ a, (1 - Real.cos (θ a c)))^2 + ∑ a, (Real.sin (θ a c))^2)^2 : ℂ)`
where `θ a c = (2 * (k a).val + 1) * π / n + φ a c`. -/
theorem det_blockD_diagonal (n : Side) (U_ax : Axis → su.El) (φ : Axis → Hue → ℝ)
    (hdiag : ∀ a : Axis, colour (U_ax a) =
      Matrix.diagonal (fun c : Hue => Complex.exp (Complex.I * (φ a c : ℂ))))
    (k : Site n) (m : ℝ) :
    let θ : Axis → Hue → ℝ := fun a c =>
      ((2 * (k a).val + 1 : ℕ) : ℝ) * (Real.pi / (n.val : ℝ)) + φ a c
    (blockD n U_ax k m).det =
      ∏ c : Hue, ((((m + ∑ a : Axis, (1 - Real.cos (θ a c))) ^ 2 +
        ∑ a : Axis, Real.sin (θ a c) ^ 2) ^ 2 : ℝ) : ℂ) := by
  intro θ
  let B : Hue → Spike := fun c =>
    (((m + ∑ a : Axis, (1 - Real.cos (θ a c))) : ℝ) : ℂ) • (1 : Spike) +
      ∑ a : Axis, (Complex.I * (Real.sin (θ a c) : ℂ)) • gamma a
  have hdiag_block : blockD n U_ax k m = Matrix.blockDiagonal B := by
    ext ⟨p₁, c₁⟩ ⟨p₂, c₂⟩
    have hphase : ∀ a : Axis,
        modePhase n k a * Complex.exp (Complex.I * (φ a c₁ : ℂ)) =
          Complex.exp (Complex.I * (θ a c₁ : ℂ)) := fun a => by
      unfold modePhase
      rw [← Complex.exp_add]
      congr 1; dsimp only [θ]; push_cast; ring
    have hphase_star : ∀ a : Axis,
        star (modePhase n k a) * star (Complex.exp (Complex.I * (φ a c₁ : ℂ))) =
          Complex.exp (-(Complex.I * (θ a c₁ : ℂ))) := fun a => by
      rw [← star_mul', hphase a, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      congr 1; ring
    have hterm : ∀ a : Axis,
        ((1 : Bundle) -
          (wave (lo a) * (modePhase n k a • touch (colour (U_ax a))) +
           wave (hi a) * (star (modePhase n k a) • touch (star (colour (U_ax a))))))
          (p₁, c₁) (p₂, c₂) =
        if c₁ = c₂ then
          (((1 - Real.cos (θ a c₁) : ℝ) : ℂ) • (1 : Spike) +
            (Complex.I * (Real.sin (θ a c₁) : ℂ)) • gamma a) p₁ p₂
        else 0 := fun a => by
      rw [Matrix.mul_smul, Matrix.mul_smul, lace, lace, hdiag a]
      have hstar_diag : star (Matrix.diagonal (fun c : Hue => Complex.exp (Complex.I * (φ a c : ℂ)))) =
          Matrix.diagonal (fun c : Hue => star (Complex.exp (Complex.I * (φ a c : ℂ)))) := by
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]; rfl
      rw [hstar_diag]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      by_cases hc : c₁ = c₂
      · subst hc
        simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, and_true]
        have hlo_hi :
            modePhase n k a * (lo a p₁ p₂ * Complex.exp (Complex.I * (φ a c₁ : ℂ))) +
            star (modePhase n k a) * (hi a p₁ p₂ * star (Complex.exp (Complex.I * (φ a c₁ : ℂ)))) =
            (Real.cos (θ a c₁) : ℂ) * (1 : Spike) p₁ p₂ -
              Complex.I * (Real.sin (θ a c₁) : ℂ) * gamma a p₁ p₂ := by
          have h1 : modePhase n k a * (lo a p₁ p₂ * Complex.exp (Complex.I * (φ a c₁ : ℂ))) =
              lo a p₁ p₂ * Complex.exp (Complex.I * (θ a c₁ : ℂ)) := by
            rw [← hphase a]; ring
          have h2 : star (modePhase n k a) * (hi a p₁ p₂ * star (Complex.exp (Complex.I * (φ a c₁ : ℂ)))) =
              hi a p₁ p₂ * Complex.exp (-(Complex.I * (θ a c₁ : ℂ))) := by
            rw [← hphase_star a]; ring
          rw [h1, h2]
          simp only [lo, hi, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
          have hcos : (Real.cos (θ a c₁) : ℂ) =
              (Complex.exp (Complex.I * (θ a c₁ : ℂ)) + Complex.exp (-(Complex.I * (θ a c₁ : ℂ)))) / 2 := by
            rw [Complex.ofReal_cos, Complex.cos]
            congr 1; congr 1 <;> congr 1 <;> ring
          have hsin : Complex.I * (Real.sin (θ a c₁) : ℂ) =
              (Complex.exp (Complex.I * (θ a c₁ : ℂ)) - Complex.exp (-(Complex.I * (θ a c₁ : ℂ)))) / 2 := by
            rw [Complex.ofReal_sin, Complex.sin]
            have hI : Complex.I * ((Complex.exp (-(θ a c₁ : ℂ) * Complex.I) -
                Complex.exp ((θ a c₁ : ℂ) * Complex.I)) * Complex.I / 2) =
                (Complex.exp ((θ a c₁ : ℂ) * Complex.I) - Complex.exp (-(θ a c₁ : ℂ) * Complex.I)) / 2 := by
              have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
              calc Complex.I * ((Complex.exp (-(θ a c₁ : ℂ) * Complex.I) -
                      Complex.exp ((θ a c₁ : ℂ) * Complex.I)) * Complex.I / 2)
                  = (Complex.I * Complex.I) * (Complex.exp (-(θ a c₁ : ℂ) * Complex.I) -
                      Complex.exp ((θ a c₁ : ℂ) * Complex.I)) / 2 := by ring
                _ = _ := by rw [hI2]; ring
            rw [hI]
            congr 1; congr 1 <;> congr 1 <;> ring
          rw [hcos, hsin]
          ring
        rw [hlo_hi]
        simp only [Matrix.one_apply]
        by_cases hp : p₁ = p₂
        · simp [hp]; ring
        · simp [hp]
      · simp [hc]
    unfold blockD
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.blockDiagonal_apply]
    simp_rw [hterm]
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, and_true, B, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib]
      by_cases hp : p₁ = p₂
      · simp only [hp, ↓reduceIte, mul_one]
        push_cast
        ring
      · simp [hp]
    · simp [hc]
  rw [hdiag_block, Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl fun c _ => ?_
  dsimp only [B]
  rw [det_dirac_four]
  push_cast; rfl

/-- Constant diagonal `SU(3)` element `diag(exp(i π/(4n)), exp(i π/(4n)), exp(-i π/(2n)))` whose
Wilson-Dirac determinant is strictly positive for ALL `m : ℝ` on side `n`. -/
noncomputable def alwaysPosAxis (n : Side) : Axis → su.El := fun _ =>
  let α : ℝ := Real.pi / (4 * (n.val : ℝ))
  let M : Mat := Matrix.diagonal ![Complex.exp (Complex.I * (α : ℂ)),
    Complex.exp (Complex.I * (α : ℂ)), Complex.exp (Complex.I * ((-2 * α : ℝ) : ℂ))]
  ⟨⟨M, by
    rw [Matrix.mem_unitaryGroup_iff]
    change (M * star M : Mat) = 1
    ext i j
    have hu : ∀ r : ℝ, Complex.exp (Complex.I * (r : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ))) = 1 := fun r => by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      simp
    have hu2 : Complex.exp (-(Complex.I * (2 * (α : ℂ)))) *
        (starRingEnd ℂ) (Complex.exp (-(Complex.I * (2 * (α : ℂ))))) = 1 := by
      have h : -(Complex.I * (2 * (α : ℂ))) = Complex.I * ((-2 * α : ℝ) : ℂ) := by push_cast; ring
      rw [h]; exact hu (-2 * α)
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_three, hu, hu2]⟩,
   by
    change M.det = 1
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ← Complex.exp_add]
    have h0 : Complex.I * (α : ℂ) + Complex.I * (α : ℂ) + Complex.I * ((-2 * α : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]⟩

/-- Constant configuration `alwaysPosConfig n` on `Grid n`. -/
noncomputable def alwaysPosConfig (n : Side) : Grid n := fun e => alwaysPosAxis n e.2

/-- Underlying color matrix of `alwaysPosAxis n a`. -/
theorem colour_alwaysPosAxis (n : Side) (a : Axis) :
    colour (alwaysPosAxis n a) =
      Matrix.diagonal ![Complex.exp (Complex.I * ((Real.pi / (4 * (n.val : ℝ)) : ℝ) : ℂ)),
        Complex.exp (Complex.I * ((Real.pi / (4 * (n.val : ℝ)) : ℝ) : ℂ)),
        Complex.exp (Complex.I * ((-2 * (Real.pi / (4 * (n.val : ℝ))) : ℝ) : ℂ))] := rfl

/-- For **every** `n : Side`, **every** `t : Site n`, and **every** `m : ℝ`,
`0 < (bareD t (alwaysPosConfig n) m).det.re`. -/
theorem det_bareD_alwaysPosConfig_pos (n : Side) (t : Site n) (m : ℝ) :
    0 < (bareD t (alwaysPosConfig n) m).det.re := by
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast n.pos
  let α : ℝ := Real.pi / (4 * (n.val : ℝ))
  let φ : Axis → Hue → ℝ := fun _ c => if c = 2 then -2 * α else α
  let F : Site n → Hue → ℝ := fun k c =>
    ((m + ∑ a : Axis, (1 - Real.cos (((2 * (k a).val + 1 : ℕ) : ℝ) * (Real.pi / (n.val : ℝ)) + φ a c))) ^ 2 +
      ∑ a : Axis, Real.sin (((2 * (k a).val + 1 : ℕ) : ℝ) * (Real.pi / (n.val : ℝ)) + φ a c) ^ 2) ^ 2
  have hdiag : ∀ a : Axis, colour (alwaysPosAxis n a) =
      Matrix.diagonal (fun c : Hue => Complex.exp (Complex.I * (φ a c : ℂ))) := fun a => by
    rw [colour_alwaysPosAxis]
    congr 1; ext c
    fin_cases c <;> simp [φ, α]
  have hdet : (bareD t (alwaysPosConfig n) m).det =
      ((∏ k : Site n, ∏ c : Hue, F k c : ℝ) : ℂ) := by
    change (bareD t (fun e => alwaysPosAxis n e.2) m).det = _
    rw [det_bareD_const_eq_prod, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [det_blockD_diagonal n (alwaysPosAxis n) φ hdiag k m, Complex.ofReal_prod]
  rw [hdet, Complex.ofReal_re]
  refine Finset.prod_pos fun k _ => Finset.prod_pos fun c _ => ?_
  have hsin_ne : Real.sin (((2 * (k 0).val + 1 : ℕ) : ℝ) * (Real.pi / (n.val : ℝ)) + φ 0 c) ≠ 0 := by
    intro hsin0
    rw [Real.sin_eq_zero_iff] at hsin0
    rcases hsin0 with ⟨q, hq⟩
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    by_cases hc : c = 2
    · have hφc : φ 0 c = -2 * α := if_pos hc
      have hval : ((2 * (k 0).val + 1 : ℕ) : ℝ) * (Real.pi / (n.val : ℝ)) + (-2 * α) =
          ((4 * (k 0).val + 1 : ℤ) : ℝ) / (2 * (n.val : ℝ)) * Real.pi := by
        dsimp only [α]; push_cast; field_simp [hn_pos.ne']; ring
      rw [hφc, hval] at hq
      have hdiv : ((4 * (k 0).val + 1 : ℤ) : ℝ) / (2 * (n.val : ℝ)) = (q : ℝ) :=
        mul_right_cancel₀ hpi_ne hq.symm
      have heq_r : ((4 * (k 0).val + 1 : ℤ) : ℝ) = (q : ℝ) * (2 * (n.val : ℝ)) :=
        (div_eq_iff (by positivity)).mp hdiv
      have heq_z : (4 * ((k 0).val : ℤ) + 1) = q * (2 * (n.val : ℤ)) := by exact_mod_cast heq_r
      have hpar : 2 * (2 * ((k 0).val : ℤ)) + 1 = 2 * (q * (n.val : ℤ)) := by linarith
      omega
    · have hφc : φ 0 c = α := if_neg hc
      have hval : ((2 * (k 0).val + 1 : ℕ) : ℝ) * (Real.pi / (n.val : ℝ)) + α =
          ((8 * (k 0).val + 5 : ℤ) : ℝ) / (4 * (n.val : ℝ)) * Real.pi := by
        dsimp only [α]; push_cast; field_simp [hn_pos.ne']; ring
      rw [hφc, hval] at hq
      have hdiv : ((8 * (k 0).val + 5 : ℤ) : ℝ) / (4 * (n.val : ℝ)) = (q : ℝ) :=
        mul_right_cancel₀ hpi_ne hq.symm
      have heq_r : ((8 * (k 0).val + 5 : ℤ) : ℝ) = (q : ℝ) * (4 * (n.val : ℝ)) :=
        (div_eq_iff (by positivity)).mp hdiv
      have heq_z : (8 * ((k 0).val : ℤ) + 5) = q * (4 * (n.val : ℤ)) := by exact_mod_cast heq_r
      have hpar : 2 * (4 * ((k 0).val : ℤ) + 2) + 1 = 2 * (q * (2 * (n.val : ℤ))) := by linarith
      omega
  have hsin_sq : 0 < Real.sin (((2 * (k 0).val + 1 : ℕ) : ℝ) * (Real.pi / (n.val : ℝ)) + φ 0 c) ^ 2 :=
    sq_pos_of_ne_zero hsin_ne
  have hsum_pos : 0 < ∑ a : Axis,
      Real.sin (((2 * (k a).val + 1 : ℕ) : ℝ) * (Real.pi / (n.val : ℝ)) + φ a c) ^ 2 :=
    lt_of_lt_of_le hsin_sq
      (Finset.single_le_sum
        (f := fun a : Axis => Real.sin (((2 * (k a).val + 1 : ℕ) : ℝ) * (Real.pi / (n.val : ℝ)) + φ a c) ^ 2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ (0 : Axis)))
  exact pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hsum_pos) 2

/-- Whenever every bare mass lies outside `(-8, 0)` (i.e., `R.m i ≤ -8 ∨ 0 ≤ R.m i` for all `i`,
with or without injectivity), `R.gaugeRate U ≥ 0` everywhere, `R.gaugeRate (alwaysPosConfig n) > 0`,
and `0 < R.Z.re`, `R.Z ≠ 0`, `(0 : ℂ) < R.Z` for every `n : Side`. -/
theorem partition_re_pos_of_outside_Ioo {n : Side} (R : Regulator n 6)
    (hm : ∀ i : Flavor 6, R.m i ≤ -8 ∨ 0 ≤ R.m i) :
    (∀ U : Grid n, 0 ≤ R.gaugeRate U) ∧
    0 < R.gaugeRate (alwaysPosConfig n) ∧
    0 < R.Z.re ∧ R.Z ≠ 0 ∧ (0 : ℂ) < R.Z := by
  have hnn : ∀ U : Grid n, 0 ≤ R.gaugeRate U := fun U => by
    refine mul_nonneg (bare_pos R.β U).le (Finset.prod_nonneg fun i _ => ?_)
    rcases hm i with hle | hge
    · exact det_nonneg_of_le_neg_eight R.t U hle
    · exact det_sign R.t U hge
  have hpos : 0 < R.gaugeRate (alwaysPosConfig n) :=
    mul_pos (bare_pos R.β (alwaysPosConfig n))
      (Finset.prod_pos fun i _ => det_bareD_alwaysPosConfig_pos n R.t (R.m i))
  have hre : 0 < R.Z.re := by
    rw [R.partition, Complex.ofReal_re]
    exact integral_pos_of_continuous_nonneg_of_pos_at R.continuous_gaugeRate hnn hpos
  have hne : R.Z ≠ 0 := fun h0 => hre.ne' (by rw [h0, Complex.zero_re])
  have hord : (0 : ℂ) < R.Z := by
    rw [R.Z_real, Complex.lt_def]
    exact ⟨by simpa using hre, by simp⟩
  exact ⟨hnn, hpos, hre, hne, hord⟩

end SeamDFT

/-! ## 4. Case B: General real injective bare masses — explicit `n = 1` witness and all `n : Side` -/

section GeneralRealWitness

/-- Pure algebraic template for the `SU(3)` matrices `W_a(n, θ)`. -/
def W_mat_raw (ζi ζ2 g s : ℂ) (a : Axis) : Mat :=
  Matrix.of fun i j =>
    match a.val, i.val, j.val with
    | 0, 0, 0 => ζi * g
    | 0, 0, 1 => -Complex.I * ζi * s
    | 0, 1, 0 => -Complex.I * ζi * s
    | 0, 1, 1 => ζi * g
    | 0, 2, 2 => ζ2
    | 1, 0, 0 => ζi * g
    | 1, 0, 2 => ζi * s
    | 1, 1, 1 => ζ2
    | 1, 2, 0 => -ζi * s
    | 1, 2, 2 => ζi * g
    | 2, 0, 0 => ζi * g
    | 2, 0, 2 => -Complex.I * ζi * s
    | 2, 1, 1 => ζ2
    | 2, 2, 0 => -Complex.I * ζi * s
    | 2, 2, 2 => ζi * g
    | 3, 0, 0 => ζi * g
    | 3, 0, 1 => -ζi * s
    | 3, 1, 0 => ζi * s
    | 3, 1, 1 => ζi * g
    | 3, 2, 2 => ζ2
    | _, _, _ => 0

/-- Axis `0` unitarity of `W_mat_raw`. -/
theorem W_mat_raw_unitary_0 {ζi ζ2 g s : ℂ}
    (hζi : ζi * star ζi = 1) (hζ2 : ζ2 * star ζ2 = 1)
    (hg : star g = g) (hs : star s = s) (hcs : g ^ 2 + s ^ 2 = 1) :
    W_mat_raw ζi ζ2 g s 0 * star (W_mat_raw ζi ζ2 g s 0) = 1 := by
  have hI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hdiag1 : ζi * g * (star ζi * g) +
      -(Complex.I * ζi * s) * (Complex.I * star ζi * s) = 1 := by
    linear_combination (g ^ 2 + s ^ 2) * hζi + hcs - (ζi * star ζi * s ^ 2) * hI2
  have h01 : (0 : Hue) ≠ 1 := by decide
  have h02 : (0 : Hue) ≠ 2 := by decide
  have h10 : (1 : Hue) ≠ 0 := by decide
  have h12 : (1 : Hue) ≠ 2 := by decide
  have h20 : (2 : Hue) ≠ 0 := by decide
  have h21 : (2 : Hue) ≠ 1 := by decide
  have hv0 : (0 : Hue).val = 0 := rfl
  have hv1 : (1 : Hue).val = 1 := rfl
  have hv2 : (2 : Hue).val = 2 := rfl
  have ha0 : (0 : Axis).val = 0 := rfl
  ext i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp only [W_mat_raw, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.one_apply,
      ha0, hv0, hv1, hv2, star_zero, star_neg, star_mul', hg, hs, hI,
      zero_mul, mul_zero, zero_add, add_zero, ↓reduceIte, h01, h02, h10, h12, h20, h21]
  all_goals first | exact hζ2 | (linear_combination hdiag1) | ring

/-- Axis `1` unitarity of `W_mat_raw`. -/
theorem W_mat_raw_unitary_1 {ζi ζ2 g s : ℂ}
    (hζi : ζi * star ζi = 1) (hζ2 : ζ2 * star ζ2 = 1)
    (hg : star g = g) (hs : star s = s) (hcs : g ^ 2 + s ^ 2 = 1) :
    W_mat_raw ζi ζ2 g s 1 * star (W_mat_raw ζi ζ2 g s 1) = 1 := by
  have hdiag2 : ζi * g * (star ζi * g) + ζi * s * (star ζi * s) = 1 := by
    linear_combination (g ^ 2 + s ^ 2) * hζi + hcs
  have h01 : (0 : Hue) ≠ 1 := by decide
  have h02 : (0 : Hue) ≠ 2 := by decide
  have h10 : (1 : Hue) ≠ 0 := by decide
  have h12 : (1 : Hue) ≠ 2 := by decide
  have h20 : (2 : Hue) ≠ 0 := by decide
  have h21 : (2 : Hue) ≠ 1 := by decide
  have hv0 : (0 : Hue).val = 0 := rfl
  have hv1 : (1 : Hue).val = 1 := rfl
  have hv2 : (2 : Hue).val = 2 := rfl
  have ha1 : (1 : Axis).val = 1 := rfl
  ext i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp only [W_mat_raw, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.one_apply,
      ha1, hv0, hv1, hv2, star_zero, star_neg, star_mul', hg, hs,
      zero_mul, mul_zero, zero_add, add_zero, ↓reduceIte, h01, h02, h10, h12, h20, h21]
  all_goals first | exact hζ2 | (linear_combination hdiag2) | ring

/-- Axis `2` unitarity of `W_mat_raw`. -/
theorem W_mat_raw_unitary_2 {ζi ζ2 g s : ℂ}
    (hζi : ζi * star ζi = 1) (hζ2 : ζ2 * star ζ2 = 1)
    (hg : star g = g) (hs : star s = s) (hcs : g ^ 2 + s ^ 2 = 1) :
    W_mat_raw ζi ζ2 g s 2 * star (W_mat_raw ζi ζ2 g s 2) = 1 := by
  have hI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hdiag1 : ζi * g * (star ζi * g) +
      -(Complex.I * ζi * s) * (Complex.I * star ζi * s) = 1 := by
    linear_combination (g ^ 2 + s ^ 2) * hζi + hcs - (ζi * star ζi * s ^ 2) * hI2
  have h01 : (0 : Hue) ≠ 1 := by decide
  have h02 : (0 : Hue) ≠ 2 := by decide
  have h10 : (1 : Hue) ≠ 0 := by decide
  have h12 : (1 : Hue) ≠ 2 := by decide
  have h20 : (2 : Hue) ≠ 0 := by decide
  have h21 : (2 : Hue) ≠ 1 := by decide
  have hv0 : (0 : Hue).val = 0 := rfl
  have hv1 : (1 : Hue).val = 1 := rfl
  have hv2 : (2 : Hue).val = 2 := rfl
  have ha2 : (2 : Axis).val = 2 := rfl
  ext i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp only [W_mat_raw, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.one_apply,
      ha2, hv0, hv1, hv2, star_zero, star_neg, star_mul', hg, hs, hI,
      zero_mul, mul_zero, zero_add, add_zero, ↓reduceIte, h01, h02, h10, h12, h20, h21]
  all_goals first | exact hζ2 | (linear_combination hdiag1) | ring

/-- Axis `3` unitarity of `W_mat_raw`. -/
theorem W_mat_raw_unitary_3 {ζi ζ2 g s : ℂ}
    (hζi : ζi * star ζi = 1) (hζ2 : ζ2 * star ζ2 = 1)
    (hg : star g = g) (hs : star s = s) (hcs : g ^ 2 + s ^ 2 = 1) :
    W_mat_raw ζi ζ2 g s 3 * star (W_mat_raw ζi ζ2 g s 3) = 1 := by
  have hdiag2 : ζi * g * (star ζi * g) + ζi * s * (star ζi * s) = 1 := by
    linear_combination (g ^ 2 + s ^ 2) * hζi + hcs
  have h01 : (0 : Hue) ≠ 1 := by decide
  have h02 : (0 : Hue) ≠ 2 := by decide
  have h10 : (1 : Hue) ≠ 0 := by decide
  have h12 : (1 : Hue) ≠ 2 := by decide
  have h20 : (2 : Hue) ≠ 0 := by decide
  have h21 : (2 : Hue) ≠ 1 := by decide
  have hv0 : (0 : Hue).val = 0 := rfl
  have hv1 : (1 : Hue).val = 1 := rfl
  have hv2 : (2 : Hue).val = 2 := rfl
  have ha3 : (3 : Axis).val = 3 := rfl
  ext i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp only [W_mat_raw, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.one_apply,
      ha3, hv0, hv1, hv2, star_zero, star_neg, star_mul', hg, hs,
      zero_mul, mul_zero, zero_add, add_zero, ↓reduceIte, h01, h02, h10, h12, h20, h21]
  all_goals first | exact hζ2 | (linear_combination hdiag2) | ring

/-- Unitarity of `W_mat_raw` under unit-modulus phases and real `(g, s)` with `g^2 + s^2 = 1`. -/
theorem W_mat_raw_unitary {ζi ζ2 g s : ℂ}
    (hζi : ζi * star ζi = 1) (hζ2 : ζ2 * star ζ2 = 1)
    (hg : star g = g) (hs : star s = s)
    (hcs : g ^ 2 + s ^ 2 = 1) (a : Axis) :
    W_mat_raw ζi ζ2 g s a * star (W_mat_raw ζi ζ2 g s a) = 1 := by
  have hax : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
  rcases hax with rfl | rfl | rfl | rfl
  · exact W_mat_raw_unitary_0 hζi hζ2 hg hs hcs
  · exact W_mat_raw_unitary_1 hζi hζ2 hg hs hcs
  · exact W_mat_raw_unitary_2 hζi hζ2 hg hs hcs
  · exact W_mat_raw_unitary_3 hζi hζ2 hg hs hcs

/-- Unit determinant of `W_mat_raw` when `ζi * ζi * ζ2 = 1` and `g^2 + s^2 = 1`. -/
theorem W_mat_raw_det {ζi ζ2 g s : ℂ} (hexp : ζi * ζi * ζ2 = 1) (hcs : g ^ 2 + s ^ 2 = 1)
    (a : Axis) : (W_mat_raw ζi ζ2 g s a).det = 1 := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hv2 : (2 : Hue).val = 2 := rfl
  fin_cases a <;>
    simp only [W_mat_raw, Matrix.det_fin_three, Matrix.of_apply, Fin.val_zero, Fin.val_one, hv2,
      mul_zero, zero_mul, add_zero, sub_zero]
  · linear_combination (g ^ 2 + s ^ 2) * hexp + hcs - (ζi ^ 2 * ζ2 * s ^ 2) * hI2
  · linear_combination (g ^ 2 + s ^ 2) * hexp + hcs
  · linear_combination (g ^ 2 + s ^ 2) * hexp + hcs - (ζi ^ 2 * ζ2 * s ^ 2) * hI2
  · linear_combination (g ^ 2 + s ^ 2) * hexp + hcs

/-- Explicit `SU(3)` matrices `W_a(n, θ)` forming a continuous 1-parameter family of constant
configurations on any lattice side `n : Side` (`θ = π / 2, n = 1` has entries in `{0, ±1, i}`). -/
noncomputable def W_mat (n : Side) (θ : ℝ) (a : Axis) : Mat :=
  W_mat_raw
    (Complex.exp (-(Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ))))
    (Complex.exp (Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ)))
    (Real.cos θ : ℂ) (Real.sin θ : ℂ) a

/-- Every `W_mat n θ a` belongs to `su.El` (`SU(3)`). -/
noncomputable def W_axis (n : Side) (θ : ℝ) (a : Axis) : su.El :=
  ⟨⟨W_mat n θ a, by
    rw [Matrix.mem_unitaryGroup_iff]
    change (W_mat n θ a * star (W_mat n θ a) : Mat) = 1
    refine W_mat_raw_unitary ?_ ?_ (Complex.conj_ofReal _) (Complex.conj_ofReal _) ?_ a
    · rw [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add]
      have h0 : -(Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ)) +
          -(-Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ)) = 0 := by ring
      rw [h0, Complex.exp_zero]
    · rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add]
      have h0 : Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) +
          -Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    · exact_mod_cast Real.cos_sq_add_sin_sq θ⟩,
   by
    change (W_mat n θ a).det = 1
    refine W_mat_raw_det ?_ ?_ a
    · rw [← Complex.exp_add, ← Complex.exp_add]
      have h0 : -(Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ)) +
          -(Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ)) +
          Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
    · exact_mod_cast Real.cos_sq_add_sin_sq θ⟩

/-- Underlying color matrix of `W_axis n θ a`. -/
theorem colour_W_axis (n : Side) (θ : ℝ) (a : Axis) :
    colour (W_axis n θ a) = W_mat n θ a := rfl

/-- Constant link configuration `W_config n θ : Grid n`. -/
noncomputable def W_config (n : Side) (θ : ℝ) : Grid n := fun e => W_axis n θ e.2

/-- Continuity of `θ ↦ W_config n θ` on `ℝ`. -/
theorem continuous_W_config (n : Side) : Continuous (W_config n) := by
  apply continuous_pi
  rintro ⟨x, ⟨a, ha⟩⟩
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi; rintro ⟨i, hi⟩; apply continuous_pi; rintro ⟨j, hj⟩
  interval_cases a <;> interval_cases i <;> interval_cases j <;>
    dsimp only [W_config, W_axis, W_mat, W_mat_raw, Matrix.of_apply] <;> fun_prop

/-- Explicit `7 × 7` tridiagonal matrix with diagonal `(a, b, b, a, b, b, a)` and off-diagonal
entries matching the `7 × 7` block of `blockD n (W_axis n θ) 0 m`. -/
noncomputable def tridiag7 (a b s σ : ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => -2 * Complex.I * σ
    | 1, 0 => -2 * Complex.I * σ
    | 1, 1 => b
    | 1, 2 => s - Complex.I * s
    | 2, 1 => -s - Complex.I * s
    | 2, 2 => b
    | 2, 3 => -2 * Complex.I * σ
    | 3, 2 => -2 * Complex.I * σ
    | 3, 3 => a
    | 3, 4 => -2 * Complex.I * σ
    | 4, 3 => -2 * Complex.I * σ
    | 4, 4 => b
    | 4, 5 => -s + Complex.I * s
    | 5, 4 => s + Complex.I * s
    | 5, 5 => b
    | 5, 6 => 2 * Complex.I * σ
    | 6, 5 => 2 * Complex.I * σ
    | 6, 6 => a
    | _, _ => 0

/-- Continuity of `x ↦ (tridiag7 (a x) (b x) (s x) (σ x)).det` for continuous entry functions. -/
theorem continuous_tridiag7_det {α : Type*} [TopologicalSpace α] {a b s σ : α → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hs : Continuous s) (hσ : Continuous σ) :
    Continuous fun x => (tridiag7 (a x) (b x) (s x) (σ x)).det := by
  apply Continuous.matrix_det
  apply continuous_pi; intro i; apply continuous_pi; intro j
  have hi : i.val < 7 := i.isLt
  have hj : j.val < 7 := j.isLt
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> dsimp only [tridiag7, Matrix.of_apply] <;> fun_prop

/-- Exact determinant of `tridiag7` at `a = 0`:
`(tridiag7 0 b s σ).det = 128 * σ^6 * b` (independent of `s`). -/
theorem det_tridiag7_zero (b s σ : ℂ) :
    (tridiag7 0 b s σ).det = 128 * σ ^ 6 * b := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (1 : Fin 7)]
  · have h01_7 : tridiag7 0 b s σ 0 1 = -2 * Complex.I * σ := rfl
    rw [h01_7, Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin 6)]
    · let M5 : Matrix (Fin 5) (Fin 5) ℂ :=
        Matrix.of fun (i j : Fin 5) =>
          tridiag7 0 b s σ ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
      have hM5_eq :
          ((tridiag7 0 b s σ).submatrix Fin.succ (Fin.succAbove (1 : Fin 7))).submatrix
            (Fin.succAbove (0 : Fin 6)) Fin.succ = M5 := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have hM5 : M5.det = 32 * σ ^ 4 * b := by
        let M5r : Matrix (Fin 5) (Fin 5) ℂ := M5.submatrix Fin.revPerm Fin.revPerm
        rw [← Matrix.det_submatrix_equiv_self Fin.revPerm M5]
        change M5r.det = _
        rw [Matrix.det_succ_row_zero]
        rw [Finset.sum_eq_single (1 : Fin 5)]
        · rw [Matrix.det_succ_column_zero]
          rw [Finset.sum_eq_single (0 : Fin 4)]
          · let M3 : Matrix (Fin 3) (Fin 3) ℂ :=
              Matrix.of fun (i j : Fin 3) =>
                M5r ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
            have hM3_eq :
                (M5r.submatrix Fin.succ (Fin.succAbove (1 : Fin 5))).submatrix
                  (Fin.succAbove (0 : Fin 4)) Fin.succ = M3 := by
              ext i j; fin_cases i <;> fin_cases j <;> rfl
            have hM3 : M3.det = 8 * σ ^ 2 * b := by
              rw [Matrix.det_fin_three]
              change b * 0 * b - b * (-2 * Complex.I * σ) * (-2 * Complex.I * σ) -
                (-2 * Complex.I * σ) * (-2 * Complex.I * σ) * b +
                (-2 * Complex.I * σ) * (-2 * Complex.I * σ) * 0 +
                0 * (-2 * Complex.I * σ) * (-2 * Complex.I * σ) - 0 * 0 * 0 = _
              have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
              linear_combination -(8 * σ ^ 2 * b) * hI2
            have h01 : M5r 0 1 = 2 * Complex.I * σ := rfl
            have h10 : (M5r.submatrix Fin.succ (Fin.succAbove (1 : Fin 5))) 0 0 = 2 * Complex.I * σ := rfl
            rw [h01, h10, hM3_eq, hM3]
            simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            linear_combination -(32 * σ ^ 4 * b) * hI2
          · intro i _ hi
            have hzero : (M5r.submatrix Fin.succ (Fin.succAbove (1 : Fin 5))) i 0 = 0 := by
              fin_cases i
              · exact absurd rfl hi
              all_goals rfl
            rw [hzero]; ring
          · simp
        · intro j _ hj
          have hzero : M5r 0 j = 0 := by
            fin_cases j
            · rfl
            · exact absurd rfl hj
            all_goals rfl
          rw [hzero]; ring
        · simp
      have h10 : ((tridiag7 0 b s σ).submatrix Fin.succ (Fin.succAbove (1 : Fin 7))) 0 0 =
          -2 * Complex.I * σ := rfl
      rw [h10, hM5_eq, hM5]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(128 * σ ^ 6 * b) * hI2
    · intro i _ hi
      have hzero : ((tridiag7 0 b s σ).submatrix Fin.succ (Fin.succAbove (1 : Fin 7))) i 0 = 0 := by
        fin_cases i
        · exact absurd rfl hi
        all_goals rfl
      rw [hzero]; ring
    · simp
  · intro j _ hj
    have hzero : tridiag7 0 b s σ 0 j = 0 := by
      fin_cases j
      · rfl
      · exact absurd rfl hj
      all_goals rfl
    rw [hzero]; ring
  · simp

/-- Exact determinant of `tridiag7` when `s = 0` (which occurs for `n = 1`, where `sin (3π) = 0`):
`(tridiag7 a b 0 σ).det = b * (a * b + 4 * σ^2)^2 * (a * b + 8 * σ^2)`. -/
theorem det_tridiag7_s_zero (a b σ : ℂ) :
    (tridiag7 a b 0 σ).det = b * (a * b + 4 * σ ^ 2) ^ 2 * (a * b + 8 * σ ^ 2) := by
  let e : (Fin 2 ⊕ (Fin 2 ⊕ Fin 3)) ≃ Fin 7 :=
    { toFun := fun x => match x with
        | Sum.inl 0 => 0
        | Sum.inl 1 => 1
        | Sum.inr (Sum.inl 0) => 5
        | Sum.inr (Sum.inl 1) => 6
        | Sum.inr (Sum.inr 0) => 2
        | Sum.inr (Sum.inr 1) => 3
        | Sum.inr (Sum.inr 2) => 4
      invFun := fun i => match i.val with
        | 0 => Sum.inl 0
        | 1 => Sum.inl 1
        | 2 => Sum.inr (Sum.inr 0)
        | 3 => Sum.inr (Sum.inr 1)
        | 4 => Sum.inr (Sum.inr 2)
        | 5 => Sum.inr (Sum.inl 0)
        | _ => Sum.inr (Sum.inl 1)
      left_inv := fun x => by
        rcases x with i | (i | i) <;> fin_cases i <;> rfl
      right_inv := fun i => by
        fin_cases i <;> rfl }
  let A1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => a | 0, 1 => -2 * Complex.I * σ | 1, 0 => -2 * Complex.I * σ | 1, 1 => b | _, _ => 0
  let A2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => b | 0, 1 => 2 * Complex.I * σ | 1, 0 => 2 * Complex.I * σ | 1, 1 => a | _, _ => 0
  let A3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => b | 0, 1 => -2 * Complex.I * σ | 1, 0 => -2 * Complex.I * σ
    | 1, 1 => a | 1, 2 => -2 * Complex.I * σ | 2, 1 => -2 * Complex.I * σ | 2, 2 => b | _, _ => 0
  have hsub : (tridiag7 a b 0 σ).submatrix e e =
      Matrix.fromBlocks A1 0 0 (Matrix.fromBlocks A2 0 0 A3) := by
    ext x y
    rcases x with i | (i | i) <;> rcases y with j | (j | j) <;> fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (change 0 - Complex.I * 0 = 0; ring)
      | (change -0 - Complex.I * 0 = 0; ring)
      | (change -0 + Complex.I * 0 = 0; ring)
      | (change 0 + Complex.I * 0 = 0; ring)
  rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁]
  have hA1 : A1.det = a * b + 4 * σ ^ 2 := by
    rw [Matrix.det_fin_two]
    change a * b - (-2 * Complex.I * σ) * (-2 * Complex.I * σ) = _
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(4 * σ ^ 2) * hI2
  have hA2 : A2.det = a * b + 4 * σ ^ 2 := by
    rw [Matrix.det_fin_two]
    change b * a - (2 * Complex.I * σ) * (2 * Complex.I * σ) = _
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(4 * σ ^ 2) * hI2
  have hA3 : A3.det = b * (a * b + 8 * σ ^ 2) := by
    rw [Matrix.det_fin_three]
    change b * a * b - b * (-2 * Complex.I * σ) * (-2 * Complex.I * σ) -
      (-2 * Complex.I * σ) * (-2 * Complex.I * σ) * b +
      (-2 * Complex.I * σ) * (-2 * Complex.I * σ) * 0 +
      0 * (-2 * Complex.I * σ) * (-2 * Complex.I * σ) - 0 * a * 0 = _
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(8 * b * σ ^ 2) * hI2
  rw [hA1, hA2, hA3]
  ring

/-- Exact determinant of `tridiag7` when `σ = 0` (which occurs at `θ = 0`):
`(tridiag7 a b s 0).det = a^3 * (b^2 + 2 * s^2)^2`. -/
theorem det_tridiag7_sigma_zero (a b s : ℂ) :
    (tridiag7 a b s 0).det = a ^ 3 * (b ^ 2 + 2 * s ^ 2) ^ 2 := by
  let e7 : (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)) ≃ Fin 7 :=
    { toFun := fun x => match x with
        | Sum.inl 0 => 0
        | Sum.inl 1 => 3
        | Sum.inl 2 => 6
        | Sum.inr (Sum.inl 0) => 1
        | Sum.inr (Sum.inl 1) => 2
        | Sum.inr (Sum.inr 0) => 4
        | Sum.inr (Sum.inr 1) => 5
      invFun := fun i => match i.val with
        | 0 => Sum.inl 0
        | 1 => Sum.inr (Sum.inl 0)
        | 2 => Sum.inr (Sum.inl 1)
        | 3 => Sum.inl 1
        | 4 => Sum.inr (Sum.inr 0)
        | 5 => Sum.inr (Sum.inr 1)
        | _ => Sum.inl 2
      left_inv := fun x => by rcases x with i | (i | i) <;> fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let D3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j =>
    match i.val, j.val with | 0, 0 => a | 1, 1 => a | 2, 2 => a | _, _ => 0
  let C1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => b | 0, 1 => s - Complex.I * s | 1, 0 => -s - Complex.I * s | 1, 1 => b | _, _ => 0
  let C2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => b | 0, 1 => -s + Complex.I * s | 1, 0 => s + Complex.I * s | 1, 1 => b | _, _ => 0
  have hsub7 : (tridiag7 a b s 0).submatrix e7 e7 =
      Matrix.fromBlocks D3 0 0 (Matrix.fromBlocks C1 0 0 C2) := by
    ext x y
    rcases x with i | (i | i) <;> rcases y with j | (j | j) <;> fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (change -2 * Complex.I * 0 = 0; ring)
      | (change 2 * Complex.I * 0 = 0; ring)
  rw [← Matrix.det_submatrix_equiv_self e7, hsub7, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁]
  have hD3 : D3.det = a ^ 3 := by
    rw [Matrix.det_fin_three]
    change a * a * a - a * 0 * 0 - 0 * 0 * a + 0 * 0 * 0 + 0 * 0 * 0 - 0 * a * 0 = _
    ring
  have hC1 : C1.det = b ^ 2 + 2 * s ^ 2 := by
    rw [Matrix.det_fin_two]
    change b * b - (s - Complex.I * s) * (-s - Complex.I * s) = _
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(s ^ 2) * hI2
  have hC2 : C2.det = b ^ 2 + 2 * s ^ 2 := by
    rw [Matrix.det_fin_two]
    change b * b - (-s + Complex.I * s) * (s + Complex.I * s) = _
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(s ^ 2) * hI2
  rw [hD3, hC1, hC2]
  ring

/-- Basis permutation decomposing `Fiber = (Fin 2 × Fin 2) × Fin 3` into `1 ⊕ (2 ⊕ 2) ⊕ 7` for the
`k = 0` momentum block of `W_axis n θ`. -/
def equivBlock0 : (Unit ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin 7)) ≃ Fiber where
  toFun
    | Sum.inl () => ((0, 0), 0)
    | Sum.inr (Sum.inl (Sum.inl 0)) => ((0, 1), 1)
    | Sum.inr (Sum.inl (Sum.inl 1)) => ((1, 0), 1)
    | Sum.inr (Sum.inl (Sum.inr 0)) => ((0, 1), 2)
    | Sum.inr (Sum.inl (Sum.inr 1)) => ((1, 1), 2)
    | Sum.inr (Sum.inr 0) => ((1, 0), 0)
    | Sum.inr (Sum.inr 1) => ((0, 0), 1)
    | Sum.inr (Sum.inr 2) => ((1, 1), 1)
    | Sum.inr (Sum.inr 3) => ((0, 1), 0)
    | Sum.inr (Sum.inr 4) => ((1, 0), 2)
    | Sum.inr (Sum.inr 5) => ((0, 0), 2)
    | Sum.inr (Sum.inr 6) => ((1, 1), 0)
  invFun
    | ((0, 0), 0) => Sum.inl ()
    | ((0, 1), 1) => Sum.inr (Sum.inl (Sum.inl 0))
    | ((1, 0), 1) => Sum.inr (Sum.inl (Sum.inl 1))
    | ((0, 1), 2) => Sum.inr (Sum.inl (Sum.inr 0))
    | ((1, 1), 2) => Sum.inr (Sum.inl (Sum.inr 1))
    | ((1, 0), 0) => Sum.inr (Sum.inr 0)
    | ((0, 0), 1) => Sum.inr (Sum.inr 1)
    | ((1, 1), 1) => Sum.inr (Sum.inr 2)
    | ((0, 1), 0) => Sum.inr (Sum.inr 3)
    | ((1, 0), 2) => Sum.inr (Sum.inr 4)
    | ((0, 0), 2) => Sum.inr (Sum.inr 5)
    | ((1, 1), 0) => Sum.inr (Sum.inr 6)
  left_inv x := by
    rcases x with ⟨⟩ | ((i | i) | i)
    · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  right_inv f := by
    rcases f with ⟨⟨i, j⟩, c⟩
    fin_cases i <;> fin_cases j <;> fin_cases c <;> rfl

/-- Explicit entrywise `match` formula for `gamma ax` on `Pinor = Fin 2 × Fin 2`. -/
def gammaMat (ax : Axis) : Spike :=
  Matrix.of fun p q =>
    match ax.val, p.1.val, p.2.val, q.1.val, q.2.val with
    | 0, 0, 0, 1, 0 => 1 | 0, 0, 1, 1, 1 => 1 | 0, 1, 0, 0, 0 => 1 | 0, 1, 1, 0, 1 => 1
    | 1, 0, 0, 1, 1 => -Complex.I | 1, 0, 1, 1, 0 => -Complex.I
    | 1, 1, 0, 0, 1 => Complex.I | 1, 1, 1, 0, 0 => Complex.I
    | 2, 0, 0, 1, 1 => -1 | 2, 0, 1, 1, 0 => 1 | 2, 1, 0, 0, 1 => 1 | 2, 1, 1, 0, 0 => -1
    | 3, 0, 0, 1, 0 => -Complex.I | 3, 0, 1, 1, 1 => Complex.I
    | 3, 1, 0, 0, 0 => Complex.I | 3, 1, 1, 0, 1 => -Complex.I
    | _, _, _, _, _ => 0

/-- `gamma 0 = gammaMat 0`. -/
theorem gamma_zero_eq_gammaMat : gamma 0 = gammaMat 0 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [gamma, gammaMat, sx]

/-- `gamma 1 = gammaMat 1`. -/
theorem gamma_one_eq_gammaMat : gamma 1 = gammaMat 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [gamma, gammaMat, sy, sx]

/-- `gamma 2 = gammaMat 2`. -/
theorem gamma_two_eq_gammaMat : gamma 2 = gammaMat 2 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [gamma, gammaMat, sy]

/-- `gamma 3 = gammaMat 3`. -/
theorem gamma_three_eq_gammaMat : gamma 3 = gammaMat 3 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [gamma, gammaMat, sy, sz]

/-- `gamma ax` equals `gammaMat ax` for all `ax : Axis`. -/
theorem gamma_eq_gammaMat (ax : Axis) : gamma ax = gammaMat ax := by
  have hax : ax = 0 ∨ ax = 1 ∨ ax = 2 ∨ ax = 3 := by fin_cases ax <;> decide
  rcases hax with rfl | rfl | rfl | rfl
  · exact gamma_zero_eq_gammaMat
  · exact gamma_one_eq_gammaMat
  · exact gamma_two_eq_gammaMat
  · exact gamma_three_eq_gammaMat

/-- Pure algebraic `12 × 12` template matching `blockD n (W_axis n θ) 0 m` in terms of
`a = m + 4 - 4 cos θ`, `b = m + 4 - 2 cos θ - 2 cos(3π/n)`, `s = sin(3π/n)`, `σ = sin θ`. -/
def blockW0_raw (a b s σ : ℂ) : Bundle :=
  (1 : Spike) ⊗ₖ (Matrix.of fun i j =>
    match i.val, j.val with | 0, 0 => a | 1, 1 => b | 2, 2 => b | _, _ => 0) +
  gammaMat 0 ⊗ₖ (Matrix.of fun i j =>
    match i.val, j.val with | 0, 1 => -Complex.I * σ | 1, 0 => -Complex.I * σ | 2, 2 => Complex.I * s | _, _ => 0) +
  gammaMat 1 ⊗ₖ (Matrix.of fun i j =>
    match i.val, j.val with | 0, 2 => σ | 1, 1 => Complex.I * s | 2, 0 => -σ | _, _ => 0) +
  gammaMat 2 ⊗ₖ (Matrix.of fun i j =>
    match i.val, j.val with | 0, 2 => -Complex.I * σ | 1, 1 => Complex.I * s | 2, 0 => -Complex.I * σ | _, _ => 0) +
  gammaMat 3 ⊗ₖ (Matrix.of fun i j =>
    match i.val, j.val with | 0, 1 => -σ | 1, 0 => σ | 2, 2 => Complex.I * s | _, _ => 0)

/-- Computable Gaussian integers `ℤ[i]` represented as `ℤ × ℤ` for fast `decide` verification
of the `12 × 12` linear basis matrices in `blockW0_raw_submatrix`. -/
abbrev GI := ℤ × ℤ

/-- Gaussian-integer addition. -/
def giAdd (u v : GI) : GI := (u.1 + v.1, u.2 + v.2)

/-- Gaussian-integer multiplication. -/
def giMul (u v : GI) : GI := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Coercion from `GI` to `ℂ`. -/
def giC (z : GI) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

/-- `giC` preserves addition. -/
theorem giC_add (u v : GI) : giC (giAdd u v) = giC u + giC v := by
  simp only [giC, giAdd]; push_cast; ring

/-- `giC` preserves multiplication. -/
theorem giC_mul (u v : GI) : giC (giMul u v) = giC u * giC v := by
  simp only [giC, giMul]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -((u.2 : ℂ) * (v.2 : ℂ)) * hI2

/-- Computable `4 × 4` identity on `Pinor` over `GI`. -/
def idSpikeGI (p q : Pinor) : GI :=
  if p = q then (1, 0) else (0, 0)

/-- Computable `4 × 4` gamma matrices on `Pinor` over `GI`. -/
def gammaGI (ax : Axis) (p q : Pinor) : GI :=
  match ax.val, p.1.val, p.2.val, q.1.val, q.2.val with
  | 0, 0, 0, 1, 0 => (1, 0) | 0, 0, 1, 1, 1 => (1, 0) | 0, 1, 0, 0, 0 => (1, 0) | 0, 1, 1, 0, 1 => (1, 0)
  | 1, 0, 0, 1, 1 => (0, -1) | 1, 0, 1, 1, 0 => (0, -1)
  | 1, 1, 0, 0, 1 => (0, 1) | 1, 1, 1, 0, 0 => (0, 1)
  | 2, 0, 0, 1, 1 => (-1, 0) | 2, 0, 1, 1, 0 => (1, 0) | 2, 1, 0, 0, 1 => (1, 0) | 2, 1, 1, 0, 0 => (-1, 0)
  | 3, 0, 0, 1, 0 => (0, -1) | 3, 0, 1, 1, 1 => (0, 1)
  | 3, 1, 0, 0, 0 => (0, 1) | 3, 1, 1, 0, 1 => (0, -1)
  | _, _, _, _, _ => (0, 0)

/-- `1 : Spike` equals `giC ∘ idSpikeGI`. -/
theorem one_spike_eq_giC (p q : Pinor) : (1 : Spike) p q = giC (idSpikeGI p q) := by
  by_cases h : p = q <;> simp [Matrix.one_apply, idSpikeGI, giC, h]

/-- `gammaMat 0` equals `giC ∘ gammaGI 0`. -/
theorem gammaMat_0_eq_giC (p q : Pinor) : gammaMat 0 p q = giC (gammaGI 0 p q) := by
  rcases p with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩
  rcases q with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩
  interval_cases i₁ <;> interval_cases j₁ <;> interval_cases i₂ <;> interval_cases j₂ <;>
    simp [gammaMat, gammaGI, giC]

/-- `gammaMat 1` equals `giC ∘ gammaGI 1`. -/
theorem gammaMat_1_eq_giC (p q : Pinor) : gammaMat 1 p q = giC (gammaGI 1 p q) := by
  rcases p with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩
  rcases q with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩
  interval_cases i₁ <;> interval_cases j₁ <;> interval_cases i₂ <;> interval_cases j₂ <;>
    simp [gammaMat, gammaGI, giC]

/-- `gammaMat 2` equals `giC ∘ gammaGI 2`. -/
theorem gammaMat_2_eq_giC (p q : Pinor) : gammaMat 2 p q = giC (gammaGI 2 p q) := by
  rcases p with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩
  rcases q with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩
  interval_cases i₁ <;> interval_cases j₁ <;> interval_cases i₂ <;> interval_cases j₂ <;>
    simp [gammaMat, gammaGI, giC]

/-- `gammaMat 3` equals `giC ∘ gammaGI 3`. -/
theorem gammaMat_3_eq_giC (p q : Pinor) : gammaMat 3 p q = giC (gammaGI 3 p q) := by
  rcases p with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩
  rcases q with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩
  interval_cases i₁ <;> interval_cases j₁ <;> interval_cases i₂ <;> interval_cases j₂ <;>
    simp [gammaMat, gammaGI, giC]

/-- `gammaMat ax` equals `giC ∘ gammaGI ax`. -/
theorem gammaMat_eq_giC (ax : Axis) (p q : Pinor) : gammaMat ax p q = giC (gammaGI ax p q) := by
  have hax : ax = 0 ∨ ax = 1 ∨ ax = 2 ∨ ax = 3 := by fin_cases ax <;> decide
  rcases hax with rfl | rfl | rfl | rfl
  · exact gammaMat_0_eq_giC p q
  · exact gammaMat_1_eq_giC p q
  · exact gammaMat_2_eq_giC p q
  · exact gammaMat_3_eq_giC p q

/-- The four `GI`-valued linear-coefficient matrices `(a, b, s, σ)` of `blockW0_raw`. -/
def blockW0_R (k : Fin 4) (f₁ f₂ : Fiber) : GI :=
  match k.val with
  | 0 => giMul (idSpikeGI f₁.1 f₂.1) (if f₁.2.val = 0 ∧ f₂.2.val = 0 then (1, 0) else (0, 0))
  | 1 => giMul (idSpikeGI f₁.1 f₂.1)
      (if (f₁.2.val = 1 ∧ f₂.2.val = 1) ∨ (f₁.2.val = 2 ∧ f₂.2.val = 2) then (1, 0) else (0, 0))
  | 2 =>
      let t0 := giMul (gammaGI 0 f₁.1 f₂.1) (if f₁.2.val = 2 ∧ f₂.2.val = 2 then (0, 1) else (0, 0))
      let t1 := giMul (gammaGI 1 f₁.1 f₂.1) (if f₁.2.val = 1 ∧ f₂.2.val = 1 then (0, 1) else (0, 0))
      let t2 := giMul (gammaGI 2 f₁.1 f₂.1) (if f₁.2.val = 1 ∧ f₂.2.val = 1 then (0, 1) else (0, 0))
      let t3 := giMul (gammaGI 3 f₁.1 f₂.1) (if f₁.2.val = 2 ∧ f₂.2.val = 2 then (0, 1) else (0, 0))
      giAdd (giAdd (giAdd t0 t1) t2) t3
  | _ =>
      let t0 := giMul (gammaGI 0 f₁.1 f₂.1)
        (if (f₁.2.val = 0 ∧ f₂.2.val = 1) ∨ (f₁.2.val = 1 ∧ f₂.2.val = 0) then (0, -1) else (0, 0))
      let t1 := giMul (gammaGI 1 f₁.1 f₂.1)
        (if f₁.2.val = 0 ∧ f₂.2.val = 2 then (1, 0) else if f₁.2.val = 2 ∧ f₂.2.val = 0 then (-1, 0) else (0, 0))
      let t2 := giMul (gammaGI 2 f₁.1 f₂.1)
        (if (f₁.2.val = 0 ∧ f₂.2.val = 2) ∨ (f₁.2.val = 2 ∧ f₂.2.val = 0) then (0, -1) else (0, 0))
      let t3 := giMul (gammaGI 3 f₁.1 f₂.1)
        (if f₁.2.val = 0 ∧ f₂.2.val = 1 then (-1, 0) else if f₁.2.val = 1 ∧ f₂.2.val = 0 then (1, 0) else (0, 0))
      giAdd (giAdd (giAdd t0 t1) t2) t3

/-- Computable `7 × 7` `GI`-valued linear-coefficient matrices `(a, b, s, σ)` of `tridiag7`. -/
def tridiag7_GI (k : ℕ) (i j : Fin 7) : GI :=
  match k, i.val, j.val with
  | 0, 0, 0 => (1, 0) | 0, 3, 3 => (1, 0) | 0, 6, 6 => (1, 0)
  | 1, 1, 1 => (1, 0) | 1, 2, 2 => (1, 0) | 1, 4, 4 => (1, 0) | 1, 5, 5 => (1, 0)
  | 2, 1, 2 => (1, -1) | 2, 2, 1 => (-1, -1) | 2, 4, 5 => (-1, 1) | 2, 5, 4 => (1, 1)
  | 3, 0, 1 => (0, -2) | 3, 1, 0 => (0, -2) | 3, 2, 3 => (0, -2) | 3, 3, 2 => (0, -2)
  | 3, 3, 4 => (0, -2) | 3, 4, 3 => (0, -2) | 3, 5, 6 => (0, 2) | 3, 6, 5 => (0, 2)
  | _, _, _ => (0, 0)

/-- The four `GI`-valued linear-coefficient target matrices `(a, b, s, σ)` of `blockW0_target`. -/
def blockW0_T (k : Fin 4)
    (x y : Unit ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin 7)) : GI :=
  match x, y with
  | Sum.inl (), Sum.inl () => if k.val = 0 then (1, 0) else (0, 0)
  | Sum.inr (Sum.inl (Sum.inl i)), Sum.inr (Sum.inl (Sum.inl j)) =>
      match k.val, i.val, j.val with
      | 1, 0, 0 => (1, 0) | 1, 1, 1 => (1, 0)
      | 2, 0, 1 => (1, 1) | 2, 1, 0 => (-1, 1)
      | _, _, _ => (0, 0)
  | Sum.inr (Sum.inl (Sum.inr i)), Sum.inr (Sum.inl (Sum.inr j)) =>
      match k.val, i.val, j.val with
      | 1, 0, 0 => (1, 0) | 1, 1, 1 => (1, 0)
      | 2, 0, 1 => (-1, 1) | 2, 1, 0 => (1, 1)
      | _, _, _ => (0, 0)
  | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => tridiag7_GI k.val i j
  | _, _ => (0, 0)

/-- **Machine-decided `4 × 12 × 12` Gaussian-integer verification:**
every linear basis matrix `blockW0_R k` permutes under `equivBlock0` to `blockW0_T k`. -/
theorem blockW0_GI_submatrix (k : Fin 4)
    (x y : Unit ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin 7)) :
    blockW0_R k (equivBlock0 x) (equivBlock0 y) = blockW0_T k x y := by
  revert k x y; decide

/-- Target `1 ⊕ (2 ⊕ 2) ⊕ 7` block-diagonal matrix for `blockW0_raw a b s σ`. -/
noncomputable def blockW0_target (a b s σ : ℂ) :
    Matrix (Unit ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin 7)) (Unit ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin 7)) ℂ :=
  let B1 : Matrix Unit Unit ℂ := Matrix.of fun _ _ => a
  let B2a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    match i.val, j.val with | 0, 0 => b | 0, 1 => s + Complex.I * s | 1, 0 => -s + Complex.I * s | 1, 1 => b | _, _ => 0
  let B2b : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    match i.val, j.val with | 0, 0 => b | 0, 1 => -s + Complex.I * s | 1, 0 => s + Complex.I * s | 1, 1 => b | _, _ => 0
  Matrix.fromBlocks B1 0 0 (Matrix.fromBlocks (Matrix.fromBlocks B2a 0 0 B2b) 0 0 (tridiag7 a b s σ))

/-- Entrywise linear expansion of `blockW0_raw a b s σ` in terms of `blockW0_R 0..3`. -/
theorem blockW0_raw_eq_lin (a b s σ : ℂ) (f₁ f₂ : Fiber) :
    blockW0_raw a b s σ f₁ f₂ =
      a * giC (blockW0_R 0 f₁ f₂) + b * giC (blockW0_R 1 f₁ f₂) +
      s * giC (blockW0_R 2 f₁ f₂) + σ * giC (blockW0_R 3 f₁ f₂) := by
  rcases f₁ with ⟨p₁, ⟨c₁, hc₁⟩⟩
  rcases f₂ with ⟨p₂, ⟨c₂, hc₂⟩⟩
  have h0 : (0 : Fin 4).val = 0 := rfl
  have h1 : (1 : Fin 4).val = 1 := rfl
  have h2 : (2 : Fin 4).val = 2 := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  simp only [blockW0_raw, blockW0_R, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, one_spike_eq_giC, gammaMat_eq_giC, h0, h1, h2, h3]
  interval_cases c₁ <;> interval_cases c₂ <;>
    simp only [giC_add, giC_mul, ↓reduceIte, and_false, and_true,
      or_true, or_false, show ¬(0 = 1) by decide, show ¬(0 = 2) by decide,
      show ¬(1 = 0) by decide, show ¬(1 = 2) by decide, show ¬(2 = 0) by decide,
      show ¬(2 = 1) by decide] <;>
    simp only [giC, Int.cast_zero, Int.cast_one, Int.cast_neg] <;> ring

/-- Entrywise linear expansion of `tridiag7 a b s σ` for rows `i.val < 4`. -/
theorem tridiag7_eq_lin_lo (a b s σ : ℂ) (i j : Fin 7) (hi : i.val < 4) :
    tridiag7 a b s σ i j =
      a * giC (tridiag7_GI 0 i j) + b * giC (tridiag7_GI 1 i j) +
      s * giC (tridiag7_GI 2 i j) + σ * giC (tridiag7_GI 3 i j) := by
  rcases i with ⟨i, hlt⟩; rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp only [tridiag7, tridiag7_GI, Matrix.of_apply, giC,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat] <;> ring

/-- Entrywise linear expansion of `tridiag7 a b s σ` for rows `4 ≤ i.val`. -/
theorem tridiag7_eq_lin_hi (a b s σ : ℂ) (i j : Fin 7) (hi : 4 ≤ i.val) :
    tridiag7 a b s σ i j =
      a * giC (tridiag7_GI 0 i j) + b * giC (tridiag7_GI 1 i j) +
      s * giC (tridiag7_GI 2 i j) + σ * giC (tridiag7_GI 3 i j) := by
  rcases i with ⟨i, hlt⟩; rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp only [tridiag7, tridiag7_GI, Matrix.of_apply, giC,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat] <;> ring

/-- Entrywise linear expansion of `tridiag7 a b s σ` in terms of `tridiag7_GI 0..3`. -/
theorem tridiag7_eq_lin (a b s σ : ℂ) (i j : Fin 7) :
    tridiag7 a b s σ i j =
      a * giC (tridiag7_GI 0 i j) + b * giC (tridiag7_GI 1 i j) +
      s * giC (tridiag7_GI 2 i j) + σ * giC (tridiag7_GI 3 i j) := by
  by_cases hi : i.val < 4
  · exact tridiag7_eq_lin_lo a b s σ i j hi
  · exact tridiag7_eq_lin_hi a b s σ i j (by omega)

/-- Entrywise linear expansion of `blockW0_target a b s σ` in terms of `blockW0_T 0..3`. -/
theorem blockW0_target_eq_lin (a b s σ : ℂ)
    (x y : Unit ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin 7)) :
    blockW0_target a b s σ x y =
      a * giC (blockW0_T 0 x y) + b * giC (blockW0_T 1 x y) +
      s * giC (blockW0_T 2 x y) + σ * giC (blockW0_T 3 x y) := by
  rcases x with ⟨⟩ | ((i | i) | i) <;> rcases y with ⟨⟩ | ((j | j) | j)
  · simp [blockW0_target, blockW0_T, giC]
  · simp [blockW0_target, blockW0_T, giC]
  · simp [blockW0_target, blockW0_T, giC]
  · simp [blockW0_target, blockW0_T, giC]
  · simp [blockW0_target, blockW0_T, giC]
  · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> simp [blockW0_target, blockW0_T, giC] <;> ring
  · simp [blockW0_target, blockW0_T, giC]
  · simp [blockW0_target, blockW0_T, giC]
  · simp [blockW0_target, blockW0_T, giC]
  · simp [blockW0_target, blockW0_T, giC]
  · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> simp [blockW0_target, blockW0_T, giC] <;> ring
  · simp [blockW0_target, blockW0_T, giC]
  · simp [blockW0_target, blockW0_T, giC]
  · simp [blockW0_target, blockW0_T, giC]
  · simp [blockW0_target, blockW0_T, giC]
  · simpa [blockW0_target, blockW0_T] using tridiag7_eq_lin a b s σ i j

/-- Exact `1 ⊕ 2 ⊕ 2 ⊕ 7` block-diagonalization of `blockW0_raw a b s σ` under `equivBlock0`. -/
theorem blockW0_raw_submatrix (a b s σ : ℂ) :
    (blockW0_raw a b s σ).submatrix equivBlock0 equivBlock0 = blockW0_target a b s σ := by
  ext x y
  rw [Matrix.submatrix_apply, blockW0_raw_eq_lin, blockW0_target_eq_lin]
  simp only [blockW0_GI_submatrix]

/-- Pure algebraic template for `modePhase n 0 ax • colour (W_axis n θ ax)`. -/
def S0_mat (g c3 s σ : ℂ) (ax : Axis) : Mat :=
  Matrix.of fun i j =>
    match ax.val, i.val, j.val with
    | 0, 0, 0 => g
    | 0, 0, 1 => -Complex.I * σ
    | 0, 1, 0 => -Complex.I * σ
    | 0, 1, 1 => g
    | 0, 2, 2 => c3 + Complex.I * s
    | 1, 0, 0 => g
    | 1, 0, 2 => σ
    | 1, 1, 1 => c3 + Complex.I * s
    | 1, 2, 0 => -σ
    | 1, 2, 2 => g
    | 2, 0, 0 => g
    | 2, 0, 2 => -Complex.I * σ
    | 2, 1, 1 => c3 + Complex.I * s
    | 2, 2, 0 => -Complex.I * σ
    | 2, 2, 2 => g
    | 3, 0, 0 => g
    | 3, 0, 1 => -σ
    | 3, 1, 0 => σ
    | 3, 1, 1 => g
    | 3, 2, 2 => c3 + Complex.I * s
    | _, _, _ => 0

/-- Phase scaling of `W_mat_raw` on axis `0`. -/
theorem phase_smul_W_mat_raw_0 {ζ ζi ζ2 g c3 s σ : ℂ}
    (h1 : ζ * ζi = 1) (h2 : ζ * ζ2 = c3 + Complex.I * s) :
    ζ • W_mat_raw ζi ζ2 g σ 0 = S0_mat g c3 s σ 0 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have ha0 : (0 : Axis).val = 0 := rfl
  interval_cases i <;> interval_cases j <;>
    simp only [W_mat_raw, S0_mat, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ha0, mul_zero]
  all_goals first
    | exact h2
    | (linear_combination g * h1)
    | (linear_combination (-Complex.I * σ) * h1)

/-- Phase scaling of `W_mat_raw` on axis `1`. -/
theorem phase_smul_W_mat_raw_1 {ζ ζi ζ2 g c3 s σ : ℂ}
    (h1 : ζ * ζi = 1) (h2 : ζ * ζ2 = c3 + Complex.I * s) :
    ζ • W_mat_raw ζi ζ2 g σ 1 = S0_mat g c3 s σ 1 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have ha1 : (1 : Axis).val = 1 := rfl
  interval_cases i <;> interval_cases j <;>
    simp only [W_mat_raw, S0_mat, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ha1, mul_zero]
  all_goals first
    | exact h2
    | (linear_combination g * h1)
    | (linear_combination σ * h1)
    | (linear_combination (-σ) * h1)

/-- Phase scaling of `W_mat_raw` on axis `2`. -/
theorem phase_smul_W_mat_raw_2 {ζ ζi ζ2 g c3 s σ : ℂ}
    (h1 : ζ * ζi = 1) (h2 : ζ * ζ2 = c3 + Complex.I * s) :
    ζ • W_mat_raw ζi ζ2 g σ 2 = S0_mat g c3 s σ 2 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have ha2 : (2 : Axis).val = 2 := rfl
  interval_cases i <;> interval_cases j <;>
    simp only [W_mat_raw, S0_mat, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ha2, mul_zero]
  all_goals first
    | exact h2
    | (linear_combination g * h1)
    | (linear_combination (-Complex.I * σ) * h1)

/-- Phase scaling of `W_mat_raw` on axis `3`. -/
theorem phase_smul_W_mat_raw_3 {ζ ζi ζ2 g c3 s σ : ℂ}
    (h1 : ζ * ζi = 1) (h2 : ζ * ζ2 = c3 + Complex.I * s) :
    ζ • W_mat_raw ζi ζ2 g σ 3 = S0_mat g c3 s σ 3 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have ha3 : (3 : Axis).val = 3 := rfl
  interval_cases i <;> interval_cases j <;>
    simp only [W_mat_raw, S0_mat, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ha3, mul_zero]
  all_goals first
    | exact h2
    | (linear_combination g * h1)
    | (linear_combination σ * h1)
    | (linear_combination (-σ) * h1)

/-- Pure algebraic phase scaling of `W_mat_raw` to `S0_mat`. -/
theorem phase_smul_W_mat_raw {ζ ζi ζ2 g c3 s σ : ℂ}
    (h1 : ζ * ζi = 1) (h2 : ζ * ζ2 = c3 + Complex.I * s) (ax : Axis) :
    ζ • W_mat_raw ζi ζ2 g σ ax = S0_mat g c3 s σ ax := by
  have hax : ax = 0 ∨ ax = 1 ∨ ax = 2 ∨ ax = 3 := by fin_cases ax <;> decide
  rcases hax with rfl | rfl | rfl | rfl
  · exact phase_smul_W_mat_raw_0 h1 h2
  · exact phase_smul_W_mat_raw_1 h1 h2
  · exact phase_smul_W_mat_raw_2 h1 h2
  · exact phase_smul_W_mat_raw_3 h1 h2

/-- Explicit evaluation of `modePhase n 0 ax • colour (W_axis n θ ax)` for each axis `ax`. -/
theorem modePhase_zero_smul_W_axis (n : Side) (θ : ℝ) (ax : Axis) :
    modePhase n 0 ax • colour (W_axis n θ ax) =
      S0_mat (Real.cos θ : ℂ) (Real.cos (3 * Real.pi / (n.val : ℝ)) : ℂ)
        (Real.sin (3 * Real.pi / (n.val : ℝ)) : ℂ) (Real.sin θ : ℂ) ax := by
  have hmode0 : modePhase n 0 ax = Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ)) := by
    unfold modePhase
    have h0 : ((0 : Site n) ax).val = 0 := by simp
    rw [h0]; simp
  have hζ_mul_inv :
      Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hζ_mul_sq :
      Complex.exp (Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ)) =
      (Real.cos (3 * Real.pi / (n.val : ℝ)) : ℂ) +
        Complex.I * (Real.sin (3 * Real.pi / (n.val : ℝ)) : ℂ) := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((Real.pi / (n.val : ℝ) : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) =
        ((3 * Real.pi / (n.val : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [hmode0, colour_W_axis]
  exact phase_smul_W_mat_raw hζ_mul_inv hζ_mul_sq ax

/-- Hermitian sum identity for `S0_mat g c3 s σ` under real-starred parameters. -/
theorem S0_mat_H_sum {m g c3 s σ : ℂ}
    (hg : star g = g) (hc3 : star c3 = c3) (hs : star s = s) (hσ : star σ = σ) :
    m • (1 : Mat) +
      ∑ ax : Axis, ((1 : Mat) - (2 : ℂ)⁻¹ • (S0_mat g c3 s σ ax + star (S0_mat g c3 s σ ax))) =
      Matrix.of fun i j =>
        match i.val, j.val with
        | 0, 0 => m + 4 - 4 * g
        | 1, 1 => m + 4 - 2 * g - 2 * c3
        | 2, 2 => m + 4 - 2 * g - 2 * c3
        | _, _ => 0 := by
  have hI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Fin.sum_univ_four, S0_mat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fin.mk.injEq,
      show (0 : Axis).val = 0 from rfl, show (1 : Axis).val = 1 from rfl,
      show (2 : Axis).val = 2 from rfl, show (3 : Axis).val = 3 from rfl,
      star_add, star_mul', star_neg, star_zero, hg, hc3, hs, hσ, hI, ↓reduceIte,
      show ¬(0 = 1) by decide, show ¬(0 = 2) by decide, show ¬(1 = 0) by decide,
      show ¬(1 = 2) by decide, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide]
  all_goals ring

/-- Skew-Hermitian parts of `S0_mat g c3 s σ` on all four axes. -/
theorem S0_mat_K_eq {g c3 s σ : ℂ}
    (hg : star g = g) (hc3 : star c3 = c3) (hs : star s = s) (hσ : star σ = σ) :
    ((2 : ℂ)⁻¹ • (S0_mat g c3 s σ 0 - star (S0_mat g c3 s σ 0)) =
      Matrix.of fun i j => match i.val, j.val with
        | 0, 1 => -Complex.I * σ | 1, 0 => -Complex.I * σ | 2, 2 => Complex.I * s | _, _ => 0) ∧
    ((2 : ℂ)⁻¹ • (S0_mat g c3 s σ 1 - star (S0_mat g c3 s σ 1)) =
      Matrix.of fun i j => match i.val, j.val with
        | 0, 2 => σ | 1, 1 => Complex.I * s | 2, 0 => -σ | _, _ => 0) ∧
    ((2 : ℂ)⁻¹ • (S0_mat g c3 s σ 2 - star (S0_mat g c3 s σ 2)) =
      Matrix.of fun i j => match i.val, j.val with
        | 0, 2 => -Complex.I * σ | 1, 1 => Complex.I * s | 2, 0 => -Complex.I * σ | _, _ => 0) ∧
    ((2 : ℂ)⁻¹ • (S0_mat g c3 s σ 3 - star (S0_mat g c3 s σ 3)) =
      Matrix.of fun i j => match i.val, j.val with
        | 0, 1 => -σ | 1, 0 => σ | 2, 2 => Complex.I * s | _, _ => 0) := by
  have hI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp only [S0_mat, Matrix.smul_apply, Matrix.sub_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul,
        show (0 : Axis).val = 0 from rfl, star_add, star_mul', star_neg, star_zero,
        hg, hc3, hs, hσ, hI]
    all_goals ring
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp only [S0_mat, Matrix.smul_apply, Matrix.sub_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul,
        show (1 : Axis).val = 1 from rfl, star_add, star_mul', star_neg, star_zero,
        hg, hc3, hs, hσ, hI]
    all_goals ring
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp only [S0_mat, Matrix.smul_apply, Matrix.sub_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul,
        show (2 : Axis).val = 2 from rfl, star_add, star_mul', star_neg, star_zero,
        hg, hc3, hs, hσ, hI]
    all_goals ring
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp only [S0_mat, Matrix.smul_apply, Matrix.sub_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul,
        show (3 : Axis).val = 3 from rfl, star_add, star_mul', star_neg, star_zero,
        hg, hc3, hs, hσ, hI]
    all_goals ring

/-- Exact `1 ⊕ 2 ⊕ 2 ⊕ 7` factorization of the `k = 0` block determinant of `W_axis n θ`
for **every** `n : Side`, `θ : ℝ`, and `m : ℝ`:
`(blockD n (W_axis n θ) 0 m).det = a * (b^2 + 2 * s^2)^2 * (tridiag7 a b s σ).det`,
where `a = m + 4 - 4 cos θ`, `b = m + 4 - 2 cos θ - 2 cos(3π/n)`, `s = sin(3π/n)`, `σ = sin θ`. -/
theorem det_blockD_W_zero (n : Side) (θ m : ℝ) :
    let a : ℂ := ((m + 4 - 4 * Real.cos θ : ℝ) : ℂ)
    let b : ℂ := ((m + 4 - 2 * Real.cos θ - 2 * Real.cos (3 * Real.pi / (n.val : ℝ)) : ℝ) : ℂ)
    let s : ℂ := (Real.sin (3 * Real.pi / (n.val : ℝ)) : ℂ)
    let σ : ℂ := (Real.sin θ : ℂ)
    (blockD n (W_axis n θ) 0 m).det = a * (b ^ 2 + 2 * s ^ 2) ^ 2 * (tridiag7 a b s σ).det := by
  intro a b s σ
  set g : ℂ := (Real.cos θ : ℂ)
  set c3 : ℂ := (Real.cos (3 * Real.pi / (n.val : ℝ)) : ℂ)
  have ha_eq : (m : ℂ) + 4 - 4 * g = a := by dsimp only [a, g]; push_cast; ring
  have hb_eq : (m : ℂ) + 4 - 2 * g - 2 * c3 = b := by dsimp only [b, g, c3]; push_cast; ring
  have hterm : ∀ ax : Axis,
      (1 : Bundle) - (lo ax ⊗ₖ S0_mat g c3 s σ ax + hi ax ⊗ₖ star (S0_mat g c3 s σ ax)) =
      (1 : Spike) ⊗ₖ ((1 : Mat) - (2 : ℂ)⁻¹ • (S0_mat g c3 s σ ax + star (S0_mat g c3 s σ ax))) +
      gammaMat ax ⊗ₖ ((2 : ℂ)⁻¹ • (S0_mat g c3 s σ ax - star (S0_mat g c3 s σ ax))) := fun ax => by
    rw [← gamma_eq_gammaMat ax, lo, hi]
    ext ⟨p₁, c₁⟩ ⟨p₂, c₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases hp : p₁ = p₂ <;> by_cases hc : c₁ = c₂ <;> simp [hp, hc] <;> ring
  have hH := S0_mat_H_sum (m := (m : ℂ))
    (Complex.conj_ofReal (Real.cos θ)) (Complex.conj_ofReal (Real.cos (3 * Real.pi / (n.val : ℝ))))
    (Complex.conj_ofReal (Real.sin (3 * Real.pi / (n.val : ℝ)))) (Complex.conj_ofReal (Real.sin θ))
  rw [ha_eq, hb_eq] at hH
  obtain ⟨hK0, hK1, hK2, hK3⟩ := S0_mat_K_eq
    (Complex.conj_ofReal (Real.cos θ)) (Complex.conj_ofReal (Real.cos (3 * Real.pi / (n.val : ℝ))))
    (Complex.conj_ofReal (Real.sin (3 * Real.pi / (n.val : ℝ)))) (Complex.conj_ofReal (Real.sin θ))
  have hD_eq : blockD n (W_axis n θ) 0 m = blockW0_raw a b s σ := by
    have h1 : blockD n (W_axis n θ) 0 m =
        (m : ℂ) • ((1 : Spike) ⊗ₖ (1 : Mat)) +
        ∑ ax : Axis, ((1 : Bundle) -
          (lo ax ⊗ₖ S0_mat g c3 s σ ax + hi ax ⊗ₖ star (S0_mat g c3 s σ ax))) := by
      unfold blockD
      rw [Matrix.one_kronecker_one]
      congr 1
      refine Finset.sum_congr rfl fun ax _ => ?_
      rw [Matrix.mul_smul, Matrix.mul_smul, lace, lace, ← Matrix.kronecker_smul,
        ← Matrix.kronecker_smul, ← star_smul, modePhase_zero_smul_W_axis]
    have hksum : ∀ f : Axis → Mat,
        (∑ ax : Axis, ((1 : Spike) ⊗ₖ f ax)) = (1 : Spike) ⊗ₖ (∑ ax : Axis, f ax) := fun f => by
      ext ⟨p₁, c₁⟩ ⟨p₂, c₂⟩
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    rw [h1]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← add_assoc, ← Matrix.kronecker_smul,
      hksum, ← Matrix.kronecker_add, hH, Fin.sum_univ_four,
      hK0, hK1, hK2, hK3]
    unfold blockW0_raw
    abel
  rw [hD_eq, ← Matrix.det_submatrix_equiv_self equivBlock0, blockW0_raw_submatrix]
  unfold blockW0_target
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_unique]
  have hB2a : (Matrix.of fun (i j : Fin 2) =>
      match i.val, j.val with | 0, 0 => b | 0, 1 => s + Complex.I * s | 1, 0 => -s + Complex.I * s | 1, 1 => b | _, _ => 0).det =
      b ^ 2 + 2 * s ^ 2 := by
    rw [Matrix.det_fin_two]
    change b * b - (s + Complex.I * s) * (-s + Complex.I * s) = _
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(s ^ 2) * hI2
  have hB2b : (Matrix.of fun (i j : Fin 2) =>
      match i.val, j.val with | 0, 0 => b | 0, 1 => -s + Complex.I * s | 1, 0 => s + Complex.I * s | 1, 1 => b | _, _ => 0).det =
      b ^ 2 + 2 * s ^ 2 := by
    rw [Matrix.det_fin_two]
    change b * b - (-s + Complex.I * s) * (s + Complex.I * s) = _
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(s ^ 2) * hI2
  rw [hB2a, hB2b]
  change a * ((b ^ 2 + 2 * s ^ 2) * (b ^ 2 + 2 * s ^ 2) * (tridiag7 a b s σ).det) = _
  ring

/-- **Exact closed-form polynomial on `n = 1` for every `θ : ℝ` and every `m : ℝ`:**
`(bareD t (W_config 1 θ) m).det = a * b^5 * (a * b + 4 * sin^2 θ)^2 * (a * b + 8 * sin^2 θ)`
where `a = m + 4 - 4 cos θ` and `b = m + 6 - 2 cos θ`. -/
theorem det_bareD_side_one_W_poly (t : Site 1) (θ m : ℝ) :
    let a : ℝ := m + 4 - 4 * Real.cos θ
    let b : ℝ := m + 6 - 2 * Real.cos θ
    let σ : ℝ := Real.sin θ
    (bareD t (W_config 1 θ) m).det =
      ((a * b ^ 5 * (a * b + 4 * σ ^ 2) ^ 2 * (a * b + 8 * σ ^ 2) : ℝ) : ℂ) := by
  intro a b σ
  change (bareD t (fun e => W_axis 1 θ e.2) m).det = _
  rw [det_bareD_const_eq_prod]
  have hunique : (∏ k : Site 1, (blockD 1 (W_axis 1 θ) k m).det) =
      (blockD 1 (W_axis 1 θ) 0 m).det := by
    rw [Finset.prod_eq_single (0 : Site 1)]
    · intro k _ hk
      exfalso; apply hk
      ext ax
      haveI : NeZero (1 : Side).val := ⟨(1 : Side).pos.ne'⟩
      have hval : (k ax).val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt (k ax))
      exact (ZMod.val_eq_zero (k ax)).mp hval
    · simp
  rw [hunique, det_blockD_W_zero]
  have hcos3 : Real.cos (3 * Real.pi / ((1 : Side).val : ℝ)) = -1 := by
    simp only [PNat.val_ofNat, Nat.cast_one, div_one]
    have h3 : (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi := by ring
    rw [h3, Real.cos_add_two_pi, Real.cos_pi]
  have hsin3 : Real.sin (3 * Real.pi / ((1 : Side).val : ℝ)) = 0 := by
    simp only [PNat.val_ofNat, Nat.cast_one, div_one]
    have h3 : (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi := by ring
    rw [h3, Real.sin_add_two_pi, Real.sin_pi]
  have hb_eq : m + 4 - 2 * Real.cos θ - 2 * Real.cos (3 * Real.pi / ((1 : Side).val : ℝ)) = b := by
    rw [hcos3]; dsimp only [b]; ring
  rw [hb_eq, hsin3, Complex.ofReal_zero, det_tridiag7_s_zero]
  dsimp only [a, b, σ]
  push_cast
  ring

/-- **Explicit Gaussian-integer witness on `n = 1` (`W_config 1 (Real.pi / 2)`):**
For every `t : Site 1` and every `m : ℝ`,
`(bareD t (W_config 1 (Real.pi / 2)) m).det = ((m + 4) * (m + 6)^5 * ((m + 5)^2 + 3)^2 * ((m + 5)^2 + 7) : ℂ)`. -/
theorem det_bareD_side_one_witness_poly (t : Site 1) (m : ℝ) :
    (bareD t (W_config 1 (Real.pi / 2)) m).det =
      (((m + 4) * (m + 6) ^ 5 * ((m + 5) ^ 2 + 3) ^ 2 * ((m + 5) ^ 2 + 7) : ℝ) : ℂ) := by
  have h := det_bareD_side_one_W_poly t (Real.pi / 2) m
  rw [h]
  congr 1
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- At `m = -5` on `n = 1`, `(bareD t (W_config 1 (Real.pi / 2)) (-5)).det.re = -63 < 0`. -/
theorem det_bareD_side_one_witness_neg_five (t : Site 1) :
    (bareD t (W_config 1 (Real.pi / 2)) (-5)).det.re = -63 ∧
    (bareD t (W_config 1 (Real.pi / 2)) (-5)).det.re < 0 := by
  have h := congrArg Complex.re (det_bareD_side_one_witness_poly t (-5))
  rw [Complex.ofReal_re] at h
  norm_num at h
  exact ⟨h, by linarith⟩

/-- **Exact `n = 1` sign dichotomy for ANY injective six-flavor bare-mass assignment:**
For `n = 1` and any `R : Regulator 1 6` with `Function.Injective R.m`,
`(∃ U : Grid 1, R.gaugeRate U < 0) ↔ (∃ i : Flavor 6, -8 < R.m i ∧ R.m i < 0)`. -/
theorem exists_neg_gaugeRate_iff_on_side_one (R : Regulator 1 6) (hinj : Injective R.m) :
    (∃ U : Grid 1, R.gaugeRate U < 0) ↔ (∃ i : Flavor 6, -8 < R.m i ∧ R.m i < 0) := by
  constructor
  · rintro ⟨U, hneg⟩
    by_contra hall
    push Not at hall
    have hnn : 0 ≤ R.gaugeRate U := by
      refine mul_nonneg (bare_pos R.β U).le (Finset.prod_nonneg fun i _ => ?_)
      by_cases h8 : R.m i ≤ -8
      · exact det_nonneg_of_le_neg_eight R.t U h8
      · push Not at h8
        exact det_sign R.t U (hall i h8)
    linarith
  · intro hex
    let S : Finset (Flavor 6) := Finset.univ.filter fun i => -8 < R.m i ∧ R.m i < 0
    have hSne : S.Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀S, hi₀_min⟩ := S.exists_min_image R.m hSne
    have hi₀_in : -8 < R.m i₀ ∧ R.m i₀ < 0 := (Finset.mem_filter.mp hi₀S).2
    let upper : Finset ℝ :=
      ({(0 : ℝ)} ∪ (Finset.univ.filter fun j => R.m i₀ < R.m j).image R.m)
    have hup_ne : upper.Nonempty := ⟨0, Finset.mem_union_left _ (Finset.mem_singleton_self 0)⟩
    obtain ⟨M_up, hM_up_mem, hM_up_le⟩ := upper.exists_min_image id hup_ne
    have hM_up_gt : R.m i₀ < M_up := by
      rcases Finset.mem_union.mp hM_up_mem with h0 | himg
      · rw [Finset.mem_singleton.mp h0]; exact hi₀_in.2
      · rcases Finset.mem_image.mp himg with ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp hj).2
    have hM_up_le0 : M_up ≤ 0 :=
      hM_up_le 0 (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
    -- Pick m₀ strictly between R.m i₀ and M_up, close enough to R.m i₀ that a*b + 4*σ^2 > 0
    let c₀ : ℝ := 1 + R.m i₀ / 4
    have hc₀_gt : -1 < c₀ := by dsimp only [c₀]; linarith
    have hc₀_lt : c₀ < 1 := by dsimp only [c₀]; linarith
    have hpos_gap : 0 < 1 - c₀ ^ 2 := by nlinarith
    have hpos_b0 : 0 < 2 * (c₀ + 1) := by linarith
    let δ : ℝ := min ((M_up - R.m i₀) / 2)
      (min ((c₀ + 1) / 2) (min (1 - c₀) ((1 - c₀ ^ 2) / (2 * (c₀ + 2)))))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      refine lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) ?_))
      exact div_pos hpos_gap (by linarith)
    let m₀ : ℝ := R.m i₀ + δ
    have hm₀_gt : R.m i₀ < m₀ := by dsimp only [m₀]; linarith
    have hm₀_lt_up : m₀ < M_up := by
      have hle : δ ≤ (M_up - R.m i₀) / 2 := min_le_left _ _
      dsimp only [m₀]; linarith
    have hm₀_gt_neg8 : -8 < m₀ := by linarith
    have hm₀_lt_0 : m₀ < 0 := by linarith
    let c : ℝ := 1 + m₀ / 4
    have hc_gt : -1 < c := by dsimp only [c]; linarith
    have hc_lt : c < 1 := by dsimp only [c]; linarith
    let θ : ℝ := Real.arccos c
    have hcos_θ : Real.cos θ = c := Real.cos_arccos hc_gt.le hc_lt.le
    have hsin_sq : Real.sin θ ^ 2 = 1 - c ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ
      rw [hcos_θ] at this; linarith
    have hm0_eq : 4 - 4 * Real.cos θ = -m₀ := by rw [hcos_θ]; dsimp only [c]; ring
    refine ⟨W_config 1 θ, ?_⟩
    unfold Regulator.gaugeRate
    refine mul_neg_of_pos_of_neg (bare_pos R.β _) ?_
    have hdet_eval : ∀ j : Flavor 6,
        (bareD R.t (W_config 1 θ) (R.m j)).det.re =
          (R.m j - m₀) * (R.m j - m₀ + 2 * (c + 1)) ^ 5 *
            ((R.m j - m₀) * (R.m j - m₀ + 2 * (c + 1)) + 4 * (1 - c ^ 2)) ^ 2 *
            ((R.m j - m₀) * (R.m j - m₀ + 2 * (c + 1)) + 8 * (1 - c ^ 2)) := fun j => by
      have h := congrArg Complex.re (det_bareD_side_one_W_poly R.t θ (R.m j))
      rw [Complex.ofReal_re] at h
      rw [h, hsin_sq, hcos_θ]
      have ha : R.m j + 4 - 4 * c = R.m j - m₀ := by dsimp only [c]; ring
      have hb : R.m j + 6 - 2 * c = R.m j - m₀ + 2 * (c + 1) := by dsimp only [c]; ring
      rw [ha, hb]
    have hneg_i0 : (bareD R.t (W_config 1 θ) (R.m i₀)).det.re < 0 := by
      rw [hdet_eval i₀]
      have ha_eq : R.m i₀ - m₀ = -δ := by dsimp only [m₀]; ring
      have hδ_le1 : δ ≤ (c₀ + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_le2 : δ ≤ 1 - c₀ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hδ_le3 : δ ≤ (1 - c₀ ^ 2) / (2 * (c₀ + 2)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hc_eq : c = c₀ + δ / 4 := by dsimp only [c, c₀, m₀]; ring
      have hb_pos : 0 < R.m i₀ - m₀ + 2 * (c + 1) := by rw [ha_eq, hc_eq]; linarith
      have hquad_pos : 0 < (R.m i₀ - m₀) * (R.m i₀ - m₀ + 2 * (c + 1)) + 4 * (1 - c ^ 2) := by
        have h1 : 1 - c ^ 2 ≥ (1 - c₀ ^ 2) / 2 := by
          have hc_diff : c ^ 2 - c₀ ^ 2 = (c + c₀) * (δ / 4) := by rw [hc_eq]; ring
          have hbound : (c + c₀) * (δ / 4) ≤ (1 - c₀ ^ 2) / 2 := by
            have hcc : c + c₀ ≤ 2 := by linarith
            have hδ_small : δ ≤ 1 - c₀ ^ 2 := by
              have hden : 1 ≤ 2 * (c₀ + 2) := by linarith
              calc δ ≤ (1 - c₀ ^ 2) / (2 * (c₀ + 2)) := hδ_le3
                _ ≤ (1 - c₀ ^ 2) / 1 := div_le_div_of_nonneg_left hpos_gap.le zero_lt_one hden
                _ = 1 - c₀ ^ 2 := div_one _
            have hmul : (c + c₀) * (δ / 4) ≤ 2 * ((1 - c₀ ^ 2) / 4) :=
              mul_le_mul hcc (by linarith) (by positivity) (by norm_num)
            linarith
          linarith
        have h2 : δ * (2 * (c + 1) - δ) ≤ 1 - c₀ ^ 2 := by
          have h2c : 2 * (c + 1) - δ ≤ 2 * (c₀ + 2) := by rw [hc_eq]; linarith
          have hδc : δ * (2 * (c₀ + 2)) ≤ 1 - c₀ ^ 2 := (le_div_iff₀ (by linarith)).mp hδ_le3
          calc δ * (2 * (c + 1) - δ) ≤ δ * (2 * (c₀ + 2)) := mul_le_mul_of_nonneg_left h2c hδ_pos.le
            _ ≤ 1 - c₀ ^ 2 := hδc
        rw [ha_eq]
        have hrew : -δ * (-δ + 2 * (c + 1)) = -(δ * (2 * (c + 1) - δ)) := by ring
        rw [hrew]; linarith
      have hquad8_pos : 0 < (R.m i₀ - m₀) * (R.m i₀ - m₀ + 2 * (c + 1)) + 8 * (1 - c ^ 2) := by
        have h1c : 0 < 1 - c ^ 2 := by
          have : (1 - c) * (1 + c) = 1 - c ^ 2 := by ring
          rw [← this]; exact mul_pos (by linarith) (by linarith)
        linarith
      have ha_neg : R.m i₀ - m₀ < 0 := by linarith
      have hpow5 : 0 < (R.m i₀ - m₀ + 2 * (c + 1)) ^ 5 := pow_pos hb_pos 5
      have hsq2 : 0 < ((R.m i₀ - m₀) * (R.m i₀ - m₀ + 2 * (c + 1)) + 4 * (1 - c ^ 2)) ^ 2 :=
        sq_pos_of_pos hquad_pos
      have hprod_pos : 0 < (R.m i₀ - m₀ + 2 * (c + 1)) ^ 5 *
          ((R.m i₀ - m₀) * (R.m i₀ - m₀ + 2 * (c + 1)) + 4 * (1 - c ^ 2)) ^ 2 *
          ((R.m i₀ - m₀) * (R.m i₀ - m₀ + 2 * (c + 1)) + 8 * (1 - c ^ 2)) :=
        mul_pos (mul_pos hpow5 hsq2) hquad8_pos
      rw [mul_assoc, mul_assoc]
      exact mul_neg_of_neg_of_pos ha_neg (by rw [← mul_assoc]; exact hprod_pos)
    have hpos_other : ∀ j : Flavor 6, j ≠ i₀ → 0 < (bareD R.t (W_config 1 θ) (R.m j)).det.re := by
      intro j hj
      have h1c : 0 < 1 - c ^ 2 := by
        have : (1 - c) * (1 + c) = 1 - c ^ 2 := by ring
        rw [← this]; exact mul_pos (by linarith) (by linarith)
      have hne_m : R.m j ≠ R.m i₀ := fun h => hj (hinj h)
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · -- R.m j < R.m i₀ ⇒ by minimality of i₀ in (-8, 0), R.m j ≤ -8
        have hj_le8 : R.m j ≤ -8 := by
          by_contra hgt8
          push Not at hgt8
          have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt8, by linarith⟩
          linarith [hi₀_min j hjS]
        rw [hdet_eval j]
        have ha_neg : R.m j - m₀ < 0 := by linarith
        have hb_neg : R.m j - m₀ + 2 * (c + 1) < 0 := by
          have : R.m j - m₀ + 2 * (c + 1) = R.m j + 6 - 2 * c := by dsimp only [c]; ring
          rw [this]; linarith
        have hab_pos : 0 < (R.m j - m₀) * (R.m j - m₀ + 2 * (c + 1)) :=
          mul_pos_of_neg_of_neg ha_neg hb_neg
        have hab5_pos : 0 < (R.m j - m₀) * (R.m j - m₀ + 2 * (c + 1)) ^ 5 := by
          have hpow4 : 0 < (R.m j - m₀ + 2 * (c + 1)) ^ 4 := by
            have : (R.m j - m₀ + 2 * (c + 1)) ^ 4 = ((R.m j - m₀ + 2 * (c + 1)) ^ 2) ^ 2 := by ring
            rw [this]; exact sq_pos_of_pos (sq_pos_of_ne_zero hb_neg.ne)
          have : (R.m j - m₀) * (R.m j - m₀ + 2 * (c + 1)) ^ 5 =
              ((R.m j - m₀) * (R.m j - m₀ + 2 * (c + 1))) * (R.m j - m₀ + 2 * (c + 1)) ^ 4 := by ring
          rw [this]; exact mul_pos hab_pos hpow4
        have hq4 : 0 < (R.m j - m₀) * (R.m j - m₀ + 2 * (c + 1)) + 4 * (1 - c ^ 2) := by linarith
        have hq8 : 0 < (R.m j - m₀) * (R.m j - m₀ + 2 * (c + 1)) + 8 * (1 - c ^ 2) := by linarith
        exact mul_pos (mul_pos hab5_pos (sq_pos_of_pos hq4)) hq8
      · -- R.m j > R.m i₀ ⇒ R.m j ≥ M_up > m₀
        have hj_ge : M_up ≤ R.m j :=
          hM_up_le (R.m j) (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩, rfl⟩))
        rw [hdet_eval j]
        have ha_pos : 0 < R.m j - m₀ := by linarith
        have hb_pos : 0 < R.m j - m₀ + 2 * (c + 1) := by linarith
        have hab_pos : 0 < (R.m j - m₀) * (R.m j - m₀ + 2 * (c + 1)) := mul_pos ha_pos hb_pos
        have hq4 : 0 < (R.m j - m₀) * (R.m j - m₀ + 2 * (c + 1)) + 4 * (1 - c ^ 2) := by linarith
        have hq8 : 0 < (R.m j - m₀) * (R.m j - m₀ + 2 * (c + 1)) + 8 * (1 - c ^ 2) := by linarith
        exact mul_pos (mul_pos (mul_pos ha_pos (pow_pos hb_pos 5)) (sq_pos_of_pos hq4)) hq8
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    exact mul_neg_of_neg_of_pos hneg_i0
      (Finset.prod_pos fun j hj => hpos_other j (Finset.ne_of_mem_erase hj))

/-- Helper: `Real.cos x < 1` whenever `0 < x < 2 * Real.pi`. -/
theorem cos_lt_one_of_pos_of_lt_two_pi {x : ℝ} (h0 : 0 < x) (h2 : x < 2 * Real.pi) :
    Real.cos x < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one x) fun h1 => ?_
  rw [Real.cos_eq_one_iff] at h1
  rcases h1 with ⟨q, hq⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by nlinarith
  have hq_lt1 : (q : ℝ) < 1 := by nlinarith
  have h1z : (0 : ℤ) < q := by exact_mod_cast hq_pos
  have h2z : q < (1 : ℤ) := by exact_mod_cast hq_lt1
  omega

/-- Diagonal form of `colour (W_axis n 0 a)` for all `n : Side` and `a : Axis`. -/
theorem colour_W_axis_zero_eq_diagonal (n : Side) (a : Axis) :
    let α : ℝ := Real.pi / (n.val : ℝ)
    let φ : Axis → Hue → ℝ := fun a c =>
      match a with
      | 0 => if c = 2 then 2 * α else -α
      | 1 => if c = 1 then 2 * α else -α
      | 2 => if c = 1 then 2 * α else -α
      | 3 => if c = 2 then 2 * α else -α
    colour (W_axis n 0 a) =
      Matrix.diagonal (fun c : Hue => Complex.exp (Complex.I * (φ a c : ℂ))) := by
  intro α φ
  rw [colour_W_axis]
  rcases a with ⟨a, ha⟩
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases a <;> interval_cases i <;> interval_cases j <;>
    simp [W_mat, W_mat_raw, φ, α, Real.cos_zero, Real.sin_zero] <;>
    try (congr 1; ring)

/-- Strict positivity (and zero imaginary part) of the product of all `k ≠ 0` momentum-block
determinants of `W_axis n 0` at `m = 0` for EVERY `n : Side` (vacuously `1` when `n = 1`). -/
theorem prod_nonzero_blocks_W_zero_pos (n : Side) :
    0 < (∏ k ∈ Finset.univ.erase (0 : Site n), (blockD n (W_axis n 0) k 0).det).re ∧
    (∏ k ∈ Finset.univ.erase (0 : Site n), (blockD n (W_axis n 0) k 0).det).im = 0 := by
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast n.pos
  let α : ℝ := Real.pi / (n.val : ℝ)
  let φ : Axis → Hue → ℝ := fun a c =>
    match a with
    | 0 => if c = 2 then 2 * α else -α
    | 1 => if c = 1 then 2 * α else -α
    | 2 => if c = 1 then 2 * α else -α
    | 3 => if c = 2 then 2 * α else -α
  have hdiag : ∀ a : Axis, colour (W_axis n 0 a) =
      Matrix.diagonal (fun c : Hue => Complex.exp (Complex.I * (φ a c : ℂ))) :=
    fun a => colour_W_axis_zero_eq_diagonal n a
  let f : Site n → ℝ := fun k =>
    ∏ c : Hue,
      (((0 + ∑ a : Axis, (1 - Real.cos (((2 * (k a).val + 1 : ℕ) : ℝ) * α + φ a c))) ^ 2 +
        ∑ a : Axis, Real.sin (((2 * (k a).val + 1 : ℕ) : ℝ) * α + φ a c) ^ 2) ^ 2)
  have hblock_real : ∀ k : Site n, (blockD n (W_axis n 0) k 0).det = (f k : ℂ) := fun k => by
    rw [det_blockD_diagonal n (W_axis n 0) φ hdiag k 0]
    dsimp only [f, α]
    rw [Complex.ofReal_prod]
  have hprod_eq : (∏ k ∈ Finset.univ.erase (0 : Site n), (blockD n (W_axis n 0) k 0).det) =
      ((∏ k ∈ Finset.univ.erase (0 : Site n), f k : ℝ) : ℂ) := by
    simp_rw [hblock_real]
    rw [Complex.ofReal_prod]
  rw [hprod_eq, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨Finset.prod_pos fun k hk => ?_, rfl⟩
  have hk_ne : k ≠ 0 := Finset.ne_of_mem_erase hk
  dsimp only [f]
  refine Finset.prod_pos fun c _ => ?_
  have hcos_lt : ∃ a : Axis, Real.cos (((2 * (k a).val + 1 : ℕ) : ℝ) * α + φ a c) < 1 := by
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide
    rcases hc_cases with rfl | rfl | rfl
    · obtain ⟨a, ha⟩ : ∃ a : Axis, k a ≠ 0 := by
        by_contra hall; push Not at hall; exact hk_ne (funext hall)
      refine ⟨a, ?_⟩
      have harg : ((2 * (k a).val + 1 : ℕ) : ℝ) * α + φ a 0 =
          ((2 * (k a).val : ℕ) : ℝ) * Real.pi / (n.val : ℝ) := by
        fin_cases a <;> (dsimp only [φ, α]; push_cast; ring)
      rw [harg]
      have hval_pos : 0 < (k a).val := by
        have h0 : (k a).val ≠ 0 := fun h => ha ((ZMod.val_eq_zero (k a)).mp h)
        exact Nat.pos_of_ne_zero h0
      haveI : NeZero n.val := ⟨n.pos.ne'⟩
      have hval_lt : (k a).val < n.val := ZMod.val_lt (k a)
      have hlo : 0 < ((2 * (k a).val : ℕ) : ℝ) * Real.pi / (n.val : ℝ) := by positivity
      have hhi : ((2 * (k a).val : ℕ) : ℝ) * Real.pi / (n.val : ℝ) < 2 * Real.pi := by
        rw [div_lt_iff₀ hn_pos]
        have : ((2 * (k a).val : ℕ) : ℝ) < 2 * (n.val : ℝ) := by exact_mod_cast (by omega : 2 * (k a).val < 2 * n.val)
        nlinarith [Real.pi_pos]
      exact cos_lt_one_of_pos_of_lt_two_pi hlo hhi
    · refine ⟨1, ?_⟩
      have harg : ((2 * (k 1).val + 1 : ℕ) : ℝ) * α + φ 1 1 =
          ((2 * (k 1).val + 3 : ℕ) : ℝ) * Real.pi / (n.val : ℝ) := by
        dsimp only [φ, α]; push_cast; ring
      rw [harg]
      refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => ?_
      rw [Real.cos_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hdiv : ((2 * (k 1).val + 3 : ℕ) : ℝ) / (n.val : ℝ) = (2 * q : ℤ) := by
        have : (((2 * (k 1).val + 3 : ℕ) : ℝ) / (n.val : ℝ)) * Real.pi = ((2 * q : ℤ) : ℝ) * Real.pi := by
          push_cast at hq ⊢; linear_combination hq.symm
        exact mul_right_cancel₀ hpi_ne this
      have heq_r : ((2 * (k 1).val + 3 : ℕ) : ℝ) = ((2 * q : ℤ) : ℝ) * (n.val : ℝ) :=
        (div_eq_iff hn_pos.ne').mp hdiv
      have heq_z : (2 * ((k 1).val : ℤ) + 3) = (2 * q) * (n.val : ℤ) := by exact_mod_cast heq_r
      have hpar : 2 * (((k 1).val : ℤ) + 1) + 1 = 2 * (q * (n.val : ℤ)) := by linarith
      omega
    · refine ⟨0, ?_⟩
      have harg : ((2 * (k 0).val + 1 : ℕ) : ℝ) * α + φ 0 2 =
          ((2 * (k 0).val + 3 : ℕ) : ℝ) * Real.pi / (n.val : ℝ) := by
        dsimp only [φ, α]; push_cast; ring
      rw [harg]
      refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => ?_
      rw [Real.cos_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hdiv : ((2 * (k 0).val + 3 : ℕ) : ℝ) / (n.val : ℝ) = (2 * q : ℤ) := by
        have : (((2 * (k 0).val + 3 : ℕ) : ℝ) / (n.val : ℝ)) * Real.pi = ((2 * q : ℤ) : ℝ) * Real.pi := by
          push_cast at hq ⊢; linear_combination hq.symm
        exact mul_right_cancel₀ hpi_ne this
      have heq_r : ((2 * (k 0).val + 3 : ℕ) : ℝ) = ((2 * q : ℤ) : ℝ) * (n.val : ℝ) :=
        (div_eq_iff hn_pos.ne').mp hdiv
      have heq_z : (2 * ((k 0).val : ℤ) + 3) = (2 * q) * (n.val : ℤ) := by exact_mod_cast heq_r
      have hpar : 2 * (((k 0).val : ℤ) + 1) + 1 = 2 * (q * (n.val : ℤ)) := by linarith
      omega
  rcases hcos_lt with ⟨a₀, ha₀⟩
  have hsum_pos : 0 < ∑ a : Axis,
      (1 - Real.cos (((2 * (k a).val + 1 : ℕ) : ℝ) * α + φ a c)) :=
    lt_of_lt_of_le (sub_pos.mpr ha₀)
      (Finset.single_le_sum
        (f := fun a : Axis => 1 - Real.cos (((2 * (k a).val + 1 : ℕ) : ℝ) * α + φ a c))
        (fun a _ => sub_nonneg.mpr (Real.cos_le_one _)) (Finset.mem_univ a₀))
  have hsum_sq_nn : 0 ≤ ∑ a : Axis,
      Real.sin (((2 * (k a).val + 1 : ℕ) : ℝ) * α + φ a c) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [zero_add]
  exact pow_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hsum_pos) hsum_sq_nn) 2

/-- **Uniform negative-determinant existence on EVERY lattice side `n : Side` (both even and odd):**
For every `n : Side` and every `t : Site n`, for every `δ > 0`, there exist `θ > 0` and
`m_* ∈ (-min 8 δ, 0)` such that `(bareD t (W_config n θ) m_*).det.re < 0` AND
`0 < (bareD t (W_config n 0) m_*).det.re`. -/
theorem exists_neg_det_all_sides_near_zero (n : Side) (t : Site n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ m : ℝ, -min 8 δ < m ∧ m < 0 ∧
      (bareD t (W_config n θ) m).det.re < 0 ∧
      0 < (bareD t (W_config n 0) m).det.re := by
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast n.pos
  -- Continuity of the product of k ≠ 0 block determinants in (θ, m)
  let P_nz : ℝ × ℝ → ℂ := fun p =>
    ∏ k ∈ Finset.univ.erase (0 : Site n), (blockD n (W_axis n p.1) k p.2).det
  have hP_nz_cont : Continuous P_nz := by
    dsimp only [P_nz]
    apply continuous_finsetProd
    intro k _
    apply Continuous.matrix_det
    apply continuous_pi; intro f₁; apply continuous_pi; intro f₂
    have hW_cont : ∀ a : Axis, Continuous fun p : ℝ × ℝ => colour (W_axis n p.1 a) := fun a =>
      colour_cont.comp ((continuous_apply ((0 : Site n), a)).comp ((continuous_W_config n).comp continuous_fst))
    unfold blockD
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply]
    have hterm_cont : ∀ a : Axis, Continuous fun p : ℝ × ℝ =>
        (wave (lo a) * (modePhase n k a • touch (colour (W_axis n p.1 a))) +
         wave (hi a) * (star (modePhase n k a) • touch (star (colour (W_axis n p.1 a))))) f₁ f₂ := by
      intro a
      have h1 : Continuous fun p : ℝ × ℝ => touch (colour (W_axis n p.1 a)) := by
        apply continuous_pi; intro r; apply continuous_pi; intro c
        simp only [touch, Matrix.kroneckerMap_apply]
        have he : Continuous fun p : ℝ × ℝ => (colour (W_axis n p.1 a)) r.2 c.2 :=
          ((continuous_apply c.2).comp ((continuous_apply r.2).comp (hW_cont a)))
        fun_prop
      have h2 : Continuous fun p : ℝ × ℝ => touch (star (colour (W_axis n p.1 a))) := by
        apply continuous_pi; intro r; apply continuous_pi; intro c
        simp only [touch, Matrix.kroneckerMap_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply]
        have he : Continuous fun p : ℝ × ℝ => (colour (W_axis n p.1 a)) c.2 r.2 :=
          ((continuous_apply r.2).comp ((continuous_apply c.2).comp (hW_cont a)))
        fun_prop
      have h3 : Continuous fun p : ℝ × ℝ =>
          wave (lo a) * (modePhase n k a • touch (colour (W_axis n p.1 a))) +
          wave (hi a) * (star (modePhase n k a) • touch (star (colour (W_axis n p.1 a)))) := by
        fun_prop
      exact (continuous_apply f₂).comp ((continuous_apply f₁).comp h3)
    fun_prop
  have hP0_pos : 0 < (P_nz (0, 0)).re := (prod_nonzero_blocks_W_zero_pos n).1
  have hopen_nz : IsOpen {p : ℝ × ℝ | 0 < (P_nz p).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hP_nz_cont)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    Metric.isOpen_iff.mp hopen_nz (0, 0) hP0_pos
  have hcos3_lt1 : Real.cos (3 * Real.pi / (n.val : ℝ)) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => ?_
    rw [Real.cos_eq_one_iff] at h1
    rcases h1 with ⟨q, hq⟩
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hdiv : (3 : ℝ) / (n.val : ℝ) = (2 * q : ℤ) := by
      have : ((3 : ℝ) / (n.val : ℝ)) * Real.pi = ((2 * q : ℤ) : ℝ) * Real.pi := by
        push_cast; linear_combination hq.symm
      exact mul_right_cancel₀ hpi_ne this
    have heq_r : (3 : ℝ) = ((2 * q : ℤ) : ℝ) * (n.val : ℝ) := (div_eq_iff hn_pos.ne').mp hdiv
    have heq_z : (3 : ℤ) = (2 * q) * (n.val : ℤ) := by exact_mod_cast heq_r
    have hpar : 2 * (1 : ℤ) + 1 = 2 * (q * (n.val : ℤ)) := by linarith
    omega
  let r_m : ℝ := min (r₁ / 2) (min (min 8 δ / 2) ((1 - Real.cos (3 * Real.pi / (n.val : ℝ))) / 2))
  have hr_m_pos : 0 < r_m :=
    lt_min (by positivity) (lt_min (by have : 0 < min 8 δ := lt_min (by norm_num) hδ; linarith)
      (by linarith))
  have hcont_cos : ContinuousAt Real.cos 0 := Real.continuous_cos.continuousAt
  have hnhds1 : ∀ᶠ θ : ℝ in 𝓝 (0 : ℝ), Real.cos (3 * Real.pi / (n.val : ℝ)) < Real.cos θ :=
    hcont_cos.eventually (isOpen_Ioi.mem_nhds (by simpa [Real.cos_zero] using hcos3_lt1))
  have hnhds2 : ∀ᶠ θ : ℝ in 𝓝 (0 : ℝ), 4 * (1 - Real.cos θ) < r_m :=
    (show ContinuousAt (fun x => 4 * (1 - Real.cos x)) 0 by fun_prop).eventually
      (isOpen_Iio.mem_nhds (by simpa [Real.cos_zero] using hr_m_pos))
  have hnhds_all := Filter.inter_mem (Filter.inter_mem hnhds1 hnhds2)
    (Metric.ball_mem_nhds (0 : ℝ) (lt_min hr₁_pos (show (0 : ℝ) < Real.pi / 2 by positivity)))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hnhds_all
  let θ : ℝ := ρ / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_mem : θ ∈ Metric.ball (0 : ℝ) ρ := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hθ_pos]
    dsimp only [θ]; linarith
  obtain ⟨⟨hcos_gt, hm0_small⟩, hθ_ball⟩ := hρ_sub hθ_mem
  dsimp only [Set.mem_setOf_eq] at hcos_gt hm0_small
  have hθ_lt_r1 : θ < r₁ := by
    have h := Metric.mem_ball.mp hθ_ball
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hθ_pos] at h
    exact lt_of_lt_of_le h (min_le_left _ _)
  have hθ_lt_pi2 : θ < Real.pi / 2 := by
    have h := Metric.mem_ball.mp hθ_ball
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hθ_pos] at h
    exact lt_of_lt_of_le h (min_le_right _ _)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  let m₀ : ℝ := -(4 * (1 - Real.cos θ))
  have hm0_neg : m₀ < 0 := by
    have hcos_lt1 : Real.cos θ < 1 :=
      cos_lt_one_of_pos_of_lt_two_pi hθ_pos (by linarith [Real.pi_pos])
    dsimp only [m₀]; linarith
  let F0 : ℝ → ℂ := fun m =>
    let a : ℂ := ((m + 4 - 4 * Real.cos θ : ℝ) : ℂ)
    let b : ℂ := ((m + 4 - 2 * Real.cos θ - 2 * Real.cos (3 * Real.pi / (n.val : ℝ)) : ℝ) : ℂ)
    let s : ℂ := (Real.sin (3 * Real.pi / (n.val : ℝ)) : ℂ)
    let σ : ℂ := (Real.sin θ : ℂ)
    (b ^ 2 + 2 * s ^ 2) ^ 2 * (tridiag7 a b s σ).det
  have hF0_cont : Continuous F0 := by
    dsimp only [F0]
    exact Continuous.mul (by fun_prop)
      (continuous_tridiag7_det (by fun_prop) (by fun_prop) continuous_const continuous_const)
  have hF0_at_m0 : 0 < (F0 m₀).re := by
    dsimp only [F0]
    have ha0 : ((m₀ + 4 - 4 * Real.cos θ : ℝ) : ℂ) = 0 := by
      dsimp only [m₀]; push_cast; ring
    have hb0 : m₀ + 4 - 2 * Real.cos θ - 2 * Real.cos (3 * Real.pi / (n.val : ℝ)) =
        2 * (Real.cos θ - Real.cos (3 * Real.pi / (n.val : ℝ))) := by
      dsimp only [m₀]; ring
    rw [ha0, hb0, det_tridiag7_zero]
    set b₀ : ℝ := 2 * (Real.cos θ - Real.cos (3 * Real.pi / (n.val : ℝ)))
    set s₃ : ℝ := Real.sin (3 * Real.pi / (n.val : ℝ))
    have hb0_pos : 0 < b₀ := by dsimp only [b₀]; linarith
    have hcast : ((b₀ : ℂ) ^ 2 + 2 * (s₃ : ℂ) ^ 2) ^ 2 * (128 * (Real.sin θ : ℂ) ^ 6 * (b₀ : ℂ)) =
        (((b₀ ^ 2 + 2 * s₃ ^ 2) ^ 2 * (128 * Real.sin θ ^ 6 * b₀) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    positivity
  -- Also note blockD n (W_axis n 0) 0 m has determinant > 0 for m close to 0⁻ (since m ≠ 0 and b > 0)
  have hopen_F0 : IsOpen {m : ℝ | 0 < (F0 m).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hF0_cont)
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.isOpen_iff.mp hopen_F0 m₀ hF0_at_m0
  let ε : ℝ := min (ε₁ / 2) (r_m / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  let m : ℝ := m₀ - ε
  have hm_lt_m0 : m < m₀ := by dsimp only [m]; linarith
  have hm_neg : m < 0 := lt_trans hm_lt_m0 hm0_neg
  have hm_abs_lt : |m| < r_m * 2 := by
    rw [abs_of_neg hm_neg]
    have hε_le : ε ≤ r_m / 2 := min_le_right _ _
    dsimp only [m, m₀]; linarith
  have hm_gt_neg : -min 8 δ < m := by
    have hr_le : r_m ≤ min 8 δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    rw [abs_of_neg hm_neg] at hm_abs_lt
    linarith
  have hm_gt_cos : -(1 - Real.cos (3 * Real.pi / (n.val : ℝ))) < m := by
    have hr_le : r_m ≤ (1 - Real.cos (3 * Real.pi / (n.val : ℝ))) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_of_neg hm_neg] at hm_abs_lt
    linarith
  have hm_lt_r1 : |m| < r₁ := by
    have hr_le : r_m ≤ r₁ / 2 := min_le_left _ _
    linarith
  have hm_in_F0 : 0 < (F0 m).re := by
    apply hε₁_sub
    rw [Metric.mem_ball, Real.dist_eq]
    have : m - m₀ = -ε := by dsimp only [m]; ring
    rw [this, abs_neg, abs_of_pos hε_pos]
    have : ε ≤ ε₁ / 2 := min_le_left _ _
    linarith
  -- Show (P_nz (θ, m)).re > 0 AND (P_nz (0, m)).re > 0
  have hP_θm_pos : 0 < (P_nz (θ, m)).re := by
    apply hr₁_sub
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hθ_pos]
    exact max_lt hθ_lt_r1 hm_lt_r1
  have hP_0m_pos : 0 < (P_nz (0, m)).re := by
    apply hr₁_sub
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_zero_right, Real.norm_eq_abs, abs_zero]
    exact max_lt hr₁_pos hm_lt_r1
  -- Show (bareD t (W_config n θ) m).det.re < 0
  -- Note: blockD n (W_axis n θ) 0 m and P_nz (θ, m) are BOTH real? Wait:
  -- bareD is real (`realD`), AND each blockD is chiral (`γ₅`-Hermitian) so EVERY blockD.det is REAL!
  have hblock_real : ∀ (φ : ℝ) (k : Site n), ((blockD n (W_axis n φ) k m).det.re : ℂ) =
      (blockD n (W_axis n φ) k m).det := fun φ k => by
    have hchiral : Cost.Chiral (wave g5) (blockD n (W_axis n φ) k m) := by
      have hg5_sq : wave g5 * wave g5 = (1 : Bundle) := by rw [wave_mul, g5_sq, wave_one]
      suffices he : star (blockD n (W_axis n φ) k m) * wave g5 =
          wave g5 * blockD n (W_axis n φ) k m by
        rw [Cost.Chiral, ← he, Matrix.mul_assoc, hg5_sq, Matrix.mul_one]
      unfold blockD
      have hstar_m : star (m : ℂ) = (m : ℂ) := Complex.conj_ofReal _
      rw [star_add, star_smul, star_one, star_sum, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hstar_m,
        Matrix.sum_mul, Matrix.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ax _ => ?_
      rw [star_sub, star_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      congr 1
      rw [star_add, star_mul, star_mul, star_smul, star_smul, star_star, wave_star, wave_star,
        lo_star, hi_star, touch_star, touch_star, star_star, Matrix.add_mul, Matrix.mul_add]
      have hcomm1 : ∀ (c : ℂ) (M : Mat) (Y : Spike),
          (c • touch M) * wave Y = wave Y * (c • touch M) := fun c M Y => by
        rw [Matrix.smul_mul, Matrix.mul_smul, (interlace M Y).eq]
      have h1 : star (modePhase n k ax) • touch (star (colour (W_axis n φ ax))) * wave (lo ax) * wave g5 =
          wave g5 * (wave (hi ax) * star (modePhase n k ax) • touch (star (colour (W_axis n φ ax)))) := by
        rw [Matrix.mul_assoc, wave_mul, ← swap_hi, ← wave_mul, ← Matrix.mul_assoc,
          hcomm1 _ _ g5, Matrix.mul_assoc (wave g5), hcomm1 _ _ (hi ax)]
      have h2 : modePhase n k ax • touch (colour (W_axis n φ ax)) * wave (hi ax) * wave g5 =
          wave g5 * (wave (lo ax) * modePhase n k ax • touch (colour (W_axis n φ ax))) := by
        rw [Matrix.mul_assoc, wave_mul, ← swap_lo, ← wave_mul, ← Matrix.mul_assoc,
          hcomm1 _ _ g5, Matrix.mul_assoc (wave g5), hcomm1 _ _ (lo ax)]
      rw [h1, h2, add_comm]
    have hg5_sq : wave g5 * wave g5 = (1 : Bundle) := by rw [wave_mul, g5_sq, wave_one]
    exact Cost.determinant_real hg5_sq hchiral
  have hP_real : ∀ φ : ℝ, ((P_nz (φ, m)).re : ℂ) = P_nz (φ, m) := fun φ => by
    dsimp only [P_nz]
    have h1 : (∏ k ∈ Finset.univ.erase (0 : Site n), (blockD n (W_axis n φ) k m).det) =
        ((∏ k ∈ Finset.univ.erase (0 : Site n), (blockD n (W_axis n φ) k m).det.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun k _ => (hblock_real φ k).symm
    rw [h1, Complex.ofReal_re]
  have hdet_split : ∀ φ : ℝ,
      (bareD t (W_config n φ) m).det.re =
        (blockD n (W_axis n φ) 0 m).det.re * (P_nz (φ, m)).re := fun φ => by
    have hfull : (bareD t (W_config n φ) m).det =
        (blockD n (W_axis n φ) 0 m).det * P_nz (φ, m) := by
      change (bareD t (fun e => W_axis n φ e.2) m).det = _
      rw [det_bareD_const_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Site n))]
    rw [← hblock_real φ 0, ← hP_real φ, ← Complex.ofReal_mul] at hfull
    rw [hfull, Complex.ofReal_re]
  have hneg_θ : (bareD t (W_config n θ) m).det.re < 0 := by
    rw [hdet_split θ]
    have h0_eq : (blockD n (W_axis n θ) 0 m).det = ((m - m₀ : ℝ) : ℂ) * F0 m := by
      rw [det_blockD_W_zero]
      dsimp only [F0, m₀]
      have ha : ((m + 4 - 4 * Real.cos θ : ℝ) : ℂ) = ((m - -(4 * (1 - Real.cos θ)) : ℝ) : ℂ) := by
        congr 1; ring
      rw [ha]; ring
    have h0_re : (blockD n (W_axis n θ) 0 m).det.re = (m - m₀) * (F0 m).re := by
      rw [h0_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h0_re]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hm_in_F0) hP_θm_pos
  have hpos_0 : 0 < (bareD t (W_config n 0) m).det.re := by
    rw [hdet_split 0]
    have h0_eq : (blockD n (W_axis n 0) 0 m).det =
        ((m ^ 4 * ((m + 2 * (1 - Real.cos (3 * Real.pi / (n.val : ℝ)))) ^ 2 +
          2 * Real.sin (3 * Real.pi / (n.val : ℝ)) ^ 2) ^ 4 : ℝ) : ℂ) := by
      -- At θ = 0, W_axis n 0 is diagonal, so use det_blockD_W_zero!
      rw [det_blockD_W_zero]
      have hcos0 : Real.cos 0 = 1 := Real.cos_zero
      have hsin0 : Real.sin 0 = 0 := Real.sin_zero
      rw [hcos0, hsin0]
      set b0 : ℂ := ((m + 2 * (1 - Real.cos (3 * Real.pi / (n.val : ℝ))) : ℝ) : ℂ)
      set s3 : ℂ := (Real.sin (3 * Real.pi / (n.val : ℝ)) : ℂ)
      have ha_m : ((m + 4 - 4 * 1 : ℝ) : ℂ) = (m : ℂ) := by push_cast; ring
      have hb_m : ((m + 4 - 2 * 1 - 2 * Real.cos (3 * Real.pi / (n.val : ℝ)) : ℝ) : ℂ) = b0 := by
        dsimp only [b0]; push_cast; ring
      rw [ha_m, hb_m, Complex.ofReal_zero, det_tridiag7_sigma_zero]
      dsimp only [b0, s3]; push_cast; ring
    have h0_pos : 0 < (blockD n (W_axis n 0) 0 m).det.re := by
      rw [h0_eq, Complex.ofReal_re]
      have hm4 : 0 < m ^ 4 := by
        have : m ^ 4 = (m ^ 2) ^ 2 := by ring
        rw [this]; exact sq_pos_of_pos (sq_pos_of_ne_zero hm_neg.ne)
      have hb_pos : 0 < m + 2 * (1 - Real.cos (3 * Real.pi / (n.val : ℝ))) := by
        linarith
      positivity
    exact mul_pos h0_pos hP_0m_pos
  exact ⟨θ, hθ_pos, m, hm_gt_neg, hm_neg, hneg_θ, hpos_0⟩

/-- **Main Case B theorem (all lattice sides `n : Side`, both even and odd):**
For **every** lattice side `n : Side` (`n.val ≥ 1`), every `t : Site n`, and every `β : ℝ`,
there exists an injective bare-mass assignment `m : Flavor 6 → ℝ` (`Function.Injective m`) such
that `R.gaugeRate` (for `R : Regulator n 6 := ⟨β, t, m⟩`) takes strictly negative, zero, AND
strictly positive values as the configuration `U : Grid n` varies. -/
theorem exists_all_three_signs_of_injective_all_sides (n : Side) (t : Site n) (β : ℝ) :
    ∃ m : Flavor 6 → ℝ, Injective m ∧
      let R : Regulator n 6 := ⟨β, t, m⟩
      (∃ U_neg : Grid n, R.gaugeRate U_neg < 0) ∧
      (∃ U_zero : Grid n, R.gaugeRate U_zero = 0) ∧
      (∃ U_pos : Grid n, 0 < R.gaugeRate U_pos) := by
  obtain ⟨θ, hθ_pos, m₀, hm0_lo, hm0_neg, hneg_θ, hpos_0⟩ :=
    exists_neg_det_all_sides_near_zero n t one_pos
  let m : Flavor 6 → ℝ := ![m₀, 1, 2, 3, 4, 5]
  have hm_inj : Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [m] at hij ⊢ <;> linarith
  let R : Regulator n 6 := ⟨β, t, m⟩
  have hpos_other : ∀ (U : Grid n) (j : Flavor 6), j ≠ 0 → 0 < (bareD t U (m j)).det.re := by
    intro U j hj
    apply det_strict
    fin_cases j
    · exact absurd rfl hj
    all_goals simp [m]
  have hU_neg : R.gaugeRate (W_config n θ) < 0 := by
    unfold Regulator.gaugeRate
    refine mul_neg_of_pos_of_neg (bare_pos β _) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Flavor 6))]
    refine mul_neg_of_neg_of_pos ?_ (Finset.prod_pos fun j hj => hpos_other _ j (Finset.ne_of_mem_erase hj))
    simpa [R, m] using hneg_θ
  have hU_pos : 0 < R.gaugeRate (W_config n 0) := by
    unfold Regulator.gaugeRate
    refine mul_pos (bare_pos β _) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Flavor 6))]
    refine mul_pos ?_ (Finset.prod_pos fun j hj => hpos_other _ j (Finset.ne_of_mem_erase hj))
    simpa [R, m] using hpos_0
  have hcont_curve : Continuous fun s : ℝ => R.gaugeRate (W_config n s) :=
    R.continuous_gaugeRate.comp (continuous_W_config n)
  obtain ⟨θ_z, _, hθ_z⟩ := intermediate_value_Icc' hθ_pos.le hcont_curve.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (R.gaugeRate (W_config n θ)) (R.gaugeRate (W_config n 0)) from
      ⟨hU_neg.le, hU_pos.le⟩)
  exact ⟨m, hm_inj, ⟨W_config n θ, hU_neg⟩, ⟨W_config n θ_z, hθ_z⟩, ⟨W_config n 0, hU_pos⟩⟩

end GeneralRealWitness

/-! ## 5. Consequences for `Sequence.Path.separate` and the partition function `R.Z` -/

section PartitionConsequences

/-- Injectivity of the six bare masses (the `Sequence.Path.separate` condition in
`YM.Massive.Target.Tower`) does **not** force pointwise nonnegativity of `R.gaugeRate` on ANY
lattice side `n : Side` (in particular, not on even sides `n.val ≥ 4` along a `Sequence.Path`). -/
theorem separate_does_not_force_nonneg_gaugeRate (n : Side) (t : Site n) (β : ℝ) :
    ∃ R : Regulator n 6, R.β = β ∧ R.t = t ∧ Injective R.m ∧
      ∃ U : Grid n, R.gaugeRate U < 0 := by
  obtain ⟨m, hm_inj, ⟨U_neg, hU_neg⟩, _, _⟩ :=
    exists_all_three_signs_of_injective_all_sides n t β
  exact ⟨⟨β, t, m⟩, rfl, rfl, hm_inj, U_neg, hU_neg⟩

/-- Along any `C : Sequence` satisfying `C.Path βRef ε`, at every index `i : ℕ`, the UV regulator
`R := (C.A i).regulator` on lattice side `C.S.side (C.R i) (C.N i)` has:
1. `Even (C.R i).val ∧ 4 ≤ (C.R i).val`;
2. `Function.Injective R.m` directly from `Sequence.Path.separate`;
3. `(0 : ℂ) < R.Z`, `0 < R.Z.re`, and `R.Z ≠ 0` directly from `Run.Actual.normal` and
   `Run.Actual.start` (imposed as part of `Actual`, rather than derived from `separate` alone);
4. if additionally `∀ f : Flavor 6, 0 ≤ (C.A i).u f`, then `∀ U, 0 ≤ R.gaugeRate U`. -/
theorem sequence_path_regulator_properties {C : Sequence} {βRef ε : ℝ} (hPath : C.Path βRef ε)
    (i : ℕ) :
    let R := (C.A i).regulator
    Even (C.R i).val ∧ 4 ≤ (C.R i).val ∧
    Injective R.m ∧
    ((0 : ℂ) < R.Z ∧ 0 < R.Z.re ∧ R.Z ≠ 0) ∧
    ((∀ f : Flavor 6, 0 ≤ (C.A i).u f) → ∀ U, 0 ≤ R.gaugeRate U) := by
  intro R
  have hact := hPath.normalized i
  have hZ_eq : R.Z = joint ((C.A i).density (C.N i)) := by
    rw [hact.start]
    change joint (fun U => (R.density * 1) U) = joint (fun U => R.density U)
    simp
  have hZ_pos : (0 : ℂ) < R.Z := by
    rw [hZ_eq]
    exact hact.normal (le_refl (C.N i))
  have hZ_re : 0 < R.Z.re := by
    rw [R.Z_real, Complex.lt_def] at hZ_pos
    simpa using hZ_pos.1
  have hZ_ne : R.Z ≠ 0 := fun h0 => hZ_re.ne' (by rw [h0, Complex.zero_re])
  exact ⟨hPath.even i, hPath.atLeast i, hPath.separate i, ⟨hZ_pos, hZ_re, hZ_ne⟩,
    fun hm U => gaugeRate_nonneg_of_nonneg R hm U⟩

/-- **Sign-changing `gaugeRate` is compatible with strictly positive `R.Z.re` (all `n : Side`):**
For every `n : Side`, `t : Site n`, and `β : ℝ`, there exists an injective bare-mass assignment
`m : Flavor 6 → ℝ` with `-8 < m 0 ∧ m 0 < 0` such that `R := ⟨β, t, m⟩` has `R.gaugeRate` taking
strictly negative, zero, AND strictly positive values while `0 < R.Z.re` (and `R.Z ≠ 0`,
`(0 : ℂ) < R.Z`) STILL holds. -/
theorem exists_sign_changing_gaugeRate_with_pos_partition (n : Side) (t : Site n) (β : ℝ) :
    ∃ m : Flavor 6 → ℝ, Injective m ∧ -8 < m 0 ∧ m 0 < 0 ∧
      let R : Regulator n 6 := ⟨β, t, m⟩
      (∃ U_neg : Grid n, R.gaugeRate U_neg < 0) ∧
      (∃ U_zero : Grid n, R.gaugeRate U_zero = 0) ∧
      (∃ U_pos : Grid n, 0 < R.gaugeRate U_pos) ∧
      (0 < R.Z.re ∧ R.Z ≠ 0 ∧ (0 : ℂ) < R.Z) := by
  let Rfun : ℝ → Regulator n 6 := fun x => ⟨β, t, ![x, 1, 2, 3, 4, 5]⟩
  let Zre : ℝ → ℝ := fun x => (Rfun x).Z.re
  have hZre_eq : ∀ x : ℝ, Zre x = ∫ U : Grid n, (Rfun x).gaugeRate U ∂prior su n := fun x => by
    dsimp only [Zre]
    rw [(Rfun x).partition, Complex.ofReal_re]
  -- Bound bare β U on compact Grid n
  obtain ⟨M_bare, hM_bare⟩ := isCompact_univ.exists_bound_of_continuousOn (bare_cont (G := su) (n := n) β).continuousOn
  set B_bare : ℝ := max M_bare 0
  have hbare_le : ∀ U : Grid n, bare β U ≤ B_bare := fun U =>
    ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_bare U (Set.mem_univ U))).trans (le_max_left _ _)
  -- Continuity of Zre at 0 via dominated convergence on Metric.ball 0 1
  have hZre_cont : ContinuousAt Zre 0 := by
    let F : ℝ → Grid n → ℝ := fun x U => (Rfun x).gaugeRate U
    let bound : Grid n → ℝ := fun _ =>
      B_bare * ((13 : ℝ) ^ Fintype.card (Row n)) ^ 6
    have hZre_fun : Zre = fun x => ∫ U : Grid n, F x U ∂prior su n := funext hZre_eq
    rw [hZre_fun]
    refine MeasureTheory.continuousAt_of_dominated
      (F := F) (bound := bound) (x₀ := (0 : ℝ)) (μ := prior su n) ?_ ?_ (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun x => (Rfun x).continuous_gaugeRate.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
      refine Filter.Eventually.of_forall fun U => ?_
      have hx_le1 : |x| ≤ 1 := by
        have h := Metric.mem_ball.mp hx
        rw [dist_zero_right, Real.norm_eq_abs] at h
        exact h.le
      dsimp only [F, bound, Regulator.gaugeRate, Rfun]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bare_pos β U), Finset.abs_prod]
      have hdet_le : ∀ (m : ℝ), |(bareD t U m).det.re| ≤ (|m| + 8) ^ Fintype.card (Row n) := fun m =>
        (Complex.abs_re_le_norm _).trans (det_upper t U m)
      have hprod_le : (∏ i : Flavor 6, |(bareD t U (![x, 1, 2, 3, 4, 5] i)).det.re|) ≤
          ((13 : ℝ) ^ Fintype.card (Row n)) ^ 6 := by
        calc (∏ i : Flavor 6, |(bareD t U (![x, 1, 2, 3, 4, 5] i)).det.re|)
            ≤ ∏ _i : Flavor 6, (13 : ℝ) ^ Fintype.card (Row n) := by
              refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
              have hmi : |((![x, 1, 2, 3, 4, 5] : Flavor 6 → ℝ) i)| ≤ 5 := by
                fin_cases i <;> simp <;> linarith
              exact (hdet_le _).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
          _ = ((13 : ℝ) ^ Fintype.card (Row n)) ^ 6 := by simp
      exact mul_le_mul (hbare_le U) hprod_le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (le_max_right _ _)
    · refine Filter.Eventually.of_forall fun U => ?_
      have hcontU : Continuous fun x : ℝ => F x U := by
        dsimp only [F, Regulator.gaugeRate, Rfun]
        apply Continuous.mul continuous_const
        apply continuous_finsetProd
        intro i _
        have hmi : Continuous fun x : ℝ => (![x, 1, 2, 3, 4, 5] : Flavor 6 → ℝ) i := by
          fin_cases i <;> simp <;> fun_prop
        have hmat : Continuous fun x : ℝ => bareD t U ((![x, 1, 2, 3, 4, 5] : Flavor 6 → ℝ) i) := by
          unfold bareD
          exact (Continuous.smul (Complex.continuous_ofReal.comp hmi) continuous_const).add continuous_const
        exact Complex.continuous_re.comp hmat.matrix_det
      exact hcontU.continuousAt
  have hZ0_pos : 0 < Zre 0 := by
    have hm0 : ∀ i : Flavor 6, 0 ≤ (Rfun 0).m i := fun i => by
      fin_cases i <;> simp [Rfun]
    exact (partition_re_pos_of_nonneg (Rfun 0) hm0).1
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhds_iff.mp (hZre_cont.eventually (isOpen_Ioi.mem_nhds hZ0_pos))
  obtain ⟨θ, hθ_pos, m₀, hm0_lo, hm0_neg, hneg_θ, hpos_0⟩ :=
    exists_neg_det_all_sides_near_zero n t hδ_pos
  have hm0_gt8 : -8 < m₀ := by
    have : min 8 δ ≤ 8 := min_le_left _ _
    linarith
  have hm0_in_δ : m₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hm0_neg]
    have : min 8 δ ≤ δ := min_le_right _ _
    linarith
  have hZ_re_pos : 0 < (Rfun m₀).Z.re := hδ_sub hm0_in_δ
  have hZ_ne : (Rfun m₀).Z ≠ 0 := fun h0 => hZ_re_pos.ne' (by rw [h0, Complex.zero_re])
  have hZ_ord : (0 : ℂ) < (Rfun m₀).Z := by
    rw [(Rfun m₀).Z_real, Complex.lt_def]
    exact ⟨by simpa using hZ_re_pos, by simp⟩
  let m : Flavor 6 → ℝ := ![m₀, 1, 2, 3, 4, 5]
  have hm_inj : Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [m] at hij ⊢ <;> linarith
  have hpos_other : ∀ (U : Grid n) (j : Flavor 6), j ≠ 0 → 0 < (bareD t U (m j)).det.re := by
    intro U j hj
    apply det_strict
    fin_cases j
    · exact absurd rfl hj
    all_goals simp [m]
  have hU_neg : (Rfun m₀).gaugeRate (W_config n θ) < 0 := by
    unfold Regulator.gaugeRate
    refine mul_neg_of_pos_of_neg (bare_pos β _) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Flavor 6))]
    refine mul_neg_of_neg_of_pos ?_ (Finset.prod_pos fun j hj => hpos_other _ j (Finset.ne_of_mem_erase hj))
    simpa [Rfun, m] using hneg_θ
  have hU_pos : 0 < (Rfun m₀).gaugeRate (W_config n 0) := by
    unfold Regulator.gaugeRate
    refine mul_pos (bare_pos β _) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Flavor 6))]
    refine mul_pos ?_ (Finset.prod_pos fun j hj => hpos_other _ j (Finset.ne_of_mem_erase hj))
    simpa [Rfun, m] using hpos_0
  have hcont_curve : Continuous fun s : ℝ => (Rfun m₀).gaugeRate (W_config n s) :=
    (Rfun m₀).continuous_gaugeRate.comp (continuous_W_config n)
  obtain ⟨θ_z, _, hθ_z⟩ := intermediate_value_Icc' hθ_pos.le hcont_curve.continuousOn
    (show (0 : ℝ) ∈ Set.Icc ((Rfun m₀).gaugeRate (W_config n θ)) ((Rfun m₀).gaugeRate (W_config n 0)) from
      ⟨hU_neg.le, hU_pos.le⟩)
  exact ⟨m, hm_inj, hm0_gt8, hm0_neg, ⟨W_config n θ, hU_neg⟩, ⟨W_config n θ_z, hθ_z⟩,
    ⟨W_config n 0, hU_pos⟩, hZ_re_pos, hZ_ne, hZ_ord⟩

/-- **Generic positive-weight obstruction (all `n : Side`):**
For every `n : Side` and `t : Site n`, there exist an injective bare-mass assignment
`m : Flavor 6 → ℝ` and a strictly positive continuous weight `w : Grid n → ℝ` (`∀ U, 0 < w U`)
such that `∫ U, w U * (∏ i, (bareD t U (m i)).det.re) ∂prior su n < 0`.
Thus no argument using only injectivity of `m` and positivity/continuity of a generic gauge
weight can guarantee a positive partition function. -/
theorem exists_neg_weighted_integral (n : Side) (t : Site n) :
    ∃ (m : Flavor 6 → ℝ) (w : Grid n → ℝ),
      Injective m ∧ Continuous w ∧ (∀ U : Grid n, 0 < w U) ∧
      (∫ U : Grid n, w U * (∏ i : Flavor 6, (bareD t U (m i)).det.re) ∂prior su n) < 0 := by
  obtain ⟨m, hm_inj, ⟨U_neg, hU_neg⟩, _, _⟩ :=
    exists_all_three_signs_of_injective_all_sides n t 0
  let P : Grid n → ℝ := fun U => ∏ i : Flavor 6, (bareD t U (m i)).det.re
  have hP_cont : Continuous P := by
    have hR : (⟨0, t, m⟩ : Regulator n 6).gaugeRate = P := by
      funext U; simp [Regulator.gaugeRate, P, bare]
    rw [← hR]; exact (⟨0, t, m⟩ : Regulator n 6).continuous_gaugeRate
  have hP_neg : P U_neg < 0 := by
    have hR : (⟨0, t, m⟩ : Regulator n 6).gaugeRate U_neg = P U_neg := by
      simp [Regulator.gaugeRate, P, bare]
    rwa [← hR]
  -- Pick a metric ball around U_neg on which P U < P U_neg / 2 < 0
  let d : Grid n → ℝ := fun U => ∑ e : Edge (Four (Per n)), ‖su.mat (U e) - su.mat (U_neg e)‖
  have hd_cont : Continuous d :=
    continuous_finsetSum _ fun e _ =>
      ((su.continuous_mat.comp (continuous_apply e)).sub continuous_const).norm
  have hd_nn : ∀ U : Grid n, 0 ≤ d U := fun U =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd_zero : d U_neg = 0 := by simp [d]
  have hd_eq_zero : ∀ U : Grid n, d U = 0 → U = U_neg := fun U h0 => by
    funext e
    have he : ‖su.mat (U e) - su.mat (U_neg e)‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).mp h0 e (Finset.mem_univ e)
    exact su.mat_injective (sub_eq_zero.mp (norm_eq_zero.mp he))
  have hopen_P : IsOpen {U : Grid n | P U < P U_neg / 2} :=
    isOpen_lt hP_cont continuous_const
  -- Since Grid n is compact, the closed set {U | P U ≥ P U_neg / 2} has a positive minimum of d (or is empty)
  let bad : Set (Grid n) := {U : Grid n | P U_neg / 2 ≤ P U}
  have hbad_closed : IsClosed bad := isClosed_le continuous_const hP_cont
  have hbad_comp : IsCompact bad := hbad_closed.isCompact
  have hUneg_not_bad : U_neg ∉ bad := by
    change ¬ (P U_neg / 2 ≤ P U_neg); linarith
  -- Existence of r > 0 such that d U < r → P U < P U_neg / 2
  have hex_r : ∃ r : ℝ, 0 < r ∧ ∀ U : Grid n, d U < r → P U < P U_neg / 2 := by
    by_cases hne : bad.Nonempty
    · obtain ⟨U_b, hUb_mem, hUb_min⟩ := hbad_comp.exists_isMinOn hne hd_cont.continuousOn
      have hUb_pos : 0 < d U_b :=
        lt_of_le_of_ne (hd_nn U_b) (Ne.symm fun h0 => hUneg_not_bad (hd_eq_zero U_b h0 ▸ hUb_mem))
      refine ⟨d U_b, hUb_pos, fun U hU => ?_⟩
      by_contra hge
      push Not at hge
      exact not_lt.mpr (hUb_min hge) hU
    · refine ⟨1, one_pos, fun U _ => ?_⟩
      by_contra hge
      push Not at hge
      exact hne ⟨U, hge⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := hex_r
  -- Measure of S := {U | d U < r / 2} is strictly positive
  haveI : Measure.IsOpenPosMeasure (prior su n) := by unfold prior; infer_instance
  let S : Set (Grid n) := {U : Grid n | d U < r / 2}
  have hS_open : IsOpen S := isOpen_lt hd_cont continuous_const
  have hS_ne : S.Nonempty := ⟨U_neg, by change d U_neg < r / 2; rw [hd_zero]; positivity⟩
  have hS_pos : 0 < (prior su n S).toReal :=
    ENNReal.toReal_pos (hS_open.measure_pos (prior su n) hS_ne).ne' (measure_ne_top _ _)
  -- Upper bound M ≥ 1 on |P U|
  obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn hP_cont.continuousOn
  let M : ℝ := max MP 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hP_le_M : ∀ U : Grid n, P U ≤ M := fun U =>
    ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hMP U (Set.mem_univ U))).trans (le_max_left _ _)
  -- Choose K > 0 large enough that M * exp(-K * r / 2) < (-P U_neg / 2) * (prior su n S).toReal
  set c_neg : ℝ := (-P U_neg / 2) * (prior su n S).toReal
  have hc_neg_pos : 0 < c_neg := mul_pos (by linarith) hS_pos
  let K : ℝ := (2 / r) * max (Real.log (2 * M / c_neg)) 1
  have hK_pos : 0 < K := mul_pos (by positivity) (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hKr2 : Real.log (2 * M / c_neg) ≤ K * (r / 2) := by
    have heq : K * (r / 2) = max (Real.log (2 * M / c_neg)) 1 := by
      dsimp only [K]; field_simp [hr_pos.ne']
    rw [heq]; exact le_max_left _ _
  have hexp_small : M * Real.exp (-(K * (r / 2))) ≤ c_neg / 2 := by
    have h1 : 2 * M / c_neg ≤ Real.exp (K * (r / 2)) := by
      rw [← Real.exp_log (by positivity : 0 < 2 * M / c_neg)]
      exact Real.exp_le_exp.mpr hKr2
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp (K * (r / 2)) := Real.exp_pos _
    have h2 : M * (Real.exp (K * (r / 2)))⁻¹ = M / Real.exp (K * (r / 2)) := by ring
    rw [h2, div_le_iff₀ hexp_pos]
    have h3 : 2 * M ≤ Real.exp (K * (r / 2)) * c_neg := (div_le_iff₀ hc_neg_pos).mp h1
    linarith
  let w : Grid n → ℝ := fun U => Real.exp (-K * d U)
  have hw_cont : Continuous w := Real.continuous_exp.comp (continuous_const.mul hd_cont)
  have hw_pos : ∀ U : Grid n, 0 < w U := fun U => Real.exp_pos _
  -- Pointwise upper bound on w U * P U using indicator of S plus constant M * exp(-K * r)
  let g_dom : Grid n → ℝ :=
    S.indicator (fun _ => (P U_neg / 2) * Real.exp (-(K * (r / 2)))) + fun _ => M * Real.exp (-(K * r))
  have hpt_le : ∀ U : Grid n, w U * P U ≤ g_dom U := fun U => by
    dsimp only [g_dom, Pi.add_apply]
    by_cases hUS : U ∈ S
    · rw [Set.indicator_of_mem hUS]
      have hd_lt_r2 : d U < r / 2 := hUS
      have hP_lt : P U < P U_neg / 2 := hr_sub U (by linarith)
      have hw_ge : Real.exp (-(K * (r / 2))) ≤ w U := by
        dsimp only [w]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have h1 : w U * P U ≤ Real.exp (-(K * (r / 2))) * (P U_neg / 2) := by
        have h1a : w U * P U ≤ w U * (P U_neg / 2) :=
          mul_le_mul_of_nonneg_left hP_lt.le (hw_pos U).le
        have h1b : w U * (P U_neg / 2) ≤ Real.exp (-(K * (r / 2))) * (P U_neg / 2) :=
          mul_le_mul_of_nonpos_right hw_ge (by linarith)
        exact h1a.trans h1b
      have h2 : 0 ≤ M * Real.exp (-(K * r)) := by positivity
      linarith
    · rw [Set.indicator_of_notMem hUS, zero_add]
      by_cases hUr : d U < r
      · have hP_lt : P U < P U_neg / 2 := hr_sub U hUr
        have h1 : w U * P U ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw_pos U).le (by linarith)
        have h2 : 0 ≤ M * Real.exp (-(K * r)) := by positivity
        exact h1.trans h2
      · push Not at hUr
        have hw_le : w U ≤ Real.exp (-(K * r)) := by
          dsimp only [w]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc w U * P U ≤ w U * M := mul_le_mul_of_nonneg_left (hP_le_M U) (hw_pos U).le
          _ ≤ Real.exp (-(K * r)) * M := mul_le_mul_of_nonneg_right hw_le hM_pos.le
          _ = M * Real.exp (-(K * r)) := mul_comm _ _
  have hint_lhs : Integrable (fun U : Grid n => w U * P U) (prior su n) :=
    (hw_cont.mul hP_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ind : Integrable (S.indicator (fun _ : Grid n => (P U_neg / 2) * Real.exp (-(K * (r / 2)))))
      (prior su n) :=
    (integrable_const _).indicator hS_open.measurableSet
  have hint_dom : Integrable g_dom (prior su n) := hint_ind.add (integrable_const _)
  have hint_le : (∫ U : Grid n, w U * P U ∂prior su n) ≤ ∫ U : Grid n, g_dom U ∂prior su n :=
    integral_mono hint_lhs hint_dom hpt_le
  have hdom_eval : (∫ U : Grid n, g_dom U ∂prior su n) =
      (P U_neg / 2) * Real.exp (-(K * (r / 2))) * (prior su n S).toReal +
        M * Real.exp (-(K * r)) := by
    dsimp only [g_dom, Pi.add_apply]
    rw [integral_add hint_ind (integrable_const _),
      integral_indicator_const _ hS_open.measurableSet, integral_const, probReal_univ, one_smul,
      smul_eq_mul, Measure.real_def, mul_comm (prior su n S).toReal]
  have hdom_neg : (P U_neg / 2) * Real.exp (-(K * (r / 2))) * (prior su n S).toReal +
      M * Real.exp (-(K * r)) < 0 := by
    have hsplit : Real.exp (-(K * r)) = Real.exp (-(K * (r / 2))) * Real.exp (-(K * (r / 2))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hexp_pos : 0 < Real.exp (-(K * (r / 2))) := Real.exp_pos _
    have hfact : (P U_neg / 2) * Real.exp (-(K * (r / 2))) * (prior su n S).toReal +
        M * (Real.exp (-(K * (r / 2))) * Real.exp (-(K * (r / 2)))) =
        Real.exp (-(K * (r / 2))) * (-c_neg + M * Real.exp (-(K * (r / 2)))) := by
      dsimp only [c_neg]; ring
    rw [hfact]
    exact mul_neg_of_pos_of_neg hexp_pos (by linarith)
  refine ⟨m, w, hm_inj, hw_cont, hw_pos, lt_of_le_of_lt hint_le (hdom_eval ▸ hdom_neg)⟩

end PartitionConsequences

/-! ## 6. Signed upstream provenance record -/

/-- Pinned upstream declarations cited and used in `T002_21`. -/
def t002_21_sources : LeanProvenance where
  localDecl := ``exists_all_three_signs_of_injective_all_sides
  sources := [
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Side },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.bareD },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``YM.QCD.Lat.realD },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``YM.QCD.Lat.det_sign },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``YM.QCD.Lat.det_strict },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.bare_pos },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z_real },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.continuous_gaugeRate },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Run.regulator },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Run.Actual },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path.separate }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_21_sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_21
