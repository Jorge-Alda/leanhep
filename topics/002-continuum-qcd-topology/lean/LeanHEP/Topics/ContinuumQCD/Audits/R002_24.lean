/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_24

/-!
# R002-24: Certification witness for T002-24 (gluonic pseudoscalar density label)

Independent audit witness for `LeanHEP.Topics.ContinuumQCD.GluonicDensity` (`T002_24.lean`):
1. `dotF_swap_left`, `dotF_swap_right`, `dotF_swap_pairs`, `dotF_self_left`, `dotF_self_right`:
   proves the index antisymmetry/pair-symmetry of `UV.dotF` at horizon `8` and verifies exact
   vanishing on degenerate repeated axes (`a = b` or `c = e`).
2. `levi_civita_sum_eq_eight_density`: proves that `density.val` equals `1/8` of the full
   24-term `S_4` Levi-Civita contraction
   `∑ σ : Equiv.Perm Axis, (Equiv.Perm.sign σ : ℂ) • UV.dotF (σ 0) (σ 1) (σ 2) (σ 3) = 8 • density.val`.
3. `adj_density_all_axes`, `density_adj_all_axes`, `adj_dotF_even_examples`,
   `adj_I_smul_density_even`: proves that `density` is odd under `UV.adj r` (and `A.adj 8 r`)
   for all four coordinate axes `r : Axis` (not only `timeAxis`), contrasts this with
   time-reflection-even pairings `dotF 0 1 0 1` and `dotF 0 3 0 3`, and verifies the
   antilinearity boundary `UV.adj timeAxis (I • density.val) = I • density.val`.
4. `probe_density_all_three_pairings` and `projection_density_and_square_linIndep`:
   constructs constant on-shell Maxwell test fields probing each of the three pairings in
   `density` separately (values `+1`, `-1`, `+1`) together with a pure-`01` field on which
   `density` vanishes while `dotF 0 1 0 1` evaluates to `1`, proving `ℂ`-linear independence of
   `Free.projection density` and `Free.projection ⟨dotF 0 1 0 1, dotF_mem ..⟩`.
5. `time_correlator_I_smul_sign_flip`, `density_not_ae_nonneg`, and `wick_density_neg`:
   shows conditionally on `hc : X.Content P T` and `hS : Fields.Euclidean S` at each scale `k`
   that multiplying `density` by `Complex.I` flips both the `F.adj timeAxis` eigenvalue and the
   `time_correlator` two-point sign (`≥ 0` at every positive time separation `r > 0` from any
   base point `z : E4`, and `> 0` at some positive time separation `r > 0` from `0`), applies
   `ReflectionOdd.not_ae_nonneg` to `X.choice k density`, and (conditionally on
   `hc : X.Content P T` alone) derives strict negativity
   `∀ r > 0, UV.Free.wick (fun _ : Fin 2 => 8) (points ![0, r • basis timeAxis]) ![density, density] < 0`
   at every positive time separation from the origin via `hc.detects`.

- **Reviewed Task:** `T002-24`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

noncomputable section

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_24

open YM YM.Massive YM.Massive.UV YM.Massive.Fields YM.QCD YM.QCD.Lat
open LeanHEP.Topics.ContinuumQCD.GluonicDensity
open MeasureTheory Set TensorProduct
open scoped BigOperators TensorProduct InnerProductSpace ComplexOrder

def pairPol (a b c e : Axis) : UV.GPol :=
  ∑ k, UV.curvature a b k * UV.curvature c e k

lemma takeCurl_swap (A : Labels.Taylor su 0) (a b : Axis) :
    Maxwell.takeCurl A b a (fun _ => 0) = -Maxwell.takeCurl A a b (fun _ => 0) := by
  rw [curl_at_zero, curl_at_zero, neg_sub]

lemma takeCurl_self (A : Labels.Taylor su 0) (a : Axis) :
    Maxwell.takeCurl A a a (fun _ => 0) = 0 := by
  rw [curl_at_zero, sub_self]

lemma pairPol_swap_left (a b c e : Axis) :
    pairPol b a c e = -pairPol a b c e := by
  apply Labels.eval_ext
  intro J
  rw [map_neg]
  change Labels.read J (∑ k, UV.curvature b a k * UV.curvature c e k) =
    -Labels.read J (∑ k, UV.curvature a b k * UV.curvature c e k)
  rw [read_curvature_pair, read_curvature_pair, takeCurl_swap, inner_neg_left, Complex.ofReal_neg]

lemma pairPol_swap_right (a b c e : Axis) :
    pairPol a b e c = -pairPol a b c e := by
  apply Labels.eval_ext
  intro J
  rw [map_neg]
  change Labels.read J (∑ k, UV.curvature a b k * UV.curvature e c k) =
    -Labels.read J (∑ k, UV.curvature a b k * UV.curvature c e k)
  rw [read_curvature_pair, read_curvature_pair, takeCurl_swap (J 0) c e, inner_neg_right,
    Complex.ofReal_neg]

lemma pairPol_swap_pairs (a b c e : Axis) :
    pairPol c e a b = pairPol a b c e := by
  apply Labels.eval_ext
  intro J
  change Labels.read J (∑ k, UV.curvature c e k * UV.curvature a b k) =
    Labels.read J (∑ k, UV.curvature a b k * UV.curvature c e k)
  rw [read_curvature_pair, read_curvature_pair, real_inner_comm]

lemma pairPol_self_left (a c e : Axis) :
    pairPol a a c e = 0 := by
  apply Labels.eval_ext
  intro J
  rw [map_zero]
  change Labels.read J (∑ k, UV.curvature a a k * UV.curvature c e k) = 0
  rw [read_curvature_pair, takeCurl_self, inner_zero_left, Complex.ofReal_zero]

lemma pairPol_self_right (a b c : Axis) :
    pairPol a b c c = 0 := by
  apply Labels.eval_ext
  intro J
  rw [map_zero]
  change Labels.read J (∑ k, UV.curvature a b k * UV.curvature c c k) = 0
  rw [read_curvature_pair, takeCurl_self, inner_zero_right, Complex.ofReal_zero]

/-- Antisymmetry of `UV.dotF` in the first pair of indices. -/
theorem dotF_swap_left (a b c e : Axis) :
    UV.dotF (d := 8) b a c e = -UV.dotF (d := 8) a b c e := by
  change pairPol b a c e ⊗ₜ[ℂ] (1 : UV.SpinPol 8) = -(pairPol a b c e ⊗ₜ[ℂ] (1 : UV.SpinPol 8))
  rw [pairPol_swap_left, TensorProduct.neg_tmul]

/-- Antisymmetry of `UV.dotF` in the second pair of indices. -/
theorem dotF_swap_right (a b c e : Axis) :
    UV.dotF (d := 8) a b e c = -UV.dotF (d := 8) a b c e := by
  change pairPol a b e c ⊗ₜ[ℂ] (1 : UV.SpinPol 8) = -(pairPol a b c e ⊗ₜ[ℂ] (1 : UV.SpinPol 8))
  rw [pairPol_swap_right, TensorProduct.neg_tmul]

/-- Symmetry of `UV.dotF` under exchanging the two index pairs. -/
theorem dotF_swap_pairs (a b c e : Axis) :
    UV.dotF (d := 8) c e a b = UV.dotF (d := 8) a b c e := by
  change pairPol c e a b ⊗ₜ[ℂ] (1 : UV.SpinPol 8) = pairPol a b c e ⊗ₜ[ℂ] (1 : UV.SpinPol 8)
  rw [pairPol_swap_pairs]

/-- Repeated indices in the first slot annihilate `UV.dotF`. -/
theorem dotF_self_left (a c e : Axis) :
    UV.dotF (d := 8) a a c e = 0 := by
  change pairPol a a c e ⊗ₜ[ℂ] (1 : UV.SpinPol 8) = 0
  rw [pairPol_self_left, TensorProduct.zero_tmul]

/-- Repeated indices in the second slot annihilate `UV.dotF`. -/
theorem dotF_self_right (a b c : Axis) :
    UV.dotF (d := 8) a b c c = 0 := by
  change pairPol a b c c ⊗ₜ[ℂ] (1 : UV.SpinPol 8) = 0
  rw [pairPol_self_right, TensorProduct.zero_tmul]

def pairingRep : Fin 3 → Equiv.Perm Axis
  | 0 => 1
  | 1 => Equiv.swap (1 : Axis) 2
  | 2 => Equiv.swap (1 : Axis) 3 * Equiv.swap (2 : Axis) 3

def pairSym (b₁ b₂ b₃ : Bool) : Equiv.Perm Axis :=
  (if b₁ then Equiv.swap (0 : Axis) 2 * Equiv.swap (1 : Axis) 3 else 1) *
    (if b₂ then Equiv.swap (0 : Axis) 1 else 1) *
      (if b₃ then Equiv.swap (2 : Axis) 3 else 1)

def permDecomp (x : Fin 3 × Bool × Bool × Bool) : Equiv.Perm Axis :=
  pairingRep x.1 * pairSym x.2.1 x.2.2.1 x.2.2.2

lemma permDecomp_injective : Function.Injective permDecomp := by
  decide

def permDecompEquiv : (Fin 3 × Bool × Bool × Bool) ≃ Equiv.Perm Axis :=
  Equiv.ofBijective permDecomp
    ((Fintype.bijective_iff_injective_and_card permDecomp).2
      ⟨permDecomp_injective, by decide⟩)

lemma signed_dotF_mul_swap01 (σ : Equiv.Perm Axis) :
    ((Equiv.Perm.sign (σ * Equiv.swap (0 : Axis) 1) : ℤ) : ℂ) •
      UV.dotF (d := 8)
        ((σ * Equiv.swap (0 : Axis) 1) 0) ((σ * Equiv.swap (0 : Axis) 1) 1)
        ((σ * Equiv.swap (0 : Axis) 1) 2) ((σ * Equiv.swap (0 : Axis) 1) 3) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • UV.dotF (d := 8) (σ 0) (σ 1) (σ 2) (σ 3) := by
  have h0 : (σ * Equiv.swap (0 : Axis) 1) 0 = σ 1 := by simp
  have h1 : (σ * Equiv.swap (0 : Axis) 1) 1 = σ 0 := by simp
  have h2 : (σ * Equiv.swap (0 : Axis) 1) 2 = σ 2 := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  have h3 : (σ * Equiv.swap (0 : Axis) 1) 3 = σ 3 := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  rw [h0, h1, h2, h3, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Axis) ≠ 1),
    dotF_swap_left]
  simp [smul_neg, neg_smul]

lemma signed_dotF_mul_swap23 (σ : Equiv.Perm Axis) :
    ((Equiv.Perm.sign (σ * Equiv.swap (2 : Axis) 3) : ℤ) : ℂ) •
      UV.dotF (d := 8)
        ((σ * Equiv.swap (2 : Axis) 3) 0) ((σ * Equiv.swap (2 : Axis) 3) 1)
        ((σ * Equiv.swap (2 : Axis) 3) 2) ((σ * Equiv.swap (2 : Axis) 3) 3) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • UV.dotF (d := 8) (σ 0) (σ 1) (σ 2) (σ 3) := by
  have h0 : (σ * Equiv.swap (2 : Axis) 3) 0 = σ 0 := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  have h1 : (σ * Equiv.swap (2 : Axis) 3) 1 = σ 1 := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  have h2 : (σ * Equiv.swap (2 : Axis) 3) 2 = σ 3 := by simp
  have h3 : (σ * Equiv.swap (2 : Axis) 3) 3 = σ 2 := by simp
  rw [h0, h1, h2, h3, map_mul, Equiv.Perm.sign_swap (by decide : (2 : Axis) ≠ 3),
    dotF_swap_right]
  simp [smul_neg, neg_smul]

lemma signed_dotF_mul_swapPairs (σ : Equiv.Perm Axis) :
    let τ := Equiv.swap (0 : Axis) 2 * Equiv.swap (1 : Axis) 3
    ((Equiv.Perm.sign (σ * τ) : ℤ) : ℂ) •
      UV.dotF (d := 8) ((σ * τ) 0) ((σ * τ) 1) ((σ * τ) 2) ((σ * τ) 3) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • UV.dotF (d := 8) (σ 0) (σ 1) (σ 2) (σ 3) := by
  intro τ
  have h0 : (σ * τ) 0 = σ 2 := by
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  have h1 : (σ * τ) 1 = σ 3 := by
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  have h2 : (σ * τ) 2 = σ 0 := by
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  have h3 : (σ * τ) 3 = σ 1 := by
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  have hsign : Equiv.Perm.sign τ = 1 := by
    simp [τ, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Axis) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Axis) ≠ 3)]
  rw [h0, h1, h2, h3, map_mul, hsign, mul_one, dotF_swap_pairs]

lemma signed_dotF_permDecomp (p : Fin 3) (b₁ b₂ b₃ : Bool) :
    let σ := permDecomp (p, b₁, b₂, b₃)
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • UV.dotF (d := 8) (σ 0) (σ 1) (σ 2) (σ 3) =
      ((Equiv.Perm.sign (pairingRep p) : ℤ) : ℂ) •
        UV.dotF (d := 8) (pairingRep p 0) (pairingRep p 1) (pairingRep p 2) (pairingRep p 3) := by
  dsimp only [permDecomp, pairSym]
  cases b₃ with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    cases b₂ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      cases b₁ with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        exact signed_dotF_mul_swapPairs (pairingRep p)
    | true =>
      simp only [↓reduceIte, ← mul_assoc]
      rw [signed_dotF_mul_swap01]
      cases b₁ with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        exact signed_dotF_mul_swapPairs (pairingRep p)
  | true =>
    simp only [↓reduceIte, ← mul_assoc]
    rw [signed_dotF_mul_swap23]
    cases b₂ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      cases b₁ with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        exact signed_dotF_mul_swapPairs (pairingRep p)
    | true =>
      simp only [↓reduceIte]
      rw [signed_dotF_mul_swap01]
      cases b₁ with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        exact signed_dotF_mul_swapPairs (pairingRep p)

/-- The full 24-term `S_4` Levi-Civita contraction of `UV.dotF` equals `8 • density.val`,
confirming the three pairings and signs of `density` up to the overall factor of `8`. -/
theorem levi_civita_sum_eq_eight_density :
    ∑ σ : Equiv.Perm Axis,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • UV.dotF (d := 8) (σ 0) (σ 1) (σ 2) (σ 3) =
      (8 : ℂ) • density.val := by
  rw [← Fintype.sum_equiv permDecompEquiv
    (fun x => ((Equiv.Perm.sign (permDecomp x) : ℤ) : ℂ) •
      UV.dotF (d := 8) (permDecomp x 0) (permDecomp x 1) (permDecomp x 2) (permDecomp x 3))
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      UV.dotF (d := 8) (σ 0) (σ 1) (σ 2) (σ 3))
    (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  have hinner (p : Fin 3) :
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        ((Equiv.Perm.sign (permDecomp (p, b₁, b₂, b₃)) : ℤ) : ℂ) •
          UV.dotF (d := 8) (permDecomp (p, b₁, b₂, b₃) 0) (permDecomp (p, b₁, b₂, b₃) 1)
            (permDecomp (p, b₁, b₂, b₃) 2) (permDecomp (p, b₁, b₂, b₃) 3) =
        (8 : ℂ) • (((Equiv.Perm.sign (pairingRep p) : ℤ) : ℂ) •
          UV.dotF (d := 8)
            (pairingRep p 0) (pairingRep p 1) (pairingRep p 2) (pairingRep p 3)) := by
    simp_rw [signed_dotF_permDecomp]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, smul_smul]
    congr 1
    ring
  simp_rw [hinner, ← Finset.smul_sum, Fin.sum_univ_three]
  have hp0 : ((Equiv.Perm.sign (pairingRep 0) : ℤ) : ℂ) •
      UV.dotF (d := 8) (pairingRep 0 0) (pairingRep 0 1) (pairingRep 0 2) (pairingRep 0 3) =
      UV.dotF (d := 8) 0 1 2 3 := by
    simp [pairingRep]
  have hp1 : ((Equiv.Perm.sign (pairingRep 1) : ℤ) : ℂ) •
      UV.dotF (d := 8) (pairingRep 1 0) (pairingRep 1 1) (pairingRep 1 2) (pairingRep 1 3) =
      -UV.dotF (d := 8) 0 2 1 3 := by
    have h0 : pairingRep 1 0 = 0 := by decide
    have h1 : pairingRep 1 1 = 2 := by decide
    have h2 : pairingRep 1 2 = 1 := by decide
    have h3 : pairingRep 1 3 = 3 := by decide
    have hs : Equiv.Perm.sign (pairingRep 1) = -1 := by decide
    rw [h0, h1, h2, h3, hs]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact neg_one_smul ℂ (UV.dotF (d := 8) 0 2 1 3)
  have hp2 : ((Equiv.Perm.sign (pairingRep 2) : ℤ) : ℂ) •
      UV.dotF (d := 8) (pairingRep 2 0) (pairingRep 2 1) (pairingRep 2 2) (pairingRep 2 3) =
      UV.dotF (d := 8) 0 3 1 2 := by
    have h0 : pairingRep 2 0 = 0 := by decide
    have h1 : pairingRep 2 1 = 3 := by decide
    have h2 : pairingRep 2 2 = 1 := by decide
    have h3 : pairingRep 2 3 = 2 := by decide
    have hs : Equiv.Perm.sign (pairingRep 2) = 1 := by decide
    rw [h0, h1, h2, h3, hs]
    simp
  rw [hp0, hp1, hp2]
  change (8 : ℂ) • (UV.dotF (d := 8) 0 1 2 3 + -UV.dotF (d := 8) 0 2 1 3 +
      UV.dotF (d := 8) 0 3 1 2) =
    (8 : ℂ) • (UV.dotF (d := 8) 0 1 2 3 - UV.dotF (d := 8) 0 2 1 3 +
      UV.dotF (d := 8) 0 3 1 2)
  rw [sub_eq_add_neg]

/-- `density.val` changes sign under `UV.adj r` for every coordinate axis `r : Axis`
(all three spatial reflections as well as `timeAxis`). -/
theorem adj_density_all_axes (r : Axis) :
    UV.adj r density.val = -density.val := by
  change UV.adj r (UV.dotF 0 1 2 3 - UV.dotF 0 2 1 3 + UV.dotF 0 3 1 2 : UV.Pol 8) =
    -(UV.dotF 0 1 2 3 - UV.dotF 0 2 1 3 + UV.dotF 0 3 1 2)
  rw [map_add, map_sub, adj_dotF, adj_dotF, adj_dotF]
  have hprod :
      (reflectionSign r 0 * reflectionSign r 1) * (reflectionSign r 2 * reflectionSign r 3) = -1 ∧
      (reflectionSign r 0 * reflectionSign r 2) * (reflectionSign r 1 * reflectionSign r 3) = -1 ∧
      (reflectionSign r 0 * reflectionSign r 3) * (reflectionSign r 1 * reflectionSign r 2) = -1 := by
    fin_cases r <;> simp [reflectionSign]
  rcases hprod with ⟨h1, h2, h3⟩
  rw [h1, h2, h3]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]
  exact negate_signed_sum _ _ _

/-- For any `A : RawSym`, `density` is odd under `A.adj 8 r` for every coordinate axis `r : Axis`. -/
theorem density_adj_all_axes (A : RawSym) (r : Axis) :
    A.adj 8 r density = -density := by
  apply Subtype.ext
  rw [A.adjActs]
  exact adj_density_all_axes r

/-- Contrast with time-reflection-even pairings: `dotF 0 1 0 1` (zero time indices) and
`dotF 0 3 0 3` (two time indices) are both fixed by `UV.adj timeAxis`. -/
theorem adj_dotF_even_examples :
    UV.adj timeAxis (UV.dotF (d := 8) 0 1 0 1) = UV.dotF (d := 8) 0 1 0 1 ∧
    UV.adj timeAxis (UV.dotF (d := 8) 0 3 0 3) = UV.dotF (d := 8) 0 3 0 3 := by
  constructor
  · rw [adj_dotF]
    have h : (reflectionSign timeAxis 0 * reflectionSign timeAxis 1) *
        (reflectionSign timeAxis 0 * reflectionSign timeAxis 1) = 1 := by
      simp [reflectionSign, timeAxis]
    rw [h]
    simp
  · rw [adj_dotF]
    have h : (reflectionSign timeAxis 0 * reflectionSign timeAxis 3) *
        (reflectionSign timeAxis 0 * reflectionSign timeAxis 3) = 1 := by
      simp [reflectionSign, timeAxis]
    rw [h]
    simp

/-- Antilinearity boundary of `UV.adj`: multiplying `density` by `I` yields a
time-reflection-even label under `UV.adj timeAxis` and under `A.adj 8 timeAxis`. -/
theorem adj_I_smul_density_even :
    UV.adj timeAxis (Complex.I • density.val) = Complex.I • density.val ∧
    ∀ A : RawSym, A.adj 8 timeAxis (Complex.I • density) = Complex.I • density := by
  have hpol : UV.adj timeAxis (Complex.I • density.val) = Complex.I • density.val := by
    rw [map_smulₛₗ, adj_density_all_axes]
    simp [smul_neg, neg_smul]
  refine ⟨hpol, fun A => ?_⟩
  apply Subtype.ext
  rw [A.adjActs]
  exact hpol

/-- Indicator returning `1` on ordered axis pairs `(p, q)` and `(r, s)`, and `0` otherwise. -/
def twoPlaneEntry (p q r s a b : Axis) : ℝ :=
  if (a = p ∧ b = q) ∨ (a = r ∧ b = s) then 1 else 0

/-- Constant antisymmetric Maxwell two-form along unit color `c` formed by antisymmetrizing
`twoPlaneEntry p q r s` (taking values `±1 • unitColor su c` in planes `(p, q)` and `(r, s)`
when `p ≠ q`, `r ≠ s`, and `(r, s) ≠ (q, p)`). -/
def twoPlaneField (p q r s : Axis) (c : su.ColorIndex) : Maxwell.Field su.Color :=
  fun a b _ => (twoPlaneEntry p q r s a b - twoPlaneEntry p q r s b a) • Maxwell.unitColor su c

lemma twoPlaneField_wave (p q r s : Axis) (c : su.ColorIndex) :
    Maxwell.WaveOn Set.univ (twoPlaneField p q r s c) := by
  have hg (i a b : Axis) (x : E4) : Maxwell.grad i (twoPlaneField p q r s c a b) x = 0 := by
    change (fderiv ℝ
      (fun _ : E4 => (twoPlaneEntry p q r s a b - twoPlaneEntry p q r s b a) •
        Maxwell.unitColor su c) x) (basis i) = 0
    simp
  refine ⟨fun _ _ _ _ => contDiffAt_const, ?_, ?_, ?_⟩
  · intro a b x _
    simp only [twoPlaneField, ← neg_smul, neg_sub]
  all_goals simp [hg]

def twoPlaneTower (p q r s : Axis) (c : su.ColorIndex) : Maxwell.TaylorTower su :=
  fun j => ⟨Maxwell.WaveOn.nth (twoPlaneField p q r s c) j 0,
    (twoPlaneField_wave p q r s c).jets isOpen_univ (Set.mem_univ _)⟩

def testColor : su.ColorIndex :=
  ⟨0, by rw [Roots.lie_dimension]; decide⟩

lemma read_curvature_twoPlane (p q r s a b : Axis) (k : su.ColorIndex) :
    Labels.read (fun n => Maxwell.gaugeJet (twoPlaneTower p q r s testColor n))
      (UV.curvature a b k) =
      (((twoPlaneEntry p q r s a b - twoPlaneEntry p q r s b a) *
        (if k = testColor then 1 else 0) : ℝ) : ℂ) := by
  rw [read_curvature]
  change (((Maxwell.takeCurl (Maxwell.gaugeJet (twoPlaneTower p q r s testColor 0)) a b
    (fun _ => 0)) k : ℝ) : ℂ) = _
  rw [Maxwell.match_leg]
  change (((Tensor.coeff (twoPlaneField p q r s testColor a b) 0 0 (fun _ => 0)) k : ℝ) : ℂ) = _
  rw [Tensor.coeff_apply_zero]
  simp only [twoPlaneField, PiLp.smul_apply, smul_eq_mul, Maxwell.unitPaint]

lemma probe_pairPol_twoPlane (p q r s a b u v : Axis) :
    Maxwell.probe (twoPlaneTower p q r s testColor) (Maxwell.reduceEq (pairPol a b u v)) =
      (((twoPlaneEntry p q r s a b - twoPlaneEntry p q r s b a) *
        (twoPlaneEntry p q r s u v - twoPlaneEntry p q r s v u) : ℝ) : ℂ) := by
  rw [Maxwell.jet_value]
  change Labels.read _ (∑ k, UV.curvature a b k * UV.curvature u v k) = _
  simp only [map_sum, map_mul, read_curvature_twoPlane]
  rw [Finset.sum_eq_single testColor]
  · simp [Complex.ofReal_mul]
  · intro k _ hne
    simp [hne]
  · simp

def densityGPol : UV.GPol :=
  pairPol 0 1 2 3 - pairPol 0 2 1 3 + pairPol 0 3 1 2

lemma density_val_eq_tmul :
    density.val = densityGPol ⊗ₜ[ℂ] (1 : UV.SpinPol 8) := by
  simp only [density, densityGPol, pairPol, UV.dotF, TensorProduct.add_tmul,
    TensorProduct.sub_tmul]

/-- Independent constant on-shell Maxwell probes detect each of the three signed terms of
`density` (`+1` on `(01,23)`, `-1` on `(02,13)`, `+1` on `(03,12)` via `densityGPol`), while a
single-plane `(01)` constant field annihilates `densityGPol` and evaluates `pairPol 0 1 0 1` to `1`
(which also evaluates to `1` on the `(01,23)` probe). -/
theorem probe_density_all_three_pairings :
    Maxwell.probe (twoPlaneTower 0 1 2 3 testColor) (Maxwell.reduceEq densityGPol) = 1 ∧
    Maxwell.probe (twoPlaneTower 0 2 1 3 testColor) (Maxwell.reduceEq densityGPol) = -1 ∧
    Maxwell.probe (twoPlaneTower 0 3 1 2 testColor) (Maxwell.reduceEq densityGPol) = 1 ∧
    Maxwell.probe (twoPlaneTower 0 1 0 1 testColor) (Maxwell.reduceEq densityGPol) = 0 ∧
    Maxwell.probe (twoPlaneTower 0 1 0 1 testColor) (Maxwell.reduceEq (pairPol 0 1 0 1)) = 1 ∧
    Maxwell.probe (twoPlaneTower 0 1 2 3 testColor) (Maxwell.reduceEq (pairPol 0 1 0 1)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [densityGPol, map_add, map_sub, probe_pairPol_twoPlane, twoPlaneEntry]
  · simp [densityGPol, map_add, map_sub, probe_pairPol_twoPlane, twoPlaneEntry]
  · simp [densityGPol, map_add, map_sub, probe_pairPol_twoPlane, twoPlaneEntry]
  · simp [densityGPol, map_add, map_sub, probe_pairPol_twoPlane, twoPlaneEntry]
  · simp [probe_pairPol_twoPlane, twoPlaneEntry]
  · simp [probe_pairPol_twoPlane, twoPlaneEntry]

/-- Horizon-eight reflection-even label `dotF 0 1 0 1`. -/
def squareLabel : UV.Label 8 :=
  ⟨UV.dotF (d := 8) 0 1 0 1, dotF_mem 0 1 0 1⟩

lemma probe_symbol_eval (X : Maxwell.TaylorTower su) (p : UV.GPol) (x : UV.Label 8)
    (hx : x.val = p ⊗ₜ[ℂ] (1 : UV.SpinPol 8)) :
    TensorProduct.lid ℂ _
      (TensorProduct.map (Maxwell.probe X).toLinearMap LinearMap.id (Free.projection x).val) =
      Maxwell.probe X (Maxwell.reduceEq p) • (1 : ExteriorAlgebra ℂ _) := by
  change TensorProduct.lid ℂ _
    (TensorProduct.map (Maxwell.probe X).toLinearMap LinearMap.id (Free.reduceEq x.val)) = _
  rw [hx, Free.reduceEq, TensorProduct.map_tmul]
  simp only [AlgHom.toLinearMap_apply, map_one, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.lid_tmul]

/-- The free symbols of `density` and of the reflection-even pairing `dotF 0 1 0 1` are
`ℂ`-linearly independent in `UV.Free.Symbol 8`. -/
theorem projection_density_and_square_linIndep (a b : ℂ)
    (h : a • Free.projection density + b • Free.projection squareLabel = 0) :
    a = 0 ∧ b = 0 := by
  have hval : a • (Free.projection density).val + b • (Free.projection squareLabel).val = 0 := by
    simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using
      congrArg Subtype.val h
  let R := ExteriorAlgebra ℂ (QCD.Grass.Seed (QCD.Grass.Pairs (UV.SpinMode 8)) ⧸
    UV.Free.slashEq 8)
  have evalAt (X : Maxwell.TaylorTower su) :
      (a * Maxwell.probe X (Maxwell.reduceEq densityGPol) +
        b * Maxwell.probe X (Maxwell.reduceEq (pairPol 0 1 0 1))) • (1 : R) = 0 := by
    let E := (TensorProduct.lid ℂ R).toLinearMap.comp
      (TensorProduct.map (Maxwell.probe X).toLinearMap (LinearMap.id (R := ℂ) (M := R)))
    have hE := congrArg E hval
    rw [map_zero, map_add, map_smul, map_smul] at hE
    change a • TensorProduct.lid ℂ R
        (TensorProduct.map (Maxwell.probe X).toLinearMap (LinearMap.id (R := ℂ) (M := R))
          (Free.projection density).val) +
      b • TensorProduct.lid ℂ R
        (TensorProduct.map (Maxwell.probe X).toLinearMap (LinearMap.id (R := ℂ) (M := R))
          (Free.projection squareLabel).val) = 0 at hE
    rw [probe_symbol_eval X densityGPol density density_val_eq_tmul,
      probe_symbol_eval X (pairPol 0 1 0 1) squareLabel rfl] at hE
    simpa only [smul_smul, ← add_smul] using hE
  have h01 := evalAt (twoPlaneTower 0 1 0 1 testColor)
  have h0123 := evalAt (twoPlaneTower 0 1 2 3 testColor)
  rcases probe_density_all_three_pairings with ⟨h1, _, _, h0, hs1, hs2⟩
  rw [h0, hs1, mul_zero, zero_add, mul_one] at h01
  rw [h1, hs2, mul_one, mul_one] at h0123
  have hb : b = 0 := by
    by_contra hbne
    have h := congrArg (fun z : R => b⁻¹ • z) h01
    simp [smul_smul, inv_mul_cancel₀ hbne] at h
  rw [hb, add_zero] at h0123
  have ha : a = 0 := by
    by_contra hane
    have h := congrArg (fun z : R => a⁻¹ • z) h0123
    simp [smul_smul, inv_mul_cancel₀ hane] at h
  exact ⟨ha, hb⟩

/-- Phase-choice sharpness of `time_correlator`: under the same hypotheses `hc : X.Content P T`
and `hS : Fields.Euclidean S`, scaling `density` by `I` produces a nonzero time-reflection-even
field whose two-point function flips sign to `≥ 0` at every positive time separation from any
base point and strictly `> 0` at some positive separation from the origin. -/
theorem time_correlator_I_smul_sign_flip {F : Fields} (X : Bases F) {C : Sequence}
    {P : Calibration C} {T : Momentum F} (hc : X.Content P T)
    {S : F.Kernel} (hS : Fields.Euclidean S) (k : ℕ) :
    let w := X.choice k (Complex.I • density)
    w ≠ 0 ∧
    F.adj timeAxis w = w ∧
    (∀ (z : E4) (r : ℝ), 0 < r →
      0 ≤ S 2 (points ![z, z + r • basis timeAxis]) ![w, w]) ∧
    ∃ r : ℝ, 0 < r ∧
      0 < S 2 (points ![0, r • basis timeAxis]) ![w, w] := by
  intro w
  let v := X.choice k density
  have hw_eq : w = Complex.I • v := by
    let L : UV.Label 8 →ₗ[ℂ] F.W :=
      (F.level 8).subtype.comp ((X.frame k 8).toLinearMap.comp Free.projection)
    exact L.map_smul Complex.I density
  have hw_ne : w ≠ 0 := by
    rw [hw_eq]
    exact smul_ne_zero Complex.I_ne_zero (choice_ne_zero X k)
  have hw_even : F.adj timeAxis w = w := by
    rw [hw_eq, map_smulₛₗ, choice_adj X hc k]
    simp [smul_neg, neg_smul, v]
  have hbilin (p : Points 2) : S 2 p ![w, w] = -S 2 p ![v, v] := by
    have h1 : ![w, w] = Function.update (![v, w] : Fin 2 → F.W) 0 (Complex.I • v) := by
      funext i; fin_cases i <;> simp [hw_eq]
    have h1' : Function.update (![v, w] : Fin 2 → F.W) 0 v = ![v, w] := by
      funext i; fin_cases i <;> simp
    have h2 : ![v, w] = Function.update (![v, v] : Fin 2 → F.W) 1 (Complex.I • v) := by
      funext i; fin_cases i <;> simp [hw_eq]
    have h2' : Function.update (![v, v] : Fin 2 → F.W) 1 v = ![v, v] := by
      funext i; fin_cases i <;> simp
    rw [h1, (S 2 p).map_update_smul, h1', h2, (S 2 p).map_update_smul, h2']
    simp only [smul_eq_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  obtain ⟨hle, ⟨r, hr, hlt⟩⟩ := time_correlator X hc hS k
  refine ⟨hw_ne, hw_even, ?_, ⟨r, hr, ?_⟩⟩
  · intro z s hs
    rw [hbilin]
    exact neg_nonneg.mpr (hle z s hs)
  · rw [hbilin]
    exact neg_pos.mpr hlt

/-- Under `hc : X.Content P T` and `hS : Fields.Euclidean S`, direct corollary of
`ReflectionOdd.not_ae_nonneg` at each scale `k`: the real part of
`S 2 (points ![0, x]) ![X.choice k density, X.choice k density]` is not Lebesgue-a.e.
nonnegative on `ContactMass.punctured`. -/
theorem density_not_ae_nonneg {F : Fields} (X : Bases F) {C : Sequence}
    {P : Calibration C} {T : Momentum F} (hc : X.Content P T)
    {S : F.Kernel} (hS : Fields.Euclidean S) (k : ℕ) :
    ¬ ∀ᵐ x ∂(volume.restrict ContactMass.punctured),
      0 ≤ (S 2 (points ![0, x]) ![X.choice k density, X.choice k density]).re :=
  ReflectionOdd.not_ae_nonneg hS (choice_adj X hc k) (choice_ne_zero X k)

/-- Universal-separation contrast in the free Wick reference system: under `hc : X.Content P T`,
`hc.detects` and `density_adj` force the free Wick two-point function of `density` to be
strictly negative at every positive time separation `r > 0` from the origin (not merely at some
existential `r > 0`). -/
theorem wick_density_neg {F : Fields} (X : Bases F) {C : Sequence}
    {P : Calibration C} {T : Momentum F} (hc : X.Content P T)
    {r : ℝ} (hr : 0 < r) :
    UV.Free.wick (fun _ : Fin 2 => 8) (points ![0, r • basis timeAxis]) ![density, density] < 0 := by
  have hpos := hc.detects 8 density projection_ne_zero r hr
  rw [density_adj P.sym] at hpos
  have upd (w : UV.Label 8) :
      Function.update (![density, density] : Fin 2 → UV.Label 8) 0 w = ![w, density] := by
    funext i; fin_cases i <;> simp
  have hneg :
      UV.Free.wick (fun _ : Fin 2 => 8) (points ![0, r • basis timeAxis]) ![-density, density] =
        -UV.Free.wick (fun _ : Fin 2 => 8) (points ![0, r • basis timeAxis]) ![density, density] := by
    simpa only [upd] using
      (UV.Free.wick (fun _ : Fin 2 => 8) (points ![0, r • basis timeAxis])).map_update_neg
        ![density, density] 0 density
  rw [hneg] at hpos
  exact neg_pos.mp hpos

def reviewSources : LeanProvenance where
  localDecl := ``levi_civita_sum_eq_eight_density
  sources := [
    { moduleName := `YM.Massive.Target.Labels, declaration := ``YM.Massive.UV.Label },
    { moduleName := `YM.Massive.Target.Labels, declaration := ``YM.Massive.UV.dotF },
    { moduleName := `YM.Massive.Target.Labels, declaration := ``YM.Massive.UV.adj },
    { moduleName := `YM.Massive.Target.Wick, declaration := ``YM.Massive.UV.Free.projection },
    { moduleName := `YM.Massive.Target.Wick, declaration := ``YM.Massive.UV.Free.wick },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Bases.Content.detects },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Euclidean }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_24
