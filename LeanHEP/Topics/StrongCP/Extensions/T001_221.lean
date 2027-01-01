import LeanHEP.Common.Provenance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# The two electric sectors for SO(3) gauge functions on a circle

We take the holonomy reduction as input. Periodic SU(2) gauge transformations
act by conjugation. An antiperiodic lift additionally sends the holonomy to
its negative. SU(2) conjugacy classes are parametrised by half the trace,
`x = cos θ`, with `0 ≤ θ ≤ π`. Thus connected invariance is built into
the class coordinate and the second component acts by `x ↦ -x`.

With normalized Haar measure the Weyl density is `(2/π) sin² θ dθ`.
We use the class Peter–Weyl theorem: the irreducible characters, indexed by
twice the spin `n = 2j`, form an orthonormal basis. In the Weyl formula,
multiplication by `sin θ` identifies these characters with the ordinary
sine basis on `[0,π]`. Series of characters are understood in L². The
smooth character at the endpoints is defined by a polynomial. In particular
the formula for the character requires no division by a vanishing sine.

The kinetic operator is the regular Haar Casimir, with positive scale κ and
no theta term or boundary functional. Its radial polynomial expression yields
the diagonal action below. The operator domain consists of square-summable
coefficients for which the energy-weighted coefficients are square summable.

Ai:2024vfa (2403.00747v1), torus.tex:L680 and L723, discusses derivative
constraints and the connectedness of a different transformation space.
The two-component group of circle gauge transformations provides an independent test of those steps.

Signed by @arossia94, model gpt-6.2-astra, reasoning effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_221

open Polynomial Polynomial.Chebyshev MeasureTheory
open scoped ENNReal

noncomputable section

/-- Spin-`n/2` character at half-trace `x`. -/
def character (n : ℕ) (x : ℝ) : ℝ := (U ℝ n).eval x

theorem character_weyl (n : ℕ) (θ : ℝ) :
    character n (Real.cos θ) * Real.sin θ = Real.sin (((n : ℝ) + 1) * θ) := by
  simp [character]

theorem character_center (n : ℕ) (x : ℝ) :
    character n (-x) = (-1 : ℝ) ^ n * character n x := by
  simp [character]

/-- Normalization in which the spin-j Casimir is κ j(j+1). -/
def energy (κ : ℝ) (n : ℕ) : ℝ := κ / 4 * (n : ℝ) * ((n : ℝ) + 2)

/-- The regular radial Casimir in half-trace coordinates on polynomials. -/
def radial (κ : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  κ / 4 * (3 * x * p.derivative.eval x - (1 - x ^ 2) * p.derivative.derivative.eval x)

theorem radial_character (κ : ℝ) (n : ℕ) (x : ℝ) :
    radial κ (U ℝ n) x = energy κ n * character n x := by
  have h := one_sub_X_sq_mul_iterate_derivative_U_eval (R := ℝ) (n : ℤ) 0 x
  simp at h
  unfold radial energy character
  rw [h]
  ring

/-- The nonidentity element of the component group squares to the identity. -/
theorem component_phases (z : ℂ) : z ^ 2 = 1 ↔ z = 1 ∨ z = -1 := sq_eq_one_iff

abbrev Coeff := ℕ → ℂ

def SquareSummable (a : Coeff) : Prop := Summable (fun n => ‖a n‖ ^ 2)

def Sector (z : ℂ) (a : Coeff) : Prop := ∀ n, (-1 : ℂ) ^ n * a n = z * a n

theorem sector_iff_support (z : ℂ) (a : Coeff) :
    Sector z a ↔ ∀ n, a n ≠ 0 → (-1 : ℂ) ^ n = z := by
  constructor
  · intro h n hn
    exact mul_right_cancel₀ hn (h n)
  · intro h n
    by_cases hn : a n = 0
    · simp [hn]
    · rw [h n hn]

theorem allowed_coefficients (a : Coeff) :
    (Sector 1 a ↔ ∀ n, a n ≠ 0 → Even n) ∧
    (Sector (-1) a ↔ ∀ n, a n ≠ 0 → Odd n) := by
  simp only [sector_iff_support, neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1),
    neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1), and_self]

/-- Weyl measure for half the trace; the real square root gives density zero
outside the physical interval. The fixed class x=0 has measure zero. -/
def weylMeasure : Measure ℝ :=
  volume.withDensity fun x : ℝ => ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2))

instance : NullSingletonClass weylMeasure := by unfold weylMeasure; infer_instance

theorem reflection_preserves_weyl : MeasurePreserving Neg.neg weylMeasure weylMeasure := by
  refine ⟨measurable_neg, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply measurable_neg hs, weylMeasure,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have mp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have he : MeasurableEmbedding (fun x : ℝ => -x) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hh := mp.setLIntegral_comp_preimage_emb he
    (fun x : ℝ => ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2))) s
  simpa only [even_two.neg_pow] using hh


abbrev ClassSpace := Lp ℂ 2 weylMeasure

/-- Pullback of a class function along the nonidentity component's action. -/
def reflect : ClassSpace →ₗᵢ[ℂ] ClassSpace :=
  Lp.compMeasurePreservingₗᵢ ℂ Neg.neg reflection_preserves_weyl

/-- The external class Peter–Weyl input is completeness and orthonormality
of the explicit character representatives. No phase or energy is assumed. -/
structure CharacterBasis where
  basis : HilbertBasis ℕ ℂ ClassSpace
  represents : ∀ n : ℕ, ⇑(basis n) =ᵐ[weylMeasure] fun x => (character n x : ℂ)

theorem reflect_basis (B : CharacterBasis) (n : ℕ) :
    reflect (B.basis n) = ((-1 : ℂ) ^ n) • B.basis n := by
  apply Lp.ext
  have pull := Lp.coeFn_compMeasurePreserving (B.basis n) reflection_preserves_weyl
  have onNeg := reflection_preserves_weyl.quasiMeasurePreserving.ae_eq_comp (B.represents n)
  filter_upwards [pull, onNeg, B.represents n, Lp.coeFn_smul ((-1 : ℂ) ^ n) (B.basis n)]
    with x h₁ h₂ h₃ h₄
  change (reflect (B.basis n)) x = _ at h₁ ⊢
  change _ = (B.basis n) (-x) at h₁
  change (B.basis n) (-x) = ↑(character n (-x)) at h₂
  rw [h₁, h₂, h₄, character_center]
  simp [h₃]

theorem reflect_coefficient (B : CharacterBasis) (f : ClassSpace) (n : ℕ) :
    B.basis.repr (reflect f) n = (-1 : ℂ) ^ n * B.basis.repr f n := by
  have h := reflect.inner_map_map (B.basis n) f
  rw [reflect_basis, inner_smul_left] at h
  simp only [map_pow, map_neg, map_one] at h
  rw [B.basis.repr_apply_apply, B.basis.repr_apply_apply, ← h]
  rw [← mul_assoc, ← mul_pow]
  simp

/-- Geometric central equivariance is equivalent to the coefficient constraint.
The complete basis lets this apply to every L² class function. -/
theorem reflect_iff_sector (B : CharacterBasis) (f : ClassSpace) (z : ℂ) :
    reflect f = z • f ↔ Sector z (B.basis.repr f) := by
  have heq : ∀ n : ℕ, B.basis.repr (z • f) n = z * B.basis.repr f n := by
    intro n
    rw [map_smul]
    rfl
  constructor
  · intro h n
    rw [← reflect_coefficient, h, heq]
  · intro h
    apply B.basis.repr.injective
    apply lp.ext
    funext n
    rw [reflect_coefficient, heq, h n]

/-- Every square-summable sequence is realized by a unique L² class function
once the character basis is fixed. -/
theorem coefficients_realized (B : CharacterBasis) (a : Coeff) :
    SquareSummable a ↔ ∃! f : ClassSpace, (B.basis.repr f : Coeff) = a := by
  constructor
  · intro h
    have hm : Memℓp a 2 := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      (by simpa [SquareSummable] using h)
    let v : lp (fun _ : ℕ => ℂ) 2 := ⟨a, hm⟩
    refine ⟨B.basis.repr.symm v, ?_, ?_⟩
    · exact congrArg (fun w : lp (fun _ : ℕ => ℂ) 2 => (w : Coeff))
        (B.basis.repr.apply_symm_apply v)
    · intro f hf
      apply B.basis.repr.injective
      rw [B.basis.repr.apply_symm_apply]
      exact lp.ext hf
  · rintro ⟨f, rfl, _⟩
    simpa [SquareSummable, B.basis.repr_apply_apply] using B.basis.summable_norm_inner_sq f

/-- Equivariance of a representative almost everywhere matches the geometric
L² equation, so choices of values on the fixed conjugacy class are immaterial. -/
theorem reflect_iff_ae (f : ClassSpace) (z : ℂ) :
    reflect f = z • f ↔ ∀ᵐ x ∂weylMeasure, f (-x) = z * f x := by
  have hp := Lp.coeFn_compMeasurePreserving f reflection_preserves_weyl
  have hs := Lp.coeFn_smul z f
  constructor
  · intro h
    filter_upwards [hp, hs] with x hx hy
    change (reflect f) x = f (-x) at hx
    rw [← hx, h]
    exact hy
  · intro h
    apply Lp.ext
    filter_upwards [hp, hs, h] with x hx hy hz
    exact hx.trans (hz.trans hy.symm)

def hamiltonian (κ : ℝ) (a : Coeff) : Coeff := fun n => energy κ n * a n

def InDomain (κ : ℝ) (a : Coeff) : Prop := SquareSummable a ∧ SquareSummable (hamiltonian κ a)

theorem hamiltonian_preserves_sector {z : ℂ} {a : Coeff} (ha : Sector z a) (κ : ℝ) :
    Sector z (hamiltonian κ a) := by
  intro n
  unfold hamiltonian
  calc
    _ = (energy κ n : ℂ) * ((-1 : ℂ) ^ n * a n) := by ring
    _ = _ := by rw [ha n]; ring

/-- A nonzero normalizable eigenstate in the operator domain with component phase z. -/
def IsLevel (κ : ℝ) (z : ℂ) (E : ℝ) : Prop :=
  ∃ a : Coeff, InDomain κ a ∧ Sector z a ∧ (∃ n, a n ≠ 0) ∧
    ∀ n, hamiltonian κ a n = (E : ℂ) * a n

theorem single_in_domain (κ : ℝ) (m : ℕ) :
    InDomain κ (fun n => if n = m then 1 else 0) := by
  constructor <;> apply summable_of_ne_finset_zero (s := {m}) <;>
    intro n hn <;> simp only [Finset.mem_singleton] at hn <;> simp [hamiltonian, hn]

theorem levels_iff (κ : ℝ) (z : ℂ) (E : ℝ) :
    IsLevel κ z E ↔ ∃ n, (-1 : ℂ) ^ n = z ∧ energy κ n = E := by
  constructor
  · rintro ⟨a, _, hs, ⟨n, hn⟩, hE⟩
    exact ⟨n, (sector_iff_support ..).mp hs n hn,
      Complex.ofReal_inj.mp (mul_right_cancel₀ hn (hE n))⟩
  · rintro ⟨m, hs, rfl⟩
    refine ⟨_, single_in_domain κ m, ?_, ⟨m, by simp⟩, ?_⟩
    · intro n
      by_cases h : n = m <;> simp [h, hs]
    · intro n
      by_cases h : n = m <;> simp [hamiltonian, h]

/-- The levels for the two characters of the component group, with spin
k in the plus sector and k+1/2 in the minus sector. -/
theorem sector_energies (κ E : ℝ) :
    (IsLevel κ 1 E ↔ ∃ k : ℕ, E = κ * k * (k + 1)) ∧
    (IsLevel κ (-1) E ↔ ∃ k : ℕ, E = κ * (k + 1 / 2) * (k + 3 / 2)) := by
  have he (k : ℕ) : energy κ (k + k) = κ * k * (k + 1) := by
    unfold energy
    push_cast
    ring
  have ho (k : ℕ) : energy κ (2 * k + 1) = κ * (k + 1 / 2) * (k + 3 / 2) := by
    unfold energy
    push_cast
    ring
  constructor
  · rw [levels_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨k, rfl⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp hn
      exact ⟨k, he k⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k + k, (show Even (k+k) from ⟨k, rfl⟩).neg_one_pow, he k⟩
  · rw [levels_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨k, rfl⟩ := (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).mp hn
      exact ⟨k, ho k⟩
    · rintro ⟨k, rfl⟩
      exact ⟨2 * k + 1, (show Odd (2*k+1) from ⟨k, rfl⟩).neg_one_pow, ho k⟩

/-- At fixed positive scale the index determines the ordering of all levels. -/
theorem energy_strictMono {κ : ℝ} (hκ : 0 < κ) : StrictMono (energy κ) := by
  intro n m h
  have hnm : (n : ℝ) < m := by exact_mod_cast h
  unfold energy
  rw [mul_assoc, mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hnm.le (by positivity))
    (mul_lt_mul_of_pos_left (by linarith) (by exact_mod_cast (Nat.zero_lt_of_lt h)))

/-- For positive kinetic scale every eigenvector at the energy of mode m
vanishes away from m. -/
theorem eigenvector_single {κ : ℝ} (hκ : 0 < κ) {a : Coeff} {m : ℕ}
    (hE : ∀ n, hamiltonian κ a n = (energy κ m : ℂ) * a n) :
    ∀ n, a n = if n = m then a m else 0 := by
  intro n
  split_ifs with h
  · rw [h]
  · by_contra hn
    exact h ((energy_strictMono hκ).injective
      (Complex.ofReal_inj.mp (mul_right_cancel₀ hn (hE n))))

/-- Both sectors exist and their respective lowest energies are attained. -/
theorem ground_levels {κ : ℝ} (hκ : 0 < κ) :
    IsLeast {E | IsLevel κ 1 E} 0 ∧ IsLeast {E | IsLevel κ (-1) E} (3 * κ / 4) := by
  have h0 : energy κ 0 = 0 := by simp [energy]
  have h1 : energy κ 1 = 3 * κ / 4 := by unfold energy; push_cast; ring
  constructor
  · refine ⟨(levels_iff ..).mpr ⟨0, by norm_num, h0⟩, ?_⟩
    intro E hE
    obtain ⟨n, _, rfl⟩ := (levels_iff ..).mp hE
    rw [← h0]
    exact (energy_strictMono hκ).monotone (Nat.zero_le n)
  · refine ⟨(levels_iff ..).mpr ⟨1, by norm_num, h1⟩, ?_⟩
    intro E hE
    obtain ⟨n, hn, rfl⟩ := (levels_iff ..).mp hE
    have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
    rw [← h1]
    exact (energy_strictMono hκ).monotone (Nat.one_le_iff_ne_zero.mpr hn0)

/-- The two sectors have disjoint energy levels for positive kinetic scale.
An intertwiner exchanging them would have to preserve the energy of each
nonzero eigenstate. -/
theorem disjoint_levels {κ : ℝ} (hκ : 0 < κ) (E : ℝ) :
    ¬ (IsLevel κ 1 E ∧ IsLevel κ (-1) E) := by
  rintro ⟨hplus, hminus⟩
  obtain ⟨n, hn, hnE⟩ := (levels_iff ..).mp hplus
  obtain ⟨m, hm, hmE⟩ := (levels_iff ..).mp hminus
  have h := (energy_strictMono hκ).injective (hnE.trans hmE.symm)
  subst m
  rw [hn] at hm
  norm_num at hm

/-- A constant rephasing preserves the central equivariance condition. -/
theorem constant_phase {z c : ℂ} (hc : c ≠ 0) (a : Coeff) :
    Sector z (fun n => c * a n) ↔ Sector z a := by
  rw [sector_iff_support, sector_iff_support]
  exact ⟨fun h n hn => h n (mul_ne_zero hc hn), fun h n hn => h n (right_ne_zero_of_mul hn)⟩

/-- A unit multiplier in the half-trace coordinate. At zero its value is
chosen to be +1; this affects neither its L² class nor its norm. -/
def traceSign (x : ℝ) : ℂ := if x < 0 then -1 else 1

def twist (f : ℝ → ℂ) (x : ℝ) : ℂ := traceSign x * f x

theorem twist_involution (f : ℝ → ℂ) : twist (twist f) = f := by
  funext x
  by_cases hx : x < 0 <;> simp [twist, traceSign, hx]

theorem measurable_traceSign : Measurable traceSign :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem twist_L2 {f : ℝ → ℂ} (hf : MemLp f 2 weylMeasure) :
    MemLp (twist f) 2 weylMeasure ∧
    eLpNorm (twist f) 2 weylMeasure = eLpNorm f 2 weylMeasure := by
  have hm : AEStronglyMeasurable (twist f) weylMeasure :=
    measurable_traceSign.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hn : ∀ᵐ x ∂weylMeasure, ‖f x‖ = ‖twist f x‖ := Filter.Eventually.of_forall fun x => by
    by_cases h : x < 0 <;> simp [twist, traceSign, h]
  exact ⟨hf.congr_norm hm hn, (eLpNorm_congr_norm_ae hf.aestronglyMeasurable hm hn).symm⟩

/-- Sign multiplication exchanges the geometric conditions almost everywhere.
It is its own inverse and preserves the L² norm. -/
theorem twist_sector (z : ℂ) (f : ℝ → ℂ) :
    (∀ᵐ x ∂weylMeasure, twist f (-x) = -z * twist f x) ↔
    (∀ᵐ x ∂weylMeasure, f (-x) = z * f x) := by
  apply Filter.eventually_congr
  filter_upwards [weylMeasure.ae_ne 0] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · have h' : ¬ -x < 0 := by linarith
    simp [twist, traceSign, h, h']
  · have h' : -x < 0 := by linarith
    simp [twist, traceSign, h.not_gt, h']

/-- A continuous odd representative on the physical interval vanishes at the
trace-zero class, even if oddness is originally imposed only almost everywhere. -/
theorem continuous_odd_vanishes {u : ℝ → ℂ}
    (hu : ContinuousOn u (Set.Ioo (-1) 1))
    (hodd : ∀ᵐ x ∂weylMeasure, u (-x) = -u x) : u 0 = 0 := by
  have hvol := (ae_withDensity_iff (μ := (volume : Measure ℝ))
    (f := fun x : ℝ => ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2)))
    (by fun_prop)).mp hodd
  have hlocal : (fun x : ℝ => u (-x)) =ᵐ[volume.restrict (Set.Ioo (-1) 1)] fun x => -u x := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hvol] with x hx hI
    apply hx
    have hs : 0 < 1 - x ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hI.2) (sub_pos.mpr hI.1)]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (div_pos (by norm_num) Real.pi_pos)
      (Real.sqrt_pos.mpr hs))).ne'
  have hneg : Set.MapsTo Neg.neg (Set.Ioo (-1 : ℝ) 1) (Set.Ioo (-1 : ℝ) 1) := by
    rintro x ⟨h₁, h₂⟩
    change -1 < -x ∧ -x < 1
    constructor <;> linarith
  have heq := Measure.eqOn_Ioo_of_ae_eq volume hlocal
    (hu.comp continuous_neg.continuousOn hneg) hu.neg (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)
  simp only [neg_zero] at heq
  linear_combination (norm := ring_nf) heq / 2

/-- At zero kinetic scale the spectral obstruction disappears. -/
theorem zero_scale_levels (z : ℂ) (hz : z ^ 2 = 1) (E : ℝ) :
    IsLevel 0 z E ↔ E = 0 := by
  rw [levels_iff]
  constructor
  · rintro ⟨n, _, rfl⟩
    simp [energy]
  · rintro rfl
    rcases (component_phases z).mp hz with rfl | rfl
    · exact ⟨0, by norm_num, by simp [energy]⟩
    · exact ⟨1, by norm_num, by simp [energy]⟩

/-- Source comparison for the reduced circle model. -/
def reflect_iff_sector_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_221.reflect_iff_sector"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 680, lineEnd := 680 }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

/-- Source comparison for the reduced circle model. -/
def sector_energies_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_221.sector_energies"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 723, lineEnd := 723 }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_221
