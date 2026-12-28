/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_174
import LeanHEP.Topics.StrongCP.Extensions.T001_76
import LeanHEP.Topics.StrongCP.Extensions.T001_89
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.ProjIcc

/-!
# Changes of boundary phase on a unit interval

Ai:2024vfa, `torus.tex` L439–702, distinguishes the phase of a state from its
invariance under a class of transformations. Here the configurations are continuous
real functions on the closed interval. A shift has the prescribed derivative on
the interval and acts on the endpoint phase by the inverse exponential of its
endpoint difference. The fundamental theorem of calculus determines the orbits.

Allowing the transition phase to vary as in torus.tex L658–662 corresponds to
acting on pairs. Freezing it restricts the endpoint difference to integer
multiples of 2π. Requiring the endpoint difference itself to vanish is a
stronger condition. For an unrestricted shift, forgetting the transition
phase leaves just one orbit of potentials.

A choice of representatives normalized at the base point gives a set-theoretic
bijection from equivariant functions on pairs to stabilizer-equivariant functions
on the slice. Restriction also identifies the two sets of cocycles modulo rephasing. The real characters exhibit every winding phase in a
continuous family. Strict invariance is an additional condition. The shifted differential
expression multiplies the plane wave of momentum k by (k−b)²/2.
These statements concern the interval model and the specified group actions.
We choose the quotient or cell norm in each character sector. On the twisted interval
the magnetic graph has a Bloch Sobolev domain. On the line we use the maximal
Fourier multiplier. The report for T001-186 gives the spectra and compares the
hypotheses on gauge fixing, common phases and normalizability with L439–702.
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186

open MeasureTheory Set

abbrev Profile := C(Icc (0 : ℝ) 1, ℝ)

/-- The clamped extension only supplies values for the interval integral and derivatives. -/
def representative (A : Profile) : ℝ → ℝ := IccExtend zero_le_one A

theorem representative_continuous (A : Profile) : Continuous (representative A) :=
  continuous_IccExtend_iff.mpr A.continuous

def coordinate (A : Profile) : ℝ := ∫ x in (0 : ℝ)..1, representative A x

/-- A real shift with endpoint difference d that carries A to B on the closed interval. -/
def Shift (A B : Profile) (d : ℝ) : Prop :=
  ∃ w : ℝ → ℝ, (∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt w (representative B x - representative A x) x) ∧
    w 1 - w 0 = d

theorem shift_iff (A B : Profile) (d : ℝ) : Shift A B d ↔ d = coordinate B - coordinate A := by
  let f := fun x => representative B x - representative A x
  have hf : Continuous f := (representative_continuous B).sub (representative_continuous A)
  have he : (∫ x in (0 : ℝ)..1, f x) = coordinate B - coordinate A :=
    intervalIntegral.integral_sub ((representative_continuous B).intervalIntegrable _ _)
      ((representative_continuous A).intervalIntegrable _ _)
  constructor
  · intro ⟨w, hw, hd⟩
    exact hd.symm.trans ((intervalIntegral.integral_eq_sub_of_hasDerivAt hw
      (hf.intervalIntegrable 0 1)).symm.trans he)
  · rintro rfl
    refine ⟨fun y => ∫ x in (0 : ℝ)..y, f x, fun x _ => (hf.integral_hasStrictDerivAt 0 x).hasDerivAt, ?_⟩
    simpa using he

def Related (allowed : ℝ → Prop) (A B : Profile) : Prop :=
  ∃ d, allowed d ∧ Shift A B d

def PairRelated (allowed : ℝ → Prop) (A B : Profile) (t s : Circle) : Prop :=
  ∃ d, allowed d ∧ Shift A B d ∧ s = t * Circle.exp (-d)

theorem related_iff (P : ℝ → Prop) (A B : Profile) :
    Related P A B ↔ P (coordinate B - coordinate A) := by
  constructor
  · rintro ⟨d, h, hd⟩
    rwa [← (shift_iff A B d).mp hd]
  · exact fun h => ⟨_, h, (shift_iff A B _).mpr rfl⟩

theorem pairRelated_iff (P : ℝ → Prop) (A B : Profile) (t s : Circle) :
    PairRelated P A B t s ↔ P (coordinate B - coordinate A) ∧
      s * Circle.exp (coordinate B) = t * Circle.exp (coordinate A) := by
  have phase : s = t * Circle.exp (-(coordinate B - coordinate A)) ↔
      s * Circle.exp (coordinate B) = t * Circle.exp (coordinate A) := by
    rw [neg_sub, Circle.exp_sub, ← mul_div_assoc, eq_div_iff_mul_eq']
  constructor
  · rintro ⟨d, h, hd, hs⟩
    obtain rfl := (shift_iff A B d).mp hd
    exact ⟨h, phase.mp hs⟩
  · rintro ⟨h, hs⟩
    exact ⟨_, h, (shift_iff A B _).mpr rfl, phase.mpr hs⟩

def Winding (d : ℝ) : Prop := ∃ n : ℤ, d = n * (2 * Real.pi)

theorem winding_iff (A B : Profile) :
    Winding (coordinate B - coordinate A) ↔ Circle.exp (coordinate B) = Circle.exp (coordinate A) := by
  rw [← div_eq_one, ← Circle.exp_sub, Circle.exp_eq_one]
  rfl

theorem unrestricted_orbits (A B : Profile) (t s : Circle) :
    Related (fun _ => True) A B ∧
    (PairRelated (fun _ => True) A B t s ↔
      s * Circle.exp (coordinate B) = t * Circle.exp (coordinate A)) := by
  simp [related_iff, pairRelated_iff]

theorem winding_orbits (A B : Profile) (t s : Circle) :
    (Related Winding A B ↔ Circle.exp (coordinate B) = Circle.exp (coordinate A)) ∧
    (PairRelated Winding A B t s ↔
      Circle.exp (coordinate B) = Circle.exp (coordinate A) ∧ s = t) := by
  rw [related_iff, pairRelated_iff, winding_iff]
  constructor
  · rfl
  · constructor <;> rintro ⟨he, h⟩
    · exact ⟨he, mul_right_cancel (he ▸ h)⟩
    · exact ⟨he, by rw [he, h]⟩

theorem zero_orbits (A B : Profile) (t s : Circle) :
    (Related (· = 0) A B ↔ coordinate B = coordinate A) ∧
    (PairRelated (· = 0) A B t s ↔ coordinate B = coordinate A ∧ s = t) := by
  rw [related_iff, pairRelated_iff, sub_eq_zero]
  constructor
  · rfl
  · constructor <;> rintro ⟨he, h⟩
    · exact ⟨he, mul_right_cancel (he ▸ h)⟩
    · exact ⟨he, by rw [he, h]⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_186

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.OrbitRestriction

variable {G X Y A V : Type*} [Group G] [MulAction G X] [MulAction G Y]
  [Group A] [MulAction A V]

def IsCocycle (c : G → X → Y → A) : Prop :=
  ∀ g k x y, c (g * k) x y = c g (k • x) (k • y) * c k x y

variable {c : G → X → Y → A} {b : Y} {s : Y → G}

def step (s : Y → G) (g : G) (y : Y) : G :=
  (s (g • y))⁻¹ * (g * s y)

theorem step_fixes (hs : ∀ y, s y • b = y) (g : G) (y : Y) :
    step s g y • b = b := by
  calc
    _ = (s (g • y))⁻¹ • (g • y) := by simp [step, mul_smul, hs]
    _ = b := by simpa only [hs] using inv_smul_smul (s (g • y)) b

theorem transport_identity (hc : IsCocycle c) (hs : ∀ y, s y • b = y)
    (g : G) (y : Y) (z : X) :
    c g (s y • z) y * c (s y) z b =
      c (s (g • y)) (step s g y • z) b * c (step s g y) z b := by
  calc
    _ = c (g * s y) z b := by rw [hc, hs]
    _ = c (s (g • y) * step s g y) z b := by simp [step]
    _ = _ := by rw [hc, step_fixes hs]

def Global (c : G → X → Y → A) (V : Type*) [MulAction A V] :=
  {f : X → Y → V // ∀ g x y, f (g • x) (g • y) = c g x y • f x y}

def Slice (c : G → X → Y → A) (b : Y) (V : Type*) [MulAction A V] :=
  {u : X → V // ∀ h : G, h • b = b → ∀ x, u (h • x) = c h x b • u x}

def restrict (b : Y) (f : Global c V) : Slice c b V :=
  ⟨fun x => f.val x b, fun h hh x => by simpa only [hh] using f.property h x b⟩

def extend (hc : IsCocycle c) (hs : ∀ y, s y • b = y) (u : Slice c b V) :
    Global c V := by
  refine ⟨fun x y => c (s y) ((s y)⁻¹ • x) b • u.val ((s y)⁻¹ • x), ?_⟩
  intro g x y
  let z := (s y)⁻¹ • x
  have hx : s y • z = x := smul_inv_smul _ _
  have hz : (s (g • y))⁻¹ • (g • x) = step s g y • z := by
    simp only [step, mul_smul, hx]
  change c _ _ _ • u.val _ = c g x y • (c (s y) z b • u.val z)
  rw [hz, u.property _ (step_fixes hs g y) z,
    ← mul_smul (c (s (g • y)) (step s g y • z) b) (c (step s g y) z b) (u.val z),
    ← mul_smul (c g x y) (c (s y) z b) (u.val z), ← transport_identity hc hs, hx]

def restrictionEquiv (hc : IsCocycle c) (hs : ∀ y, s y • b = y) (hbase : s b = 1) :
    Global c V ≃ Slice c b V where
  toFun := restrict b
  invFun := extend hc hs
  left_inv f := by
    apply Subtype.ext
    funext x y
    change c (s y) ((s y)⁻¹ • x) b • f.val ((s y)⁻¹ • x) b = f.val x y
    rw [← f.property, smul_inv_smul, hs]
  right_inv u := by
    apply Subtype.ext
    funext x
    change c (s b) ((s b)⁻¹ • x) b • u.val ((s b)⁻¹ • x) = u.val x
    have h := hc 1 1 x b
    simp only [one_mul, one_smul] at h
    have h1 : c 1 x b = 1 := by
      exact mul_right_cancel (a := 1) (b := c 1 x b) (c := c 1 x b) (by simpa using h)
        |>.symm
    simp [hbase, h1]

end LeanHEP.Topics.StrongCP.Extensions.T001_186.OrbitRestriction

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.OrbitRestriction

variable {G X Y A : Type*} [Group G] [MulAction G X] [MulAction G Y] [Group A]

def IsSliceCocycle (b : Y) (d : MulAction.stabilizer G b → X → A) : Prop :=
  ∀ h k z, d (h * k) z = d h ((k : G) • z) * d k z

def restrictCocycle (b : Y) (c : G → X → Y → A) (h : MulAction.stabilizer G b)
    (z : X) : A := c h z b

theorem isSliceCocycle_restrict {c : G → X → Y → A} (hc : IsCocycle c) (b : Y) :
    IsSliceCocycle b (restrictCocycle b c) := by
  intro h k z
  have hk : (k : G) • b = b := k.property
  simpa only [restrictCocycle, Subgroup.coe_mul, hk] using hc h k z b

variable {b : Y} {s : Y → G}

def stabilizerStep (hs : ∀ y, s y • b = y) (g : G) (y : Y) : MulAction.stabilizer G b :=
  ⟨step s g y, step_fixes hs g y⟩

theorem stabilizerStep_mul (hs : ∀ y, s y • b = y) (g k : G) (y : Y) :
    stabilizerStep hs (g * k) y = stabilizerStep hs g (k • y) * stabilizerStep hs k y := by
  apply Subtype.ext
  change step s (g * k) y = step s g (k • y) * step s k y
  simp [step, mul_smul, mul_assoc]

def extendCocycle (hs : ∀ y, s y • b = y) (d : MulAction.stabilizer G b → X → A)
    (g : G) (x : X) (y : Y) : A :=
  d (stabilizerStep hs g y) ((s y)⁻¹ • x)

theorem isCocycle_extend (hs : ∀ y, s y • b = y) {d : MulAction.stabilizer G b → X → A}
    (hd : IsSliceCocycle b d) : IsCocycle (extendCocycle hs d) := by
  intro g k x y
  simp only [extendCocycle, stabilizerStep_mul]
  rw [hd]
  change d _ (step s k y • ((s y)⁻¹ • x)) * _ = _
  simp [step, mul_smul]

omit [Group A] in
theorem restrict_extendCocycle (hs : ∀ y, s y • b = y) (hbase : s b = 1)
    (d : MulAction.stabilizer G b → X → A) :
    restrictCocycle b (extendCocycle hs d) = d := by
  funext h x
  have hh : (h : G) • b = b := h.property
  have hstep : stabilizerStep hs (h : G) b = h := by
    apply Subtype.ext
    change (s ((h : G) • b))⁻¹ * ((h : G) * s b) = (h : G)
    simp [hh, hbase]
  simp [restrictCocycle, extendCocycle, hstep, hbase]

end LeanHEP.Topics.StrongCP.Extensions.T001_186.OrbitRestriction

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.TranslationPhase

open Real

/-- A unit-amplitude character of the additive real line. -/
noncomputable def phase (k a : ℝ) : Circle := Circle.exp (k * a)

theorem phase_continuous (k : ℝ) : Continuous (phase k) :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

theorem phase_translate (k a r : ℝ) :
    phase k (a + r) = phase k a * phase k r := by
  simp [phase, mul_add]

/-- Every unit multiplier occurs under a displacement by one full turn. -/
theorem full_turn_surjective : Function.Surjective (fun k => phase k (2 * π)) := by
  intro z
  obtain ⟨r, hr⟩ := Circle.exp_surjective z
  refine ⟨r / (2 * π), ?_⟩
  simpa [phase, div_mul_cancel₀ _ (show (2 * π : ℝ) ≠ 0 by positivity)] using hr

theorem full_turn_eq_one_iff (k : ℝ) :
    phase k (2 * π) = 1 ↔ ∃ n : ℤ, k = n := by
  rw [phase, Circle.exp_eq_one]
  exact exists_congr fun _ => mul_left_inj' (by positivity)

theorem full_turn_periodic_iff (k : ℝ) :
    Function.Periodic (phase k) (2 * π) ↔ ∃ n : ℤ, k = n := by
  rw [← full_turn_eq_one_iff]
  constructor
  · intro h
    simpa [phase] using h 0
  · intro h a
    rw [phase_translate, h, mul_one]

theorem invariant_under_all_translations_iff (k : ℝ) :
    (∀ a r : ℝ, phase k (a + r) = phase k a) ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    apply Circle.exp_pi_ne_one
    simpa [phase, mul_div_cancel₀ _ hk, mul_comm k (π / k)] using h 0 (π / k)
  · rintro rfl a r
    simp [phase]

theorem rephase (k b a : ℝ) :
    phase (-b) a * phase k a = phase (k - b) a := by
  rw [phase, phase, phase, ← Circle.exp_add]
  congr 1
  ring

/-- A change of basis preserves the full-turn multiplier exactly for integral shifts. -/
theorem rephase_same_multiplier_iff (k b : ℝ) :
    phase (k - b) (2 * π) = phase k (2 * π) ↔ ∃ n : ℤ, b = n := by
  simpa [phase, sub_mul, div_eq_iff_eq_mul, Circle.exp_sub] using
    (full_turn_eq_one_iff b)

end LeanHEP.Topics.StrongCP.Extensions.T001_186.TranslationPhase

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.ShiftedModes

noncomputable section

open Complex

def mode (k a : ℝ) : ℂ := Complex.exp (I * (k : ℂ) * (a : ℂ))

def shiftedMomentum (b : ℝ) (f : ℝ → ℂ) (a : ℝ) : ℂ :=
  -I * deriv f a - (b : ℂ) * f a

def hamiltonian (b : ℝ) (f : ℝ → ℂ) (a : ℝ) : ℂ :=
  shiftedMomentum b (shiftedMomentum b f) a / 2

theorem mode_hasDerivAt (k a : ℝ) :
    HasDerivAt (mode k) (mode k a * (I * k)) a := by
  change HasDerivAt (fun x : ℝ => Complex.exp (I * (k : ℂ) * (x : ℂ))) _ _
  simpa [mode] using!
    (((hasDerivAt_id (a : ℂ)).const_mul (I * (k : ℂ))).cexp).comp_ofReal

theorem shiftedMomentum_mode_mul (b k : ℝ) (c : ℂ) (a : ℝ) :
    shiftedMomentum b (fun x => c * mode k x) a = ((k : ℂ) - b) * (c * mode k a) := by
  rw [shiftedMomentum, ((mode_hasDerivAt k a).const_mul c).deriv]
  linear_combination -(k : ℂ) * c * mode k a * Complex.I_mul_I

theorem shiftedMomentum_mode (b k : ℝ) :
    shiftedMomentum b (mode k) = fun a => ((k : ℂ) - b) * mode k a := by
  funext a
  simpa only [one_mul] using shiftedMomentum_mode_mul b k 1 a

theorem hamiltonian_mode (b k a : ℝ) :
    hamiltonian b (mode k) a = (((k : ℂ) - b) ^ 2 / 2) * mode k a := by
  rw [hamiltonian, shiftedMomentum_mode, shiftedMomentum_mode_mul]
  ring

theorem mode_add (k a d : ℝ) :
    mode k (a + d) = mode k d * mode k a := by
  simp only [mode, Complex.ofReal_add, mul_add, Complex.exp_add]
  exact mul_comm _ _

theorem mode_twist_iff (k φ : ℝ) :
    (∀ a, mode k (a + 2 * Real.pi) = Complex.exp (I * (φ : ℂ)) * mode k a) ↔
      ∃ n : ℤ, k = (n : ℝ) + φ / (2 * Real.pi) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hphase : mode k (2 * Real.pi) = Complex.exp (I * (φ : ℂ)) := by
      simpa [mode] using h 0
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hphase
    have hi := congrArg Complex.im hn
    simp [Complex.mul_im, Complex.mul_re] at hi
    refine ⟨n, ?_⟩
    field_simp
    nlinarith [hi]
  · rintro ⟨n, hk⟩ a
    rw [mode_add]
    congr 1
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨n, ?_⟩
    have hreal : k * (2 * Real.pi) = φ + n * (2 * Real.pi) := by
      rw [hk, add_mul, div_mul_cancel₀ _ hπ, add_comm]
    calc
      I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = I * ((k * (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast
        ring
      _ = I * (φ : ℂ) + n * (2 * Real.pi * I) := by
        rw [hreal]
        push_cast
        ring

end

end LeanHEP.Topics.StrongCP.Extensions.T001_186.ShiftedModes

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.DiagonalEnergy

noncomputable abbrev State := lp (fun _ : ℤ => ℂ) 2

/-- Domain and eigenvalue equation of a diagonal operator on square-summable sequences. -/
def IsDiagonalEigenvalue (d : ℤ → ℂ) (z : ℂ) : Prop :=
  ∃ v : State, v ≠ 0 ∧ Memℓp (fun n => d n * v n) 2 ∧ ∀ n, d n * v n = z * v n

theorem isDiagonalEigenvalue_iff (d : ℤ → ℂ) (z : ℂ) :
    IsDiagonalEigenvalue d z ↔ ∃ n, d n = z := by
  constructor
  · rintro ⟨v, hv, _, h⟩
    classical
    by_contra! hne
    apply hv
    ext n
    exact (mul_eq_zero.mp (by
      rw [sub_mul, h n, sub_self] : (d n - z) * v n = 0)).resolve_left
      (sub_ne_zero.mpr (hne n))
  · rintro ⟨k, rfl⟩
    let v : State := lp.single 2 k 1
    have hk : v k = 1 := lp.single_apply_self _ _ _
    have h : ∀ n, d n * v n = d k * v n := by
      intro n
      by_cases hn : n = k
      · subst n
        rfl
      · have hz : v n = 0 := lp.single_apply_ne _ _ _ hn
        simp [hz]
    refine ⟨v, ?_, ?_, h⟩
    · intro he
      simp [he] at hk
    · have heq : (fun n => d n * v n) = ⇑(d k • v) := funext h
      rw [heq]
      exact (d k • v).property

theorem quadratic_pointSpectrum (c : ℝ) :
    {z | IsDiagonalEigenvalue (fun n => ((((n : ℝ) + c)^2 / 2 : ℝ) : ℂ)) z} =
      Set.range (fun n : ℤ => ((((n : ℝ) + c)^2 / 2 : ℝ) : ℂ)) :=
  Set.ext fun z => isDiagonalEigenvalue_iff _ z

end LeanHEP.Topics.StrongCP.Extensions.T001_186.DiagonalEnergy

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.OrbitRestriction

variable {G X Y A : Type*} [Group G] [MulAction G X] [MulAction G Y] [Group A]
variable {b : Y} {s : Y → G} {c c' c'' : G → X → Y → A}

/-- A change of trivialization intertwining two multipliers. -/
def Rephasing (c c' : G → X → Y → A) (a : X → Y → A) : Prop :=
  ∀ g x y, c g x y * a x y = a (g • x) (g • y) * c' g x y

def Cohomologous (c c' : G → X → Y → A) : Prop := ∃ a, Rephasing c c' a

def SliceCohomologous (b : Y) (d d' : MulAction.stabilizer G b → X → A) : Prop :=
  ∃ a : X → A, ∀ h x, d h x * a x = a ((h : G) • x) * d' h x

/-- Transport along the section from the base slice to the given point. -/
def sectionCochain (b : Y) (s : Y → G) (c : G → X → Y → A) (x : X) (y : Y) : A :=
  c (s y) ((s y)⁻¹ • x) b

theorem sectionCochain_rephases (hc : IsCocycle c) (hs : ∀ y, s y • b = y) :
    Rephasing c (extendCocycle hs (restrictCocycle b c)) (sectionCochain b s c) := by
  intro g x y
  simpa [sectionCochain, extendCocycle, restrictCocycle, stabilizerStep, step, mul_smul] using
    transport_identity hc hs g y ((s y)⁻¹ • x)

theorem Cohomologous.symm (h : Cohomologous c c') : Cohomologous c' c := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun x y => (a x y)⁻¹, fun g x y => ?_⟩
  calc
    _ = ((a (g • x) (g • y))⁻¹ * (a (g • x) (g • y) * c' g x y)) * (a x y)⁻¹ := by simp
    _ = _ := by rw [← ha]; simp [mul_assoc]

theorem Cohomologous.trans (h : Cohomologous c c') (h' : Cohomologous c' c'') :
    Cohomologous c c'' := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨a', ha'⟩ := h'
  refine ⟨fun x y => a x y * a' x y, fun g x y => ?_⟩
  dsimp only
  rw [← mul_assoc, ha, mul_assoc, ha', mul_assoc]

theorem Cohomologous.restrict (h : Cohomologous c c') (b : Y) :
    SliceCohomologous b (restrictCocycle b c) (restrictCocycle b c') := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun x => a x b, fun k x => ?_⟩
  have hk : (k : G) • b = b := k.property
  simpa only [restrictCocycle, hk] using ha k x b

theorem SliceCohomologous.extend {d d' : MulAction.stabilizer G b → X → A}
    (h : SliceCohomologous b d d') (hs : ∀ y, s y • b = y) :
    Cohomologous (extendCocycle hs d) (extendCocycle hs d') := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun x y => a ((s y)⁻¹ • x), fun g x y => ?_⟩
  simpa [extendCocycle, stabilizerStep, step, mul_smul] using
    ha (stabilizerStep hs g y) ((s y)⁻¹ • x)

/-- Given a section carrying the base point to each point of the second factor, two cocycles
for the action on pairs are cohomologous exactly when their restrictions are. -/
theorem cohomologous_iff_restrict (hc : IsCocycle c) (hc' : IsCocycle c')
    (hs : ∀ y, s y • b = y) :
    Cohomologous c c' ↔ SliceCohomologous b (restrictCocycle b c) (restrictCocycle b c') := by
  refine ⟨fun h => h.restrict b, fun h => ?_⟩
  have h₁ : Cohomologous c (extendCocycle hs (restrictCocycle b c)) :=
    ⟨_, sectionCochain_rephases hc hs⟩
  have h₂ : Cohomologous c' (extendCocycle hs (restrictCocycle b c')) :=
    ⟨_, sectionCochain_rephases hc' hs⟩
  exact (h₁.trans (h.extend hs)).trans h₂.symm

/-- With a section normalized at the base point, restriction and extension induce inverse
maps on the nonabelian cocycle classes. -/
def cocycleClassEquiv (hs : ∀ y, s y • b = y) (hbase : s b = 1) :
    Quot (fun f g : {c : G → X → Y → A // IsCocycle c} => Cohomologous f.val g.val) ≃
      Quot (fun f g : {d : MulAction.stabilizer G b → X → A // IsSliceCocycle b d} =>
        SliceCohomologous b f.val g.val) where
  toFun := Quot.map (fun c => ⟨restrictCocycle b c.val, isSliceCocycle_restrict c.property b⟩)
    (fun _ _ h => h.restrict b)
  invFun := Quot.map (fun d => ⟨extendCocycle hs d.val, isCocycle_extend hs d.property⟩)
    (fun _ _ h => h.extend hs)
  left_inv := fun q => Quot.inductionOn q fun c => Quot.sound
    (Cohomologous.symm ⟨_, sectionCochain_rephases c.property hs⟩)
  right_inv := fun q => Quot.inductionOn q fun d => congrArg (Quot.mk _)
    (Subtype.ext (restrict_extendCocycle hs hbase d.val))

end LeanHEP.Topics.StrongCP.Extensions.T001_186.OrbitRestriction

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.CharacterSector

open ShiftedModes MeasureTheory

theorem coordinate_const (a : ℝ) :
    coordinate (ContinuousMap.const _ a) = a := by
  change (∫ _x in (0 : ℝ)..1, a) = a
  simp

/-- On potentials alone a real character fixes the state everywhere from its value at zero. -/
theorem coordinate_sector (k : ℝ) (f : ℝ → ℂ) :
    (∀ a d, f (a + d) = mode k d * f a) ↔ ∀ a, f a = f 0 * mode k a := by
  constructor
  · intro h a
    simpa [mul_comm] using h 0 a
  · intro h a d
    calc f (a + d) = f 0 * mode k (a + d) := h _
         _ = mode k d * f a := by rw [mode_add, h a]; ring

/-- Gauge-fixed norm on the one-point quotient is the modulus of the coefficient. -/
def scalarOperator (k b : ℝ) : ℂ →L[ℂ] ℂ :=
  algebraMap ℂ (ℂ →L[ℂ] ℂ) ((((k-b)^2 / 2 : ℝ) : ℂ))

theorem scalar_spectrum (k b : ℝ) :
    spectrum ℂ (scalarOperator k b) = {(((k-b)^2 / 2 : ℝ) : ℂ)} := by
  apply spectrum.scalar_eq

theorem scalar_action (k b : ℝ) {f : ℝ → ℂ}
    (hf : ∀ a d, f (a+d) = mode k d * f a) (a : ℝ) :
    hamiltonian b f a = scalarOperator k b (f 0) * mode k a := by
  let c := f 0
  have he : f = fun x => c * mode k x := funext ((coordinate_sector k f).mp hf)
  have hp : shiftedMomentum b f = fun x => (((k : ℂ) - b) * c) * mode k x := by
    funext x
    conv_lhs => rw [he, shiftedMomentum_mode_mul]
    ring
  rw [hamiltonian, hp, shiftedMomentum_mode_mul]
  change _ = ((((k-b)^2 / 2 : ℝ) : ℂ) * c) * mode k a
  push_cast
  ring

/-- The same representative with Lebesgue measure on the full real coordinate. -/
theorem cover_memLp_iff (k : ℝ) (c : ℂ) :
    MemLp (fun a => c * mode k a) 2 (volume : Measure ℝ) ↔ c = 0 := by
  have hn (a : ℝ) : ‖c * mode k a‖ = ‖c‖ := by
    simp [mode, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hc : Continuous (fun a => c * mode k a) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun a => (mode_hasDerivAt k a).continuousAt)
  rw [memLp_congr_norm hc.aestronglyMeasurable (g := fun _ : ℝ => c)
    aestronglyMeasurable_const (Filter.Eventually.of_forall hn), memLp_const_iff (by norm_num) (by norm_num)]
  simp

/-- A section of a character sector on pairs reconstructed from the slice a=0. -/
def lift (k : ℝ) (u : Circle → ℂ) (a : ℝ) (t : Circle) : ℂ :=
  mode k a * u (t * Circle.exp a)

theorem pair_sector (k : ℝ) (F : ℝ → Circle → ℂ) :
    (∀ a t d, F (a+d) (t * Circle.exp (-d)) = mode k d * F a t) ↔
      F = lift k (F 0) := by
  constructor
  · intro h
    funext a t
    simpa [lift, mul_assoc] using h 0 (t * Circle.exp a) a
  · intro h a t d
    have hu : t * Circle.exp (-d) * Circle.exp (a+d) = t * Circle.exp a := by
      simp [Circle.exp_add, mul_assoc, mul_comm, mul_left_comm]
    calc F (a+d) (t * Circle.exp (-d)) = lift k (F 0) (a+d) (t * Circle.exp (-d)) :=
           congrFun (congrFun h _) _
         _ = mode k d * lift k (F 0) a t := by rw [lift, lift, hu, mode_add, mul_assoc]
         _ = mode k d * F a t := by rw [← h]

theorem lift_restrict (k : ℝ) (u : Circle → ℂ) : lift k u 0 = u := by
  funext t
  simp [lift, mode]

/-- A representative of the invariant angle q has a free coordinate a and
transition phase q exp(−ia). The common character cancels from the mixed density. -/
theorem slice_pairing (k a : ℝ) (q : Circle) (u v : Circle → ℂ) :
    star (lift k u a (q * Circle.exp (-a))) * lift k v a (q * Circle.exp (-a)) =
      star (u q) * v q := by
  have hn : ‖mode k a‖ = 1 := by simp [mode, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  simp only [lift, Circle.exp_neg, inv_mul_cancel_right, star_mul']
  rw [mul_mul_mul_comm]
  change ((starRingEnd ℂ) (mode k a) * mode k a) * _ = _
  simp [Complex.conj_mul', hn]

/-- Rephasing by exp(−iba) takes sector k into sector k−b on pairs. -/
theorem rephase_lift (k b : ℝ) (u : Circle → ℂ) (a : ℝ) (t : Circle) :
    mode (-b) a * lift k u a t = lift (k-b) u a t := by
  simp only [lift, mode, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The integer Fourier character of the invariant angle in the sector k. -/
theorem lift_monomial (k : ℝ) (n : ℤ) (a : ℝ) (t : Circle) :
    lift k (fun z => (z : ℂ)^n) a t = (t : ℂ)^n * mode ((n : ℝ) + k) a := by
  simp only [lift, Circle.coe_mul, mul_zpow, Circle.coe_exp, mode, ← Complex.exp_intCast_mul]
  push_cast
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

theorem lift_translate (k : ℝ) (u : Circle → ℂ) (a : ℝ) (t : Circle) (d : ℝ) :
    lift k u (a+d) (t * Circle.exp (-d)) = mode k d * lift k u a t :=
  ((pair_sector k _).mpr (by rw [lift_restrict])) a t d

theorem mode_eq_phase (k d : ℝ) : mode k d = (TranslationPhase.phase k d : ℂ) := by
  simp only [mode, TranslationPhase.phase, Circle.coe_exp, Complex.ofReal_mul]
  congr 1
  ring

/-- At nonzero amplitude, strict invariance in the rephased basis selects k=b.
The changes in a and in the transition phase are made simultaneously. -/
theorem strict_rephased_iff (k b : ℝ) {u : Circle → ℂ} (hu : ∃ t, u t ≠ 0) :
    (∀ a t d, lift (k-b) u (a+d) (t * Circle.exp (-d)) = lift (k-b) u a t) ↔ k = b := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := hu
    have hc (d : ℝ) : TranslationPhase.phase (k-b) d = 1 := by
      have hh := h 0 t d
      rw [lift_translate, lift_restrict] at hh
      have hm := (mul_eq_right₀ ht).mp hh
      exact Subtype.ext ((mode_eq_phase (k-b) d).symm.trans hm)
    apply sub_eq_zero.mp
    exact (TranslationPhase.invariant_under_all_translations_iff _).mp
      (fun a d => by rw [hc, hc])
  · rintro rfl a t d
    rw [lift_translate, sub_self]
    simp [mode]

/-- Along a simultaneous change of potential and transition phase the orbit derivative
of the primed state has slope i(k−b) times the state. -/
theorem derivative_along_rephased_orbit (k b a : ℝ) (t : Circle) (u : Circle → ℂ) :
    HasDerivAt (fun d => lift (k-b) u (a+d) (t * Circle.exp (-d)))
      ((Complex.I * ((k-b : ℝ) : ℂ)) * lift (k-b) u a t) 0 := by
  simp_rw [lift_translate]
  simpa [mode] using (mode_hasDerivAt (k-b) 0).mul_const (lift (k-b) u a t)

/-- At fixed transition phase the derivative in a sees both Fourier indices. -/
theorem pair_mode_energy (k b : ℝ) (n : ℤ) (t : Circle) (a : ℝ) :
    hamiltonian b (fun x => lift k (fun z => (z : ℂ)^n) x t) a =
      (((((n : ℝ) + k - b)^2 / 2 : ℝ) : ℂ)) * lift k (fun z => (z : ℂ)^n) a t := by
  simp_rw [lift_monomial]
  let q := (n : ℝ) + k
  let c := (t : ℂ)^n
  have hp : shiftedMomentum b (fun x => c * mode q x) =
      fun x => (((q : ℂ)-b)*c) * mode q x := by
    funext x
    rw [shiftedMomentum_mode_mul, mul_assoc]
  change shiftedMomentum b (shiftedMomentum b (fun x => c * mode q x)) a / 2 = _
  rw [hp, shiftedMomentum_mode_mul]
  dsimp only [q, c]
  push_cast
  ring

end LeanHEP.Topics.StrongCP.Extensions.T001_186.CharacterSector

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.DiagonalEnergy

open Filter Topology

/-- The maximal graph of the diagonal multiplier shifted by a complex scalar. -/
def ShiftedGraph (d : ℤ → ℂ) (z : ℂ) (v w : State) : Prop :=
  ∀ n, (d n - z) * v n = w n

theorem shiftedGraph_domain (d : ℤ → ℂ) (z : ℂ) (v : State) :
    (∃ w, ShiftedGraph d z v w) ↔ Memℓp (fun n => d n * v n) 2 := by
  constructor
  · rintro ⟨w, hw⟩
    have e : (fun n => d n * v n) = ⇑(w + z • v) := by
      funext n
      change d n * v n = w n + z * v n
      rw [← hw n]
      ring
    rw [e]
    exact (w + z • v).property
  · intro h
    let u : State := ⟨_, h⟩
    exact ⟨u - z • v, fun n => sub_mul _ _ _⟩

/-- A resolvent is an everywhere-defined bounded linear inverse of the shifted graph. -/
def InDiagonalResolvent (d : ℤ → ℂ) (z : ℂ) : Prop :=
  ∃ R : State →L[ℂ] State, ∀ v w, ShiftedGraph d z v w ↔ R w = v

theorem not_inDiagonalResolvent_at_value (d : ℤ → ℂ) (k : ℤ) :
    ¬ InDiagonalResolvent d (d k) := by
  rintro ⟨R, hR⟩
  let w : State := lp.single 2 k 1
  have hw : w k = 1 := lp.single_apply_self _ _ _
  have h := (hR (R w) w).mpr rfl k
  simp [hw] at h

/-- If d n ≠ z at every index, uniformly bounded reciprocal coefficients give the inverse
on all of ℓ². -/
theorem inDiagonalResolvent_of_bdd (d : ℤ → ℂ) (z : ℂ) (hne : ∀ n, d n ≠ z)
    (hb : BddAbove (Set.range fun n => ‖(d n - z)⁻¹‖)) : InDiagonalResolvent d z := by
  obtain ⟨K, hK⟩ := hb
  have hbound (n : ℤ) : ‖(d n - z)⁻¹‖ ≤ K := hK ⟨n, rfl⟩
  let T (n : ℤ) : ℂ →L[ℂ] ℂ := (d n - z)⁻¹ • ContinuousLinearMap.id ℂ ℂ
  have hT (n : ℤ) : ‖T n‖ ≤ K := by simpa [T, norm_smul] using hbound n
  let R : State →L[ℂ] State := lp.mapCLM 2 T ((norm_nonneg _).trans (hbound 0)) hT
  have hR (w : State) (n : ℤ) : (R w) n = (d n - z)⁻¹ * w n := rfl
  refine ⟨R, fun v w => ?_⟩
  constructor
  · intro h
    apply lp.ext
    funext n
    change (R w) n = v n
    rw [hR, ← h n, inv_mul_cancel_left₀ (sub_ne_zero.mpr (hne n))]
  · rintro rfl n
    rw [hR, mul_inv_cancel_left₀ (sub_ne_zero.mpr (hne n))]

def quadraticValue (c : ℝ) (n : ℤ) : ℂ := (((n : ℝ) + c)^2 / 2 : ℝ)

/-- Only finitely many shifted integer momenta can contribute a reciprocal norm above one. -/
theorem quadratic_reciprocals_bdd (c : ℝ) (z : ℂ) :
    BddAbove (Set.range fun n => ‖(quadraticValue c n - z)⁻¹‖) := by
  apply IsBoundedUnder.bddAbove_range_of_cofinite
  refine ⟨1, ?_⟩
  have he : IsClosedEmbedding (fun n : ℤ => (n : ℝ) + c) :=
    (Homeomorph.addRight c).isClosedEmbedding.comp Int.isClosedEmbedding_coe_real
  have hescape := tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding he
  change ∀ᶠ n : ℤ in cofinite, ‖(quadraticValue c n - z)⁻¹‖ ≤ 1
  filter_upwards [tendsto_atTop.mp hescape (|z.re| + 3)] with n hn
  change |z.re| + 3 ≤ |(n : ℝ) + c| at hn
  rw [norm_inv]
  apply inv_le_one_of_one_le₀
  apply le_trans _ (Complex.re_le_norm _)
  change 1 ≤ ((n : ℝ) + c)^2 / 2 - z.re
  nlinarith [sq_abs ((n : ℝ) + c), sq_nonneg (|(n : ℝ) + c| - 1), le_abs_self z.re]

/-- The complex spectrum of the maximal quadratic diagonal graph consists of its mode values. -/
theorem quadratic_spectrum (c : ℝ) :
    {z | ¬ InDiagonalResolvent (quadraticValue c) z} = Set.range (quadraticValue c) := by
  ext z
  constructor
  · intro hz
    by_contra h
    exact hz (inDiagonalResolvent_of_bdd _ z (fun n e => h ⟨n, e⟩)
      (quadratic_reciprocals_bdd c z))
  · rintro ⟨k, rfl⟩
    exact not_inDiagonalResolvent_at_value _ k

end LeanHEP.Topics.StrongCP.Extensions.T001_186.DiagonalEnergy

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.DiagonalEnergy

/-- A unitary change of coordinates transports the bounded inverse of the maximal shifted graph. -/
theorem unitary_resolvent_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] State) (G : E → E → Prop) (d : ℤ → ℂ)
    (hG : ∀ x y, G x y ↔ ∀ n, (U y) n = d n * (U x) n) (z : ℂ) :
    (∃ R : E →L[ℂ] E, ∀ x y, G x y ↔ R (y - z • x) = x) ↔ InDiagonalResolvent d z := by
  have shift (x t : E) : G x (t + z • x) ↔ ShiftedGraph d z (U x) (U t) := by
    rw [hG, map_add, map_smul]
    change (∀ n, (U t) n + z * (U x) n = d n * (U x) n) ↔
      ∀ n, (d n - z) * (U x) n = (U t) n
    simp_rw [sub_mul, sub_eq_iff_eq_add]
    exact forall_congr' fun n => eq_comm
  constructor
  · rintro ⟨R, hR⟩
    let V := U.toContinuousLinearEquiv
    refine ⟨(V.toContinuousLinearMap.comp R).comp V.symm.toContinuousLinearMap, fun v w => ?_⟩
    have h := (shift (U.symm v) (U.symm w)).symm.trans (hR _ _)
    change ShiftedGraph d z v w ↔ U (R (U.symm w)) = v
    have h' : ShiftedGraph d z v w ↔ R (U.symm w) = U.symm v := by
      simpa only [U.apply_symm_apply, add_sub_cancel_right] using h
    exact h'.trans ⟨fun e => by rw [e, U.apply_symm_apply],
      fun e => by rw [← e, U.symm_apply_apply]⟩
  · rintro ⟨R, hR⟩
    let V := U.toContinuousLinearEquiv
    refine ⟨(V.symm.toContinuousLinearMap.comp R).comp V.toContinuousLinearMap, fun x y => ?_⟩
    have h := (shift x (y - z • x)).trans (hR _ _)
    change G x y ↔ U.symm (R (U (y - z • x))) = x
    simpa only [sub_add_cancel, U.symm_apply_eq] using h

end LeanHEP.Topics.StrongCP.Extensions.T001_186.DiagonalEnergy

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.CircleRealization

open MeasureTheory
open scoped ENNReal InnerProductSpace

abbrev period : ℝ := 2 * Real.pi
local instance period_pos : Fact (0 < period) := ⟨by unfold period; positivity⟩

abbrev CircleState := Lp ℂ 2 (AddCircle.haarAddCircle (T := period))

/-- Fourier analysis for the probability Haar measure on the circle. -/
abbrev fourierUnitary : CircleState ≃ₗᵢ[ℂ] DiagonalEnergy.State :=
  (fourierBasis (T := period)).repr

def energy (c : ℝ) (n : ℤ) : ℂ := ((((n : ℝ) + c)^2 / 2 : ℝ) : ℂ)

/-- The maximal Fourier multiplier, specified by its graph in the Hilbert space. -/
def Graph (c : ℝ) (f g : CircleState) : Prop :=
  ∀ n, fourierUnitary g n = energy c n * fourierUnitary f n

theorem graph_unique {c : ℝ} {f g h : CircleState}
    (hg : Graph c f g) (hh : Graph c f h) : g = h := by
  apply fourierUnitary.injective
  ext n
  exact (hg n).trans (hh n).symm

theorem domain_iff (c : ℝ) (f : CircleState) :
    (∃ g, Graph c f g) ↔ Memℓp (fun n => energy c n * fourierUnitary f n) 2 := by
  constructor
  · rintro ⟨g, hg⟩
    rw [← funext hg]
    exact (fourierUnitary g).property
  · intro hm
    let w : DiagonalEnergy.State := ⟨_, hm⟩
    refine ⟨fourierUnitary.symm w, ?_⟩
    intro n
    rw [fourierUnitary.apply_symm_apply]

theorem eigenvalue_iff (c : ℝ) (z : ℂ) :
    (∃ f : CircleState, f ≠ 0 ∧ Graph c f (z • f)) ↔ ∃ n, energy c n = z := by
  rw [← DiagonalEnergy.isDiagonalEigenvalue_iff]
  constructor
  · rintro ⟨f, hf, he⟩
    refine ⟨fourierUnitary f, ?_, (domain_iff c f).mp ⟨_, he⟩, ?_⟩
    · exact fun hz => hf (fourierUnitary.injective (hz.trans fourierUnitary.map_zero.symm))
    · intro n
      simpa only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using (he n).symm
  · rintro ⟨v, hv, _, he⟩
    refine ⟨fourierUnitary.symm v, ?_, ?_⟩
    · exact fun hz => hv (fourierUnitary.symm.injective (hz.trans fourierUnitary.symm.map_zero.symm))
    · intro n
      rw [map_smul, fourierUnitary.apply_symm_apply]
      exact (he n).symm

theorem pointSpectrum (c : ℝ) :
    {z | ∃ f : CircleState, f ≠ 0 ∧ Graph c f (z • f)} = Set.range (energy c) :=
  Set.ext (eigenvalue_iff c)

abbrev basis := fourierBasis (T := period)

theorem graph_self_adjoint (c : ℝ) (x y : CircleState) :
    (∀ u v : CircleState, Graph c u v → ⟪u, y⟫_ℂ = ⟪v, x⟫_ℂ) ↔ Graph c x y := by
  simpa only [Graph, fourierUnitary, HilbertBasis.repr_apply_apply, energy,
    BlochBoundary.Extensions.Diagonal, basis] using
    BlochBoundary.Extensions.diagonal_adjoint basis (fun n => ((n : ℝ) + c)^2 / 2) x y

theorem graph_basis (c : ℝ) (k : ℤ) : Graph c (basis k) (energy c k • basis k) := by
  intro n
  change basis.repr (energy c k • basis k) n = energy c n * basis.repr (basis k) n
  rw [map_smul, basis.repr_self]
  by_cases hn : n = k
  · subst n
    rfl
  · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_ne _ _ _ hn, mul_zero]

/-- Equality in the almost-everywhere sense identifies the chosen continuous representative. -/
theorem basis_ae (n : ℤ) :
    (basis n : AddCircle period → ℂ) =ᵐ[AddCircle.haarAddCircle] fourier n :=
  by
    rw [show basis n = fourierLp 2 n from congrFun coe_fourierBasis n]
    exact coeFn_fourierLp 2 n

theorem fourier_on_lift (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle period) = ShiftedModes.mode n x := by
  rw [fourier_coe_apply, ShiftedModes.mode]
  congr 1
  unfold period
  push_cast
  field_simp [Real.pi_ne_zero]

/-- On the real cover, multiplication by the twist takes the Fourier basis to shifted modes. -/
theorem twisted_fourier_on_lift (l : ℝ) (n : ℤ) (x : ℝ) :
    ShiftedModes.mode l x * fourier n (x : AddCircle period) =
      ShiftedModes.mode (n + l) x := by
  rw [fourier_on_lift]
  simp only [ShiftedModes.mode, Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

theorem twisted_basis_energy (b l : ℝ) (n : ℤ) (x : ℝ) :
    ShiftedModes.hamiltonian b
      (fun a => ShiftedModes.mode l a * fourier n (a : AddCircle period)) x =
      energy (l - b) n * ShiftedModes.mode (n + l) x := by
  simp only [twisted_fourier_on_lift, ShiftedModes.hamiltonian_mode, energy]
  push_cast
  ring

end LeanHEP.Topics.StrongCP.Extensions.T001_186.CircleRealization

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.IntervalRealization

open Real MeasureTheory Set
open LeanHEP.Topics.StrongCP.BlochBoundary
open LeanHEP.Topics.StrongCP.BlochBoundary.Extensions
open LeanHEP.Topics.StrongCP.BlochBoundary.RephasedHilbert

abbrev length : ℝ := 2 * π
theorem length_pos : 0 < length := by unfold length; positivity

/-- This coordinate increases by one turn across the interval. -/
def turns : C(ℝ, ℝ) := ⟨fun x => x / length, continuous_id.div_const _⟩

/-- The nonmagnetic basis after removing b has boundary angle 2π(k−b).
The inverse unitary multiplies the original state by exp(−ibx). -/
def toCoefficients (k b : ℝ) : IntervalL2 length ≃ₗᵢ[ℂ] DiagonalEnergy.State :=
  (phaseUnitary length turns (-length*b)).symm.trans
    (intervalBasis length_pos (length*k + -length*b)).repr

/-- Twice the output belongs to the magnetic graph of the squared momentum. -/
def Graph (k b : ℝ) (x y : IntervalL2 length) : Prop :=
  magneticGraph length turns 0 (-length*b) (length*k) (x, (2 : ℂ) • y)

theorem graph_domain (k b : ℝ) (x : IntervalL2 length) :
    (∃ y, Graph k b x y) ↔ SobolevAndFloquet.InH2Bloch length_pos
      (length*k + -length*b) ((phaseUnitary length turns (-length*b)).symm x) := by
  rw [← magneticGraph_domain length_pos turns 0 (-length*b) (length*k)]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,hy⟩
  · rintro ⟨y,hy⟩
    refine ⟨(2⁻¹ : ℂ) • y, ?_⟩
    simpa [Graph, smul_smul] using hy

theorem graph_coefficients (k b : ℝ) (x y : IntervalL2 length) :
    Graph k b x y ↔ ∀ n : ℤ, toCoefficients k b y n =
      ((((n : ℝ) + (k-b))^2 / 2 : ℝ) : ℂ) * toCoefficients k b x n := by
  let a := -length*b
  let U := phaseUnitary length turns a
  let s := length*k + a
  let B := intervalBasis length_pos s
  have hp (f : IntervalL2 length) : potential length 0 f = 0 := by
    apply Lp.ext
    filter_upwards [potential_ae length 0 f, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioc 0 length))]
      with t ht hz
    rw [ht, hz]
    change (0 : ℂ) * f t = 0
    exact zero_mul _
  have hG : Graph k b x y ↔ weak (twist s) (U.symm x, (2 : ℂ) • U.symm y) := by
    have h := magneticGraph_phase_iff length turns 0 a (length*k) (U.symm x)
      (U.symm ((2 : ℂ) • y))
    simpa only [Graph, U, LinearIsometryEquiv.apply_symm_apply, hp, sub_zero, map_smul] using h
  rw [hG, weak_twist_iff length_pos s]
  have hfreq (n : ℤ) : frequency length s n = (n : ℝ) + (k-b) := by
    change (2*π*n + (length*k + -length*b)) / length = _
    field_simp [length_pos.ne']
    ring
  change (∀ n, inner ℂ (B n) ((2 : ℂ) • U.symm y) =
      (energy length s n : ℂ) * inner ℂ (B n) (U.symm x)) ↔ _
  have hcoeff (f : IntervalL2 length) (n : ℤ) :
      toCoefficients k b f n = inner ℂ (B n) (U.symm f) := B.repr_apply_apply _ _
  simp only [inner_smul_right, energy, hfreq, hcoeff, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_pow]
  constructor <;> intro h n
  · linear_combination (h n) / 2
  · linear_combination 2 * h n

/-- On C² representatives with a common twist for value and derivative, the weak graph
has exactly the image prescribed by the shifted differential expression. -/
theorem graph_smooth_iff (k b : ℝ) {f : ℝ → ℂ}
    (hf : T001_174.smoothDomain length (length*k) f) (x y : IntervalL2 length)
    (hx : x =ᵐ[volume.restrict (Ioc 0 length)] f) :
    Graph k b x y ↔ y =ᵐ[volume.restrict (Ioc 0 length)] ShiftedModes.hamiltonian b f := by
  have ht : ContDiff ℝ 2 (turns : ℝ → ℝ) := contDiff_id.div_const _
  have hT (t : ℝ) : turns (t+length) = turns t + 1 := by
    change (t+length)/length = t/length+1
    rw [add_div, div_self length_pos.ne']
  have hD (t : ℝ) : deriv (turns : ℝ → ℝ) t = 1 / length :=
    ((hasDerivAt_id t).div_const length).deriv
  have hm (v : ℝ → ℂ) :
      T001_174.momentum (-length*b) turns v = ShiftedModes.shiftedMomentum b v := by
    funext t
    simp only [T001_174.momentum, ShiftedModes.shiftedMomentum, hD]
    push_cast
    field_simp [length_pos.ne']
    ring
  have h := T001_174.magneticGraph_smoothDomain_iff length_pos turns 0 (-length*b)
    (length*k) ht hT hf (x, (2 : ℂ) • y) hx
  rw [Graph, h]
  have image (t : ℝ) : T001_174.hamiltonian (-length*b) turns (fun _ => 0) f t =
      2 * ShiftedModes.hamiltonian b f t := by
    simp only [T001_174.hamiltonian, hm, zero_mul, add_zero, ShiftedModes.hamiltonian]
    ring
  have h2 := Lp.coeFn_smul (2 : ℂ) y
  constructor <;> intro hy <;> filter_upwards [hy, h2] with t ht' h2'
  · change ((2 : ℂ) • y) t = 2 * y t at h2'
    change ((2 : ℂ) • y) t = T001_174.hamiltonian (-length*b) turns (fun _ => 0) f t at ht'
    rw [h2', image] at ht'
    exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) ht'
  · change ((2 : ℂ) • y) t = 2 * y t at h2'
    change ((2 : ℂ) • y) t = T001_174.hamiltonian (-length*b) turns (fun _ => 0) f t
    rw [h2', ht', image]

end LeanHEP.Topics.StrongCP.Extensions.T001_186.IntervalRealization

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.LineRealization

open MeasureTheory Set Filter
open scoped FourierTransform ENNReal

abbrev State := Lp ℂ 2 (volume : Measure ℝ)

/-- The Plancherel convention uses cycles per unit length, with momentum (2πξ). -/
def energy (b ξ : ℝ) : ℝ := (2 * Real.pi * ξ - b)^2 / 2

def symbol (b ξ : ℝ) : ℂ := (energy b ξ : ℂ)

theorem symbol_continuous (b : ℝ) : Continuous (symbol b) := by
  unfold symbol energy
  fun_prop

/-- The maximal graph of multiplication on Lebesgue (L²). -/
def MulGraph (m : ℝ → ℂ) (u v : State) : Prop :=
  ∀ᵐ ξ ∂volume, v ξ = m ξ * u ξ

theorem maximalDomain (m : ℝ → ℂ) (u : State) :
    (∃ v, MulGraph m u v) ↔ MemLp (fun ξ => m ξ * u ξ) 2 volume := by
  constructor
  · rintro ⟨v, h⟩
    exact (memLp_congr_ae h).mp (Lp.memLp v)
  · intro h
    exact ⟨h.toLp _, h.coeFn_toLp⟩

/-- The position-space graph transported by the unitary Fourier transform. -/
def Graph (b : ℝ) (u v : State) : Prop := MulGraph (symbol b) (𝓕 u) (𝓕 v)

theorem symbol_ae_ne (b : ℝ) (z : ℂ) : ∀ᵐ ξ ∂volume, symbol b ξ ≠ z := by
  by_cases h : ∃ ξ, symbol b ξ = z
  · obtain ⟨t, rfl⟩ := h
    let a := 2 * Real.pi
    have ha : a ≠ 0 := by dsimp [a]; positivity
    filter_upwards [volume.ae_ne t, volume.ae_ne (2*b/a-t)] with ξ h₁ h₂ h
    have he := Complex.ofReal_injective h
    change (a * ξ - b)^2 / 2 = (a * t - b)^2 / 2 at he
    have hprod : (a * ξ - a * t) * (a * ξ + a * t - 2*b) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with hp | hp
    · exact h₁ ((mul_left_cancel₀ ha) (sub_eq_zero.mp hp))
    · apply h₂
      apply (eq_sub_iff_add_eq.mpr ((eq_div_iff ha).mpr ?_))
      linarith
  · exact .of_forall fun ξ he => h ⟨ξ, he⟩

theorem mulGraph_eigenvector_zero {b : ℝ} {z : ℂ} {u : State}
    (h : MulGraph (symbol b) u (z • u)) : u = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [h, Lp.coeFn_smul z u, symbol_ae_ne b z] with ξ he hs hne
  change (z • u) ξ = z * u ξ at hs
  have hp : (symbol b ξ - z) * u ξ = 0 := by rw [sub_mul, ← he, hs, sub_self]
  exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)

theorem eigenvector_zero {b : ℝ} {z : ℂ} {u : State} (h : Graph b u (z • u)) :
    u = 0 := by
  change MulGraph (symbol b) (𝓕 u) (𝓕 (z • u)) at h
  rw [FourierTransform.fourier_smul] at h
  simpa using congrArg (fun v : State => 𝓕⁻ v) (mulGraph_eigenvector_zero h)

theorem range_symbol (b : ℝ) :
    range (symbol b) = Complex.ofReal '' Ici 0 := by
  ext z
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨energy b ξ, by change 0 ≤ (2 * Real.pi * ξ - b)^2 / 2; positivity, rfl⟩
  · rintro ⟨E, hE, rfl⟩
    refine ⟨(b + Real.sqrt (2*E))/(2*Real.pi), ?_⟩
    apply Complex.ofReal_injective.eq_iff.mpr
    dsimp [energy]
    rw [mul_comm (2 * Real.pi), div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0), add_sub_cancel_left]
    rw [Real.sq_sqrt (by linarith [show 0 ≤ E from hE])]
    ring

/-- The inverse of the shifted graph is an everywhere-defined bounded linear map. -/
def HasResolvent (G : State → State → Prop) (z : ℂ) : Prop :=
  ∃ R : State →L[ℂ] State, ∀ u v, G u v ↔ R (v - z • u) = u

theorem resolvent_shift_iff (G : State → State → Prop) (z : ℂ) :
    HasResolvent G z ↔ ∃ R : State →L[ℂ] State, ∀ u v, G u (v + z • u) ↔ u = R v := by
  constructor <;> rintro ⟨R, hR⟩ <;> refine ⟨R, fun u v => ?_⟩
  · simpa only [add_sub_cancel_right, eq_comm] using hR u (v + z • u)
  · simpa only [sub_add_cancel, eq_comm] using hR u (v - z • u)

theorem mulGraph_shift (m : ℝ → ℂ) (z : ℂ) (u v : State) :
    MulGraph m u (v + z • u) ↔ MulGraph (fun ξ => m ξ - z) u v := by
  constructor <;> intro h
  · filter_upwards [h, Lp.coeFn_add v (z • u), Lp.coeFn_smul z u] with ξ h₁ h₂ h₃
    change (v + z • u) ξ = v ξ + (z • u) ξ at h₂
    change (z • u) ξ = z * u ξ at h₃
    linear_combination h₁ - h₂ - h₃
  · filter_upwards [h, Lp.coeFn_add v (z • u), Lp.coeFn_smul z u] with ξ h₁ h₂ h₃
    change (v + z • u) ξ = v ξ + (z • u) ξ at h₂
    change (z • u) ξ = z * u ξ at h₃
    linear_combination h₁ + h₂ + h₃

theorem resolvent_of_gap {m : ℝ → ℂ} (hm : Continuous m) (z : ℂ)
    {δ : ℝ} (hδ : 0 < δ) (hg : ∀ ξ, δ ≤ ‖m ξ - z‖) : HasResolvent (MulGraph m) z := by
  let d := fun ξ => m ξ - z
  have hn : ∀ ξ, d ξ ≠ 0 := fun ξ => norm_pos_iff.mp (hδ.trans_le (hg ξ))
  have hd : Continuous d := hm.sub continuous_const
  have hi : MemLp (fun ξ => (d ξ)⁻¹) ∞ volume :=
    memLp_top_of_bound (hd.inv₀ hn).aestronglyMeasurable δ⁻¹
      (.of_forall fun ξ => by rw [norm_inv]; exact inv_anti₀ hδ (hg ξ))
  let a := hi.toLp _
  let B := ContinuousLinearMap.mul ℂ ℂ
  let R : State →L[ℂ] State := B.holderL volume ∞ 2 2 a
  have hR (v : State) : ∀ᵐ ξ ∂volume, R v ξ = (d ξ)⁻¹ * v ξ := by
    filter_upwards [B.coeFn_holder (r := 2) a v, hi.coeFn_toLp] with ξ he ha
    change R v ξ = a ξ * v ξ at he
    exact he.trans (congrArg (· * v ξ) ha)
  apply (resolvent_shift_iff _ _).mpr
  refine ⟨R, fun u v => (mulGraph_shift _ _ _ _).trans ?_⟩
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [h, hR v] with ξ he hr
    rw [hr, he]
    change u ξ = (d ξ)⁻¹ * (d ξ * u ξ)
    rw [inv_mul_cancel_left₀ (hn ξ)]
  · rintro rfl
    filter_upwards [hR v] with ξ hr
    rw [hr]
    change v ξ = d ξ * ((d ξ)⁻¹ * v ξ)
    rw [mul_inv_cancel_left₀ (hn ξ)]

theorem smallResidual {m : ℝ → ℂ} (hm : Continuous m) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ u v : State, 0 < ‖u‖ ∧
      MulGraph (fun ξ => m ξ - m t) u v ∧ ‖v‖ ≤ ε * ‖u‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hm.continuousAt (x := t)) ε hε
  let s := Metric.ball t r
  have hs : MeasurableSet s := measurableSet_ball
  have hfin : volume s ≠ ∞ := measure_ball_lt_top.ne
  let u : State := indicatorConstLp 2 hs hfin 1
  have hu : 0 < ‖u‖ := by
    rw [show ‖u‖ = _ from norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
    have hp : 0 < volume.real s :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume t hr).ne' hfin
    rw [norm_one, one_mul]
    exact Real.rpow_pos_of_pos hp _
  let w := fun ξ => (m ξ - m t) * u ξ
  have hle : ∀ᵐ ξ ∂volume, ‖w ξ‖ ≤ ε * ‖u ξ‖ := by
    filter_upwards [indicatorConstLp_coeFn_notMem (p := 2) (hs := hs) (hμs := hfin) (c := (1:ℂ))]
      with ξ hx
    by_cases hξ : ξ ∈ s
    · change ‖(m ξ - m t) * u ξ‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hball hξ).le) (norm_nonneg _)
    · have hzero : u ξ = 0 := hx hξ
      simp [w, hzero]
  have hw : MemLp w 2 volume :=
    ((Lp.memLp u).norm.const_mul ε).mono'
      ((hm.sub continuous_const).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) hle
  let v : State := hw.toLp _
  have hv : MulGraph (fun ξ => m ξ - m t) u v := hw.coeFn_toLp
  refine ⟨u, v, hu, hv, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  exact (hw.coeFn_toLp.fun_comp norm).trans_le hle

theorem noResolvent_at_value {m : ℝ → ℂ} (hm : Continuous m) (t : ℝ) :
    ¬ HasResolvent (MulGraph m) (m t) := by
  rw [resolvent_shift_iff]
  rintro ⟨R, hR⟩
  have hK : 0 < ‖R‖ + 1 := by positivity
  obtain ⟨u,v,hu,h,hle⟩ := smallResidual hm t (ε := (‖R‖ + 1)⁻¹) (by positivity)
  have he : u = R v := (hR u v).mp ((mulGraph_shift _ _ _ _).mpr h)
  have hnorm : ‖u‖ ≤ ‖R‖ * ‖v‖ := he ▸ R.le_opNorm v
  have hv : 0 ≤ ‖v‖ := norm_nonneg _
  have hmul : (‖R‖ + 1) * ‖v‖ ≤ ‖u‖ :=
    (le_inv_mul_iff₀ hK).mp hle
  nlinarith

theorem frequency_spectrum (b : ℝ) :
    {z | ¬ HasResolvent (MulGraph (symbol b)) z} = Complex.ofReal '' Ici 0 := by
  rw [← range_symbol b]
  ext z
  constructor
  · intro hz
    by_contra hout
    have hc : IsClosed (range (symbol b)) := by
      rw [range_symbol]
      exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hout
    apply hz
    apply resolvent_of_gap (symbol_continuous b) z hδ
    intro ξ
    by_contra! h
    exact hball (show symbol b ξ ∈ Metric.ball z δ from by simpa [Metric.mem_ball, dist_eq_norm] using h)
      (mem_range_self ξ)
  · rintro ⟨t, rfl⟩
    exact noResolvent_at_value (symbol_continuous b) t

theorem pullbackResolvent (U : State ≃ₗᵢ[ℂ] State) {G : State → State → Prop} {z : ℂ}
    (h : HasResolvent G z) : HasResolvent (fun u v => G (U u) (U v)) z := by
  obtain ⟨R, hR⟩ := (resolvent_shift_iff _ _).mp h
  apply (resolvent_shift_iff _ _).mpr
  refine ⟨U.symm.toLinearIsometry.toContinuousLinearMap.comp (R.comp U.toLinearIsometry.toContinuousLinearMap), fun u v => ?_⟩
  change G (U u) (U (v + z • u)) ↔ u = U.symm (R (U v))
  rw [map_add, map_smul, hR]
  exact ⟨fun h => by simpa using congrArg U.symm h, fun h => by simpa using congrArg U h⟩

theorem graph_resolvent_iff (b : ℝ) (z : ℂ) :
    HasResolvent (Graph b) z ↔ HasResolvent (MulGraph (symbol b)) z := by
  let U := Lp.fourierTransformₗᵢ ℝ ℂ
  change HasResolvent (fun u v => MulGraph (symbol b) (U u) (U v)) z ↔ _
  constructor
  · intro h
    simpa only [LinearIsometryEquiv.apply_symm_apply] using pullbackResolvent U.symm h
  · exact pullbackResolvent U

/-- All spectral points on the line are nonnegative real numbers, and each occurs. -/
theorem spectrum (b : ℝ) :
    {z | ¬ HasResolvent (Graph b) z} = Complex.ofReal '' Ici 0 := by
  simpa only [graph_resolvent_iff] using frequency_spectrum b

open SchwartzMap FourierTransform
open scoped SchwartzMap LineDeriv

/-- The shifted momentum preserves the Schwartz test space. -/
def testMomentum (b : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (-Complex.I) • (∂_{(1:ℝ)} f) - (b : ℂ) • f

theorem testMomentum_apply (b : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ⇑(testMomentum b f) = ShiftedModes.shiftedMomentum b f := by
  rfl

/-- The differential Hamiltonian on Schwartz test functions. -/
def testHamiltonian (b : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (2⁻¹ : ℂ) • testMomentum b (testMomentum b f)

theorem testHamiltonian_apply (b : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    testHamiltonian b f x = ShiftedModes.hamiltonian b f x := by
  change (2:ℂ)⁻¹ * testMomentum b (testMomentum b f) x = _
  rw [testMomentum_apply, testMomentum_apply]
  unfold ShiftedModes.hamiltonian
  ring

theorem fourier_testMomentum (b : ℝ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    (𝓕 (testMomentum b f)) ξ = ((2 * Real.pi * ξ - b : ℝ):ℂ) * (𝓕 f) ξ := by
  have ht : (fun x : ℝ => x).HasTemperateGrowth := by fun_prop
  simp only [testMomentum, fourier_sub, fourier_smul, fourier_lineDerivOp_eq,
    _root_.sub_apply, _root_.smul_apply, smulLeftCLM_apply_apply ht,
    RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat]
  linear_combination -(2 * (Real.pi : ℂ) * ξ * (𝓕 f) ξ) * Complex.I_mul_I

theorem testHamiltonian_graph (b : ℝ) (f : 𝓢(ℝ, ℂ)) :
    Graph b (f.toLp 2) ((testHamiltonian b f).toLp 2) := by
  unfold Graph
  rw [toLp_fourier_eq, toLp_fourier_eq]
  filter_upwards [(𝓕 (testHamiltonian b f)).coeFn_toLp 2, (𝓕 f).coeFn_toLp 2] with ξ hv hu
  rw [hv, hu]
  simp only [testHamiltonian, fourier_smul, _root_.smul_apply, fourier_testMomentum,
    smul_eq_mul, symbol, energy, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

theorem dense_domain (b : ℝ) : Dense {u : State | ∃ v, Graph b u v} := by
  have hd : DenseRange (fun f : 𝓢(ℝ, ℂ) => f.toLp 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  change Dense (range (fun f : 𝓢(ℝ, ℂ) => f.toLp 2 volume)) at hd
  apply hd.mono
  rintro _ ⟨f, rfl⟩
  exact ⟨_, testHamiltonian_graph b f⟩

theorem symmetric {b : ℝ} {u v w s : State} (h₁ : Graph b u v) (h₂ : Graph b w s) :
    inner ℂ v w = inner ℂ u s := by
  rw [← Lp.inner_fourier_eq v w, ← Lp.inner_fourier_eq u s, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h₁, h₂] with ξ h₁ h₂
  rw [h₁, h₂]
  simp [RCLike.inner_apply, symbol, mul_assoc, mul_comm]

theorem graph_add_one_surjective (b : ℝ) (y : State) :
    ∃ x, Graph b x (y - x) := by
  have h : HasResolvent (Graph b) (-1) := by
    by_contra hn
    have hm : (-1 : ℂ) ∈ {z | ¬ HasResolvent (Graph b) z} := hn
    rw [spectrum] at hm
    obtain ⟨a, ha, he⟩ := hm
    have := congrArg Complex.re he
    simp at this
    exact (by linarith [show 0 ≤ a from ha] : False)
  obtain ⟨R, hR⟩ := h
  refine ⟨R y, (hR _ _).mpr ?_⟩
  simp

/-- The maximal graph equals its Hilbert-space adjoint graph. -/
theorem graph_adjoint_iff {b : ℝ} (u v : State) :
    Graph b u v ↔ ∀ x y, Graph b x y → inner ℂ y u = inner ℂ x v := by
  constructor
  · exact fun h x y hxy => symmetric hxy h
  · intro h
    obtain ⟨w, hw⟩ := graph_add_one_surjective b (u + v)
    have he : u = w := by
      apply ext_inner_left ℂ
      intro a
      obtain ⟨x, hx⟩ := graph_add_one_surjective b a
      have h₁ := h _ _ hx
      have h₂ := symmetric hx hw
      simp only [inner_sub_left, inner_add_right, inner_sub_right] at h₁ h₂
      linear_combination h₁ - h₂
    simpa [← he] using hw

end LeanHEP.Topics.StrongCP.Extensions.T001_186.LineRealization

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.Spectator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev States (E : Type*) [NormedAddCommGroup E] := lp (fun _ : ℤ => E) 2

/-- Each spectator Fourier coefficient evolves according to the same graph. -/
def Amplify (G : E → E → Prop) (x y : States E) : Prop := ∀ j, G (x j) (y j)

def InResolvent (G : E → E → Prop) (z : ℂ) : Prop :=
  ∃ R : E →L[ℂ] E, ∀ x y, G x y ↔ R (y - z • x) = x

def IsEigenvalue (G : E → E → Prop) (z : ℂ) : Prop :=
  ∃ x : E, x ≠ 0 ∧ G x (z • x)

abbrev insert (j : ℤ) := lp.singleContinuousLinearMap ℂ (fun _ : ℤ => E) 2 j

theorem amplify_single {G : E → E → Prop} (h0 : G 0 0) {x y : E}
    (h : G x y) (j : ℤ) : Amplify G (insert j x) (insert j y) := by
  intro i
  by_cases hij : i = j
  · subst i
    simpa only [insert, lp.singleContinuousLinearMap_apply, lp.single_apply_self] using h
  · simpa only [insert, lp.singleContinuousLinearMap_apply, lp.single_apply_ne _ _ _ hij] using h0

theorem amplify_eigenvalue_iff (G : E → E → Prop) (h0 : G 0 0) (z : ℂ) :
    IsEigenvalue (Amplify G) z ↔ IsEigenvalue G z := by
  constructor
  · rintro ⟨x, hx, hg⟩
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (lp.ext (funext h))
    exact ⟨x j, hj, hg j⟩
  · rintro ⟨x, hx, hg⟩
    refine ⟨insert 0 x, ?_, ?_⟩
    · intro he
      apply hx
      have := congrArg (fun w : States E => w 0) he
      simpa only [insert, lp.singleContinuousLinearMap_apply, lp.single_apply_self,
        lp.coeFn_zero, Pi.zero_apply] using this
    · rw [← map_smul]
      exact amplify_single h0 hg 0

/-- For a graph containing (0,0), a bounded inverse acts coefficientwise.
Conversely, compress an inverse to the
zeroth coordinate and test its range on vectors supported there. -/
theorem amplify_resolvent_iff (G : E → E → Prop) (h0 : G 0 0) (z : ℂ) :
    InResolvent (Amplify G) z ↔ InResolvent G z := by
  constructor
  · rintro ⟨R, hR⟩
    let J : E →L[ℂ] States E := insert 0
    let P : States E →L[ℂ] E := lp.evalCLM ℂ (fun _ : ℤ => E) 2 0
    have left (t : E) : P (J t) = t := by
      change (lp.single (E := fun _ : ℤ => E) 2 0 t) 0 = t
      exact lp.single_apply_self _ _ _
    refine ⟨P.comp (R.comp J), fun x y => ?_⟩
    change G x y ↔ P (R (J (y - z • x))) = x
    constructor
    · intro h
      rw [J.map_sub, J.map_smul, (hR _ _).mp (amplify_single h0 h 0), left]
    · intro he
      let t := y - z • x
      let w := R (J t)
      have hw : Amplify G w (J t + z • w) :=
        (hR _ _).mpr (by rw [add_sub_cancel_right])
      have hz := hw 0
      change G (P w) (P (J t) + z • P w) at hz
      rwa [left, show P w = x from he, sub_add_cancel] at hz
  · rintro ⟨R, hR⟩
    let S : States E →L[ℂ] States E :=
      lp.mapCLM 2 (fun _ : ℤ => R) (norm_nonneg R) (fun _ => le_rfl)
    refine ⟨S, fun x y => ?_⟩
    constructor
    · intro h
      exact lp.ext (funext fun j => (hR _ _).mp (h j))
    · intro h j
      exact (hR _ _).mpr (congrArg (fun w : States E => w j) h)

theorem amplify_spectrum (G : E → E → Prop) (h0 : G 0 0) :
    {z | ¬ InResolvent (Amplify G) z} = {z | ¬ InResolvent G z} :=
  Set.ext fun z => not_congr (amplify_resolvent_iff G h0 z)

open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def Adjoint (G : F → F → Prop) (x y : F) : Prop :=
  ∀ u v, G u v → ⟪u, y⟫_ℂ = ⟪v, x⟫_ℂ

theorem amplify_adjoint_iff (G : F → F → Prop) (h0 : G 0 0) (x y : States F) :
    Adjoint (Amplify G) x y ↔ Amplify (Adjoint G) x y := by
  constructor
  · intro h j u v huv
    have hj := h _ _ (amplify_single h0 huv j)
    simpa only [insert, lp.singleContinuousLinearMap_apply, lp.inner_single_left] using hj
  · intro h u v huv
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun j => h j _ _ (huv j)

theorem amplify_self_adjoint (G : F → F → Prop) (h0 : G 0 0)
    (hG : ∀ x y, Adjoint G x y ↔ G x y) (x y : States F) :
    Adjoint (Amplify G) x y ↔ Amplify G x y := by
  rw [amplify_adjoint_iff G h0]
  exact forall_congr' fun j => hG (x j) (y j)

end LeanHEP.Topics.StrongCP.Extensions.T001_186.Spectator

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186

open DiagonalEnergy

/-- The energy ladder on the compact configuration space determines the effective shift
up to an integer and a reflection. -/
theorem equal_ladders_iff (c c' : ℝ) :
    Set.range (quadraticValue c) = Set.range (quadraticValue c') ↔
      (∃ m : ℤ, c = m + c') ∨ (∃ m : ℤ, c = m - c') := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ : ∃ m, quadraticValue c' m = quadraticValue c 0 :=
      by
        change quadraticValue c 0 ∈ Set.range (quadraticValue c')
        rw [← h]
        exact Set.mem_range_self 0
    have hr := Complex.ofReal_injective hm
    change ((m : ℝ) + c')^2 / 2 = ((0 : ℤ) + c)^2 / 2 at hr
    simp only [Int.cast_zero, zero_add] at hr
    have hprod : (c - (m+c')) * (c + (m+c')) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with hp | hp
    · exact Or.inl ⟨m, sub_eq_zero.mp hp⟩
    · exact Or.inr ⟨-m, by push_cast; linarith⟩
  · rintro (⟨m,rfl⟩ | ⟨m,rfl⟩)
    · apply Set.Subset.antisymm
      · rintro _ ⟨n,rfl⟩
        exact ⟨n+m, by simp [quadraticValue, add_assoc]⟩
      · rintro _ ⟨n,rfl⟩
        exact ⟨n-m, by simp [quadraticValue]; ring⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨n,rfl⟩
        exact ⟨-(n+m), by simp only [quadraticValue, Int.cast_neg, Int.cast_add]; congr 2; ring⟩
      · rintro _ ⟨n,rfl⟩
        exact ⟨-(n+m), by simp only [quadraticValue, Int.cast_neg, Int.cast_add]; congr 2; ring⟩

/-- In a unitary coefficient representation this is a full spectrum calculation. -/
theorem spectrum_of_quadratic_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] State) (G : E → E → Prop) (c : ℝ)
    (hG : ∀ x y, G x y ↔ ∀ n, (U y) n = quadraticValue c n * (U x) n) :
    {z | ¬ Spectator.InResolvent G z} = Set.range (quadraticValue c) := by
  rw [← quadratic_spectrum c]
  exact Set.ext fun z => not_congr (unitary_resolvent_iff U G _ hG z)

theorem CircleRealization.spectrum (k b : ℝ) :
    {z | ¬ Spectator.InResolvent (CircleRealization.Graph (k-b)) z} =
      Set.range (quadraticValue (k-b)) :=
  spectrum_of_quadratic_graph CircleRealization.fourierUnitary _ _ (fun _ _ => Iff.rfl)

/-- These are the monomials of the invariant angle in the sector on pairs. -/
theorem CircleRealization.fourier_monomial (n : ℤ) (x : AddCircle CircleRealization.period) :
    fourier n x = (AddCircle.toCircle x : ℂ)^n := by
  rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]

theorem IntervalRealization.spectrum (k b : ℝ) :
    {z | ¬ Spectator.InResolvent (IntervalRealization.Graph k b) z} =
      Set.range (quadraticValue (k-b)) :=
  spectrum_of_quadratic_graph (IntervalRealization.toCoefficients k b) _ _
    (IntervalRealization.graph_coefficients k b)

/-- A wrapped interval has a normalizable state at each and only each mode energy. -/
theorem IntervalRealization.pointSpectrum (k b : ℝ) :
    {z | Spectator.IsEigenvalue (IntervalRealization.Graph k b) z} =
      Set.range (quadraticValue (k-b)) := by
  let U := IntervalRealization.toCoefficients k b
  ext z
  constructor
  · rintro ⟨x, hx, hg⟩
    have he : ∀ n, U (z • x) n = quadraticValue (k-b) n * U x n :=
      (IntervalRealization.graph_coefficients k b _ _).mp hg
    refine (isDiagonalEigenvalue_iff _ _).mp ⟨U x, fun h => hx (U.map_eq_zero_iff.mp h), ?_, ?_⟩
    · rw [← funext he]
      exact (U (z • x)).property
    · intro n
      rw [← he, map_smul]
      rfl
  · intro hz
    obtain ⟨v,hv,_,he⟩ := (isDiagonalEigenvalue_iff _ _).mpr hz
    refine ⟨U.symm v, fun h => hv (U.symm.map_eq_zero_iff.mp h), ?_⟩
    apply (IntervalRealization.graph_coefficients k b _ _).mpr
    intro n
    change U (z • U.symm v) n = quadraticValue (k-b) n * U (U.symm v) n
    rw [map_smul, U.apply_symm_apply]
    exact (he n).symm

/-- With winding shifts the transition phase is a spectator. -/
theorem winding_pair_spectrum (k b : ℝ) :
    {z | ¬ Spectator.InResolvent (Spectator.Amplify (IntervalRealization.Graph k b)) z} =
      Set.range (quadraticValue (k-b)) := by
  rw [Spectator.amplify_spectrum, IntervalRealization.spectrum]
  exact (IntervalRealization.graph_coefficients k b _ _).mpr (by simp)

theorem winding_pair_pointSpectrum (k b : ℝ) :
    {z | Spectator.IsEigenvalue (Spectator.Amplify (IntervalRealization.Graph k b)) z} =
      Set.range (quadraticValue (k-b)) := by
  rw [← IntervalRealization.pointSpectrum k b]
  exact Set.ext (Spectator.amplify_eigenvalue_iff _ ((IntervalRealization.graph_coefficients k b _ _).mpr (by simp)))

/-- Zero endpoint difference leaves the line coordinate free, also at variable
transition phase. The spectator is represented in its angular Fourier basis. -/
theorem zero_pair_spectrum (b : ℝ) :
    {z | ¬ Spectator.InResolvent (Spectator.Amplify (LineRealization.Graph b)) z} =
      Complex.ofReal '' Set.Ici 0 := by
  have h0 : LineRealization.Graph b 0 0 := (LineRealization.graph_adjoint_iff _ _).mpr (by simp)
  exact (Spectator.amplify_spectrum _ h0).trans (LineRealization.spectrum b)

theorem zero_pair_no_eigenvalue (b : ℝ) (z : ℂ) :
    ¬ Spectator.IsEigenvalue (Spectator.Amplify (LineRealization.Graph b)) z := by
  have h0 : LineRealization.Graph b 0 0 := (LineRealization.graph_adjoint_iff _ _).mpr (by simp)
  rw [Spectator.amplify_eigenvalue_iff _ h0]
  rintro ⟨x,hx,h⟩
  exact hx (LineRealization.eigenvector_zero h)

end LeanHEP.Topics.StrongCP.Extensions.T001_186

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.CellNormalization

open MeasureTheory Set
open LeanHEP.Topics.StrongCP.BlochBoundary
open BlochBoundary.Extensions BlochBoundary.ContinuousFloquet

/-- All translated cells have the same mass for a wave of periodic modulus. Their
sum on the real cover is finite exactly when that common mass vanishes. -/
theorem ae_zero_of_equal_cell_modulus {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hcell : ∀ n : ℤ, ∀ᵐ x ∂volume.restrict (Ioc 0 L),
      ‖f (x + (n : ℝ) * L)‖ = ‖f x‖) : f =ᵐ[volume] 0 := by
  let u := hf.toLp f
  let mass := ∫ x in Ioc 0 L, ‖f x‖ ^ 2
  have he (n : ℤ) : ‖cellRestrict L u n‖ ^ 2 = mass := by
    rw [cellL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [cellUnitary_toLp_ae hL hf n, hcell n] with x hx hnorm
    change cellRestrict L u n x = _ at hx
    rw [hx, hnorm]
  have hs : HasSum (fun _ : ℤ => mass) (‖u‖ ^ 2) := by
    simpa only [he] using cellRestrict_hasSum hL u
  have hm : mass = 0 := (summable_const_iff mass).mp hs.summable
  rw [hm] at hs
  have hnorm : ‖u‖ ^ 2 = 0 := hs.unique hasSum_zero
  have hu : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have heq : ⇑u =ᵐ[volume] (0 : ℝ → ℂ) := by
    rw [hu]
    exact Lp.coeFn_zero _ _ _
  exact hf.coeFn_toLp.symm.trans heq

theorem memLp_iff_ae_zero_of_periodic_norm {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hp : Function.Periodic (fun x => ‖f x‖) L) :
    MemLp f 2 volume ↔ f =ᵐ[volume] 0 := by
  constructor
  · intro hf
    exact ae_zero_of_equal_cell_modulus hL hf fun n =>
      Filter.Eventually.of_forall (hp.int_mul n)
  · intro hz
    exact (memLp_congr_ae hz).mpr MemLp.zero

/-- A section of the angular direct integral supported in just one phase fibre
represents the zero Hilbert vector. -/
theorem singleton_phase_section_ae_zero {E : Type*} [Zero E]
    (t : AddCircle (2 * Real.pi)) (F : AddCircle (2 * Real.pi) → E)
    (hF : ∀ s, s ≠ t → F s = 0) : F =ᵐ[AngleHaar] 0 := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  filter_upwards [AngleHaar.ae_ne t] with s hs
  exact hF s hs

end LeanHEP.Topics.StrongCP.Extensions.T001_186.CellNormalization

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.SpectatorFourier

open Filter MeasureTheory Set Real Topology
open scoped ENNReal InnerProductSpace lp
open LeanHEP.Topics.StrongCP.BlochBoundary.Extensions
open LeanHEP.Topics.StrongCP.BlochBoundary.ContinuousFloquet (AngleHaar)

attribute [local instance] twoPiPositive

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Scalar multiplication on each fibre of an angular square-integrable function. -/
def angularTensor :
    F →L[ℂ] Angular →L[ℂ] Lp F 2 AngleHaar :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := F)).flip.compLpL₂ 2 AngleHaar

theorem angularTensor_ae (v : F) (f : Angular) :
    angularTensor F v f =ᵐ[AngleHaar] fun t => f t • v :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp f

theorem angularTensor_inner (v w : F) (f g : Angular) :
    ⟪angularTensor F v f, angularTensor F w g⟫_ℂ = ⟪f, g⟫_ℂ * ⟪v, w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def (f := f), ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [angularTensor_ae F v f, angularTensor_ae F w g] with t hv hw
  rw [hv, hw, inner_smul_left, inner_smul_right, RCLike.inner_apply', mul_assoc]

/-- The angular Fourier mode of a single cell, with the negative synthesis sign. -/
def cellMode (n : ℤ) :
    F →ₗᵢ[ℂ] Lp F 2 AngleHaar :=
  ((angularTensor F).flip (fourierLp 2 (-n))).toLinearMap.isometryOfInner <| by
    intro v w
    change ⟪angularTensor F v (fourierLp 2 (-n)), angularTensor F w (fourierLp 2 (-n))⟫_ℂ = _
    rw [angularTensor_inner, inner_self_eq_one_of_norm_eq_one (orthonormal_fourier.1 (-n)), one_mul]

theorem cellMode_orthogonal :
    OrthogonalFamily ℂ (fun _ : ℤ => F) (cellMode F) := by
  intro i j hij v w
  change ⟪angularTensor F v (fourierLp 2 (-i)), angularTensor F w (fourierLp 2 (-j))⟫_ℂ = 0
  rw [angularTensor_inner, orthonormal_fourier.2 ((by omega : -i ≠ -j)), zero_mul]

variable [CompleteSpace F]

theorem cellMode_surjective :
    Function.Surjective (cellMode_orthogonal F).linearIsometry := by
  let S := (cellMode_orthogonal F).linearIsometry
  let M := LinearMap.range S.toLinearMap
  have hclosed : IsClosed (M : Set (Lp F 2 AngleHaar)) := by
    change IsClosed (Set.range S)
    exact S.isometry.isUniformInducing.isComplete_range.isClosed
  have htensor (f : Angular) (v : F) : angularTensor F v f ∈ M := by
    apply hclosed.mem_of_tendsto
      ((hasSum_fourier_series_L2 f).map (angularTensor F v) (angularTensor F v).continuous)
    apply Eventually.of_forall
    intro s
    apply M.sum_mem
    intro n _
    simp only [Function.comp_apply, map_smul]
    apply M.smul_mem
    refine ⟨lp.single 2 (-n) v, ?_⟩
    change (cellMode_orthogonal F).linearIsometry (lp.single 2 (-n) v) = _
    rw [OrthogonalFamily.linearIsometry_apply_single]
    change angularTensor F v (fourierLp 2 (- -n)) = _
    rw [neg_neg]
  intro y
  change y ∈ M
  refine Lp.induction (by norm_num) (fun f => f ∈ M) ?_ ?_ hclosed y
  · intro v s hs hμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    let f : Angular := indicatorConstLp 2 hs hμ.ne 1
    have heq : angularTensor F v f = indicatorConstLp 2 hs hμ.ne v := by
      apply Lp.ext
      filter_upwards [angularTensor_ae F v f,
        (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμ.ne) (c := (1 : ℂ))),
        (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμ.ne) (c := v))] with t hv hf hi
      change f t = _ at hf
      rw [hv, hf, hi]
      by_cases ht : t ∈ s <;> simp [ht]
    exact heq ▸ htensor f v
  · intro _ _ _ _ _ hf hg
    exact M.add_mem hf hg

/-- Fourier synthesis turns spectator coefficients into an actual Hilbert-valued angular section. -/
def spectatorUnitary : ℓ²(ℤ, F) ≃ₗᵢ[ℂ] Lp F 2 AngleHaar :=
  LinearIsometryEquiv.ofSurjective (cellMode_orthogonal F).linearIsometry (cellMode_surjective F)

/-- A single spectator coefficient synthesises to its angular Fourier character. -/
theorem spectatorUnitary_single_ae (n : ℤ) (v : F) :
    spectatorUnitary F (lp.single 2 n v) =ᵐ[AngleHaar] fun t => fourier (-n) t • v := by
  change (cellMode_orthogonal F).linearIsometry (lp.single 2 n v) =ᵐ[AngleHaar] _
  rw [OrthogonalFamily.linearIsometry_apply_single]
  change angularTensor F v (fourierLp 2 (-n)) =ᵐ[AngleHaar] _
  filter_upwards [angularTensor_ae F v (fourierLp 2 (-n)), coeFn_fourierLp 2 (-n)] with t hv hf
  rw [hv, hf]

/-- Fourier synthesis commutes with the application of one bounded operator to each cell. -/
theorem spectatorUnitary_comp_fiber (A : F →L[ℂ] F)
    {a b : ℓ²(ℤ, F)} (hab : ∀ n, b n = A (a n)) :
    spectatorUnitary F b = A.compLpL 2 AddCircle.haarAddCircle (spectatorUnitary F a) := by
  let S := (spectatorUnitary F).toLinearIsometry.toContinuousLinearMap
  let M := A.compLpL 2 (@AddCircle.haarAddCircle (2 * π) twoPiPositive)
  have heq (n : ℤ) : S (lp.single 2 n (b n)) = M (S (lp.single 2 n (a n))) := by
    apply Lp.ext
    filter_upwards [spectatorUnitary_single_ae F n (b n), A.coeFn_compLpL (S (lp.single 2 n (a n))),
      spectatorUnitary_single_ae F n (a n)] with t hb hM ha
    change spectatorUnitary F (lp.single 2 n (b n)) t = A.compLpL 2 _ (S (lp.single 2 n (a n))) t
    rw [hb, hM]
    change _ = A (spectatorUnitary F (lp.single 2 n (a n)) t)
    rw [ha, map_smul, hab]
  have hb := (lp.hasSum_single (by norm_num) b).map S S.continuous
  have ha := (lp.hasSum_single (by norm_num) a).map (M.comp S) (M.comp S).continuous
  exact (hb.congr_fun fun n => (heq n).symm).unique ha

/-- At one resolvent point, the inverse characterises the graph on both sides
of angular synthesis. The differential equation thus holds in almost every fibre. -/
theorem graph_iff_ae (G : F → F → Prop) (z : ℂ) (R : F →L[ℂ] F)
    (hR : ∀ u v, G u v ↔ R (v - z • u) = u) (x y : ℓ²(ℤ, F)) :
    (∀ n, G (x n) (y n)) ↔ ∀ᵐ t ∂AngleHaar,
      G (spectatorUnitary F x t) (spectatorUnitary F y t) := by
  let U := spectatorUnitary F
  let S : ℓ²(ℤ, F) →L[ℂ] ℓ²(ℤ, F) :=
    lp.mapCLM 2 (fun _ : ℤ => R) (norm_nonneg R) (fun _ => le_rfl)
  let w := y - z • x
  have he : U (S w) = R.compLpL 2 AngleHaar (U w) :=
    spectatorUnitary_comp_fiber F R (fun _ => rfl)
  have hw : U w = U y - z • U x := by simp [w]
  have hae : ⇑(U (S w)) =ᵐ[AngleHaar] fun t => R (U y t - z • U x t) := by
    rw [he, hw]
    filter_upwards [R.coeFn_compLpL (U y - z • U x), Lp.coeFn_sub (U y) (z • U x),
      Lp.coeFn_smul z (U x)] with t h₁ h₂ h₃
    change _ = U y t - (z • U x) t at h₂
    change _ = z • U x t at h₃
    rw [h₁, h₂, h₃]
  constructor
  · intro h
    have e : S w = x := lp.ext (funext fun n => (hR _ _).mp (h n))
    rw [e] at hae
    exact hae.mono fun t ht => (hR _ _).mpr ht.symm
  · intro h
    have e : U (S w) = U x := by
      apply Lp.ext
      filter_upwards [hae, h] with t ht hg
      exact ht.trans ((hR _ _).mp hg)
    intro n
    exact (hR _ _).mpr (congrArg (fun q : ℓ²(ℤ, F) => q n) (U.injective e))

end LeanHEP.Topics.StrongCP.Extensions.T001_186.SpectatorFourier

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186.QuadraticPhase

open Complex ShiftedModes

/-- A unit-amplitude section of the translation action on the real coordinate. -/
def phase (x : ℝ) : Circle := Circle.exp (x ^ 2)
def wave (x : ℝ) : ℂ := phase x

/-- The multiplier under translation by d is the ratio of the two section values. -/
def multiplier (d x : ℝ) : Circle := phase (x + d) / phase x

theorem multiplier_cocycle (d e x : ℝ) :
    multiplier (d + e) x = multiplier d (x + e) * multiplier e x := by
  have he : x + (d + e) = (x + e) + d := by ring
  simp [multiplier, he]

theorem wave_formula (x : ℝ) : wave x = Complex.exp ((x : ℂ)^2 * I) := by
  simp [wave, phase, Circle.coe_exp]

theorem wave_smooth : ContDiff ℝ ⊤ wave := by
  simp_rw [show wave = fun x : ℝ => Complex.exp ((x : ℂ)^2 * I) from funext wave_formula]
  exact (((Complex.ofRealCLM.contDiff).pow 2).mul contDiff_const).cexp

theorem multiplier_smooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (multiplier p.1 p.2 : ℂ)) := by
  simp only [multiplier, phase, ← Circle.exp_sub, Circle.coe_exp]
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp
    (((contDiff_snd.add contDiff_fst).pow 2).sub (contDiff_snd.pow 2))

def Equivariant (f : ℝ → ℂ) : Prop :=
  ∀ d x, f (x + d) = (multiplier d x : ℂ) * f x

theorem equivariant_iff (f : ℝ → ℂ) :
    Equivariant f ↔ ∃ C : ℂ, f = fun x => C * wave x := by
  constructor
  · intro h
    refine ⟨f 0, funext fun x => ?_⟩
    simpa [multiplier, wave, phase, mul_comm] using h x 0
  · rintro ⟨C, rfl⟩ d x
    change C * wave (x + d) = wave (x + d) / wave x * (C * wave x)
    field_simp [show wave x ≠ 0 from Circle.coe_ne_zero _]

theorem wave_hasDerivAt (x : ℝ) :
    HasDerivAt wave (wave x * (2 * (x : ℂ) * I)) x := by
  have h := ((((hasDerivAt_id (x : ℂ)).pow 2).mul_const I).cexp).comp_ofReal
  simpa [funext wave_formula] using! h

theorem momentum_const_wave (C : ℂ) :
    shiftedMomentum 0 (fun x => C * wave x) = fun x : ℝ => C * (2 * (x : ℂ) * wave x) := by
  funext x
  rw [shiftedMomentum, ((wave_hasDerivAt x).const_mul C).deriv]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  linear_combination -(2 * C * (x : ℂ) * wave x) * Complex.I_mul_I

theorem hamiltonian_const_wave (C : ℂ) (x : ℝ) :
    hamiltonian 0 (fun t => C * wave t) x = C * (2 * (x : ℂ)^2 - I) * wave x := by
  have hx : HasDerivAt ((↑) : ℝ → ℂ) 1 x := (hasDerivAt_id (x : ℂ)).comp_ofReal
  have hd := (((hx.const_mul 2).mul (wave_hasDerivAt x)).const_mul C).deriv
  simp only [Pi.mul_apply] at hd
  rw [hamiltonian, momentum_const_wave, shiftedMomentum, hd]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  linear_combination -(2 * C * (x : ℂ)^2 * wave x) * Complex.I_mul_I

/-- Only the zero equivariant section has an equivariant image under the fixed expression. -/
theorem hamiltonian_equivariant_iff {f : ℝ → ℂ} (hf : Equivariant f) :
    Equivariant (hamiltonian 0 f) ↔ f = 0 := by
  obtain ⟨C, rfl⟩ := (equivariant_iff _).mp hf
  constructor
  · intro h
    obtain ⟨K, hK⟩ := (equivariant_iff _).mp h
    have hc (x : ℝ) : C * (2 * (x : ℂ)^2 - I) = K :=
      mul_right_cancel₀ (show wave x ≠ 0 from Circle.coe_ne_zero _) <|
        (hamiltonian_const_wave C x).symm.trans (congrFun hK x)
    have h₀ := hc 0
    have h₁ := hc 1
    norm_num at h₀ h₁
    have hC : C = 0 := by linear_combination (h₁ - h₀) / 2
    funext x
    simp [hC]
  · intro hz
    apply (equivariant_iff _).mpr
    refine ⟨0, funext fun x => ?_⟩
    have hC := congrFun hz 0
    simp [wave_formula] at hC
    rw [hamiltonian_const_wave, hC]
    simp

end LeanHEP.Topics.StrongCP.Extensions.T001_186.QuadraticPhase

namespace LeanHEP.Topics.StrongCP.Extensions.T001_186

def orbitsSource : ProvenanceRecord where
  registryId := "Ai:2024vfa#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_186.pairRelated_iff"
  kind := .validityLimit
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 546, lineEnd := 546,
              latexLabel := none }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def sliceSource : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_186.OrbitRestriction.transport_identity"
  kind := .claim
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 462, lineEnd := 466,
              latexLabel := some "product:function:phase2" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def phaseSource : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_186.TranslationPhase.rephase"
  kind := .equation
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 484, lineEnd := 492,
              latexLabel := some "Psi:prime" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def modesSource : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_186.ShiftedModes.hamiltonian_mode"
  kind := .equation
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 484, lineEnd := 492,
              latexLabel := some "Psi:prime" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def primedSectorSource : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_186.CharacterSector.strict_rephased_iff"
  kind := .equation
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 542, lineEnd := 545,
              latexLabel := some "inv:Psi:prime" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def pairRephaseSource : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-14"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_186.CharacterSector.rephase_lift"
  kind := .equation
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 571, lineEnd := 574,
              latexLabel := some "inv:Psi" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def intervalSpectrumSource : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_186.IntervalRealization.spectrum"
  kind := .equation
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 484, lineEnd := 492,
              latexLabel := some "Psi:prime" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_186
