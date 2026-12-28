/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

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
on the slice. A stabilizer cocycle
extends to the pairs. The real characters exhibit every winding phase in a
continuous family. Strict invariance is an additional condition. The shifted differential
expression multiplies the plane wave of momentum k by (k−b)²/2.
These statements concern the interval model and the specified group actions.
The gauge-fixed inner product and Hermiticity hypotheses on L455–466 require
separate input, as does the identification of normalizable states.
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

end LeanHEP.Topics.StrongCP.Extensions.T001_186
