import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_221
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic
import Mathlib.Analysis.Quaternion
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.List.TakeDrop

/-!
# Endpoint transformations on a chain of group elements

Ai:2024vfa, torus.tex L596–620, distinguishes the Gauss constraint from the
surface contribution to its generator. We study a finite chain and specify
the transformations at each end. The holonomy is the ordered product of its links.
A generator vanishing on the boundary fixes both endpoint transformations to
the identity. Periodic transformations identify the two endpoint values. The
boundary-varying transformations discussed in torus.tex L660–671 motivate the
independent-endpoint chain when the two sites can transform freely. Similarly,
Ai:2024cnp, reply_to_recents.tex L164–166, discusses the restriction of gauge
copies at spatial infinity. A nonzero boundary value alone does not determine
whether the two endpoints are identified.

For N ≥ 1 and common positive scale κ, the unmarked chain with independent
endpoints has only the constant state. With identified endpoints, continuous
states depend on the normalized trace of the ordered product. Each spin-j
character has energy Nκj(j+1). Exhaustion of the spectrum uses the regular
class-character basis and its diagonal operator domain. We also retain two
group-valued frames transforming by left multiplication at their respective
sites. The kinetic energy in this comparison differentiates only the links.

Signed by @arossia94, model gpt-6.2-astra, effort ultra.
-/

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_220

variable {G : Type*} [Group G]

/-- Link variables, ordered from the first site to the last. -/
abbrev Links (G : Type*) (n : ℕ) := Fin n → G

def hol : {n : ℕ} → Links G n → G
  | 0, _ => 1
  | _ + 1, x => x 0 * hol (Fin.tail x)

def act {n : ℕ} (a : Fin (n+1) → G) (x : Links G n) (i : Fin n) : G :=
  a i.castSucc * x i * (a i.succ)⁻¹

theorem hol_act {n : ℕ} (a : Fin (n+1) → G) (x : Links G n) :
    hol (act a x) = a 0 * hol x * (a (Fin.last n))⁻¹ := by
  induction n with
  | zero => simp [hol, Fin.last_zero]
  | succ n ih =>
    have htail : Fin.tail (act a x) = act (Fin.tail a) (Fin.tail x) := rfl
    rw [hol, htail, ih, hol]
    change (a 0 * x 0 * (a 1)⁻¹) * (a 1 * hol (Fin.tail x) * (a (Fin.last (n+1)))⁻¹) =
      a 0 * (x 0 * hol (Fin.tail x)) * (a (Fin.last (n+1)))⁻¹
    group

/-- Starting with a prescribed transformation at the first site, solve successively
for the transformation at each next site that takes one tuple of links to another. -/
def transport : {n : ℕ} → Links G n → Links G n → G → Fin (n+1) → G
  | 0, _, _, g => fun _ => g
  | _+1, x, y, g => Fin.cons g (transport (Fin.tail x) (Fin.tail y) ((y 0)⁻¹ * g * x 0))

theorem transport_zero {n : ℕ} (x y : Links G n) (g : G) : transport x y g 0 = g := by
  cases n <;> simp [transport]

theorem act_transport {n : ℕ} (x y : Links G n) (g : G) : act (transport x y g) x = y := by
  induction n generalizing g with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change g * x 0 * (transport (Fin.tail x) (Fin.tail y) ((y 0)⁻¹ * g * x 0) 0)⁻¹ = y 0
      rw [transport_zero]
      group
    · exact congrFun (ih (Fin.tail x) (Fin.tail y) ((y 0)⁻¹ * g * x 0)) j

/-- Two link configurations lie on the same orbit with specified endpoint values
exactly when their ordered products obey the corresponding endpoint relation. -/
theorem endpoints_iff {n : ℕ} (x y : Links G n) (l r : G) :
    (∃ a : Fin (n+1) → G, a 0 = l ∧ a (Fin.last n) = r ∧ act a x = y) ↔
      hol y = l * hol x * r⁻¹ := by
  constructor
  · rintro ⟨a, ha, hb, rfl⟩
    rw [hol_act, ha, hb]
  · intro h
    let a := transport x y l
    have h0 : a 0 = l := transport_zero _ _ _
    have hy : act a x = y := act_transport _ _ _
    have he := hol_act a x
    rw [hy, h0, h] at he
    have hh := mul_left_cancel he
    exact ⟨a, h0, inv_injective hh.symm, hy⟩

/-- Independent endpoint transformations act transitively. -/
theorem unrestricted_transitive {n : ℕ} (x y : Links G n) : ∃ a, act a x = y := by
  obtain ⟨a, _, _, ha⟩ := (endpoints_iff x y (hol y * (hol x)⁻¹) 1).2 (by group)
  exact ⟨a, ha⟩

/-- With equal endpoint transformations, the conjugacy class of the ordered
product is a complete orbit invariant. -/
theorem tied_orbit {n : ℕ} (x y : Links G n) :
    (∃ a : Fin (n+1) → G, a 0 = a (Fin.last n) ∧ act a x = y) ↔
      ∃ g : G, hol y = g * hol x * g⁻¹ := by
  constructor
  · rintro ⟨a, h, rfl⟩
    exact ⟨a (Fin.last n), by rw [hol_act, h]⟩
  · rintro ⟨g, hg⟩
    obtain ⟨a, h, h', hy⟩ := (endpoints_iff x y g g).2 hg
    exact ⟨a, h.trans h'.symm, hy⟩

def FreeInvariant {n : ℕ} {Y : Type*} (f : Links G n → Y) : Prop :=
  ∀ a x, f (act a x) = f x

def TiedInvariant {n : ℕ} {Y : Type*} (f : Links G n → Y) : Prop :=
  ∀ (a : Fin (n+1) → G), a 0 = a (Fin.last n) → ∀ x, f (act a x) = f x

theorem free_iff_constant {n : ℕ} {Y : Type*} (f : Links G n → Y) :
    FreeInvariant f ↔ ∃ z, ∀ x, f x = z := by
  constructor
  · intro h
    refine ⟨f (fun _ => 1), fun x => ?_⟩
    obtain ⟨a, ha⟩ := unrestricted_transitive (fun _ => 1) x
    rw [← ha]
    exact h a _
  · rintro ⟨z, h⟩ a x
    rw [h, h]

theorem hol_one (n : ℕ) : hol (G := G) (fun _ : Fin n => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (1 : G) * hol (fun _ : Fin n => (1 : G)) = 1
    rw [one_mul, ih]

/-- Section of the ordered product for a nonempty chain. -/
def represent (n : ℕ) (g : G) : Links G (n+1) := Fin.cons g (fun _ => 1)

theorem hol_represent (n : ℕ) (g : G) : hol (represent n g) = g := by
  change g * hol (fun _ : Fin n => (1 : G)) = g
  rw [hol_one, mul_one]

def IsClass {Y : Type*} (F : G → Y) := ∀ g h : G, F (g * h * g⁻¹) = F h

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_hol (n : ℕ) : Continuous (hol (G := G) (n := n)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have ht : Continuous (Fin.tail : Links G (n+1) → Links G n) :=
      continuous_pi fun i => continuous_apply i.succ
    exact (continuous_apply 0).mul (ih.comp ht)

omit [IsTopologicalGroup G] in
theorem continuous_represent (n : ℕ) : Continuous (represent (G := G) n) := by
  apply continuous_pi
  intro i
  exact Fin.cases continuous_id (fun _ => continuous_const) i

/-- On a nonempty chain every continuous invariant for tied endpoints comes
from a continuous class function, and every such pullback is invariant. -/
theorem tied_iff_class {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (f : Links G (n+1) → Y) :
    (Continuous f ∧ TiedInvariant f) ↔
      ∃ F : G → Y, Continuous F ∧ IsClass F ∧ ∀ x, f x = F (hol x) := by
  constructor
  · rintro ⟨hf, hi⟩
    let F (g : G) := f (represent n g)
    have hsame (x y : Links G (n+1)) (h : ∃ g, hol y = g * hol x * g⁻¹) : f y = f x := by
      obtain ⟨a, ha, rfl⟩ := (tied_orbit x y).2 h
      exact hi a ha x
    refine ⟨F, hf.comp (continuous_represent n), ?_, fun x => ?_⟩
    · intro g h
      exact hsame _ _ ⟨g, by simp only [hol_represent]⟩
    · exact hsame _ _ ⟨1, by simp only [hol_represent, one_mul, inv_one, mul_one]⟩
  · rintro ⟨F, hF, hc, h⟩
    constructor
    · exact (hF.comp (continuous_hol _)).congr (fun x => (h x).symm)
    · intro a ha x
      rw [h, h, hol_act, ha, hc]

/-- Include group-valued frames at the first and last site. -/
abbrev Framed (G : Type*) (n : ℕ) := Links G n × G × G

def actFramed {n : ℕ} (a : Fin (n+1) → G) (z : Framed G n) : Framed G n :=
  (act a z.1, a 0 * z.2.1, a (Fin.last n) * z.2.2)

def dressed {n : ℕ} (z : Framed G n) := z.2.1⁻¹ * hol z.1 * z.2.2

def relative {n : ℕ} (z : Framed G n) := z.2.1⁻¹ * z.2.2

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem dressed_act {n : ℕ} (a : Fin (n+1) → G) (z : Framed G n) :
    dressed (actFramed a z) = dressed z := by
  simp only [dressed, actFramed, hol_act]
  group

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem framed_free_orbit {n : ℕ} (x y : Framed G n) :
    (∃ a, actFramed a x = y) ↔ dressed y = dressed x := by
  constructor
  · rintro ⟨a, rfl⟩
    exact dressed_act a x
  · intro h
    let l := y.2.1 * x.2.1⁻¹
    let r := y.2.2 * x.2.2⁻¹
    have H : hol y.1 = l * hol x.1 * r⁻¹ := calc
      hol y.1 = y.2.1 * dressed y * y.2.2⁻¹ := by unfold dressed; group
      _ = y.2.1 * dressed x * y.2.2⁻¹ := by rw [h]
      _ = _ := by unfold dressed l r; group
    obtain ⟨a, h0, hn, ha⟩ := (endpoints_iff _ _ _ _).2 H
    exact ⟨a, by simp [actFramed, ha, h0, hn, l, r]⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Under equal endpoint transformations, two frames leave a relative
orientation as well as a dressed ordered product. -/
theorem framed_tied_orbit {n : ℕ} (x y : Framed G n) :
    (∃ a : Fin (n+1) → G, a 0 = a (Fin.last n) ∧ actFramed a x = y) ↔
      (dressed y, relative y) = (dressed x, relative x) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine Prod.ext (dressed_act a x) ?_
    change (a 0 * x.2.1)⁻¹ * (a (Fin.last n) * x.2.2) = x.2.1⁻¹ * x.2.2
    rw [ha]
    group
  · intro h
    obtain ⟨a, ha⟩ := (framed_free_orbit x y).2 (congrArg Prod.fst h)
    subst y
    have hh := congrArg Prod.snd h
    change (a 0 * x.2.1)⁻¹ * (a (Fin.last n) * x.2.2) = x.2.1⁻¹ * x.2.2 at hh
    have he := congrArg (fun w => (a 0 * x.2.1) * w * x.2.2⁻¹) hh
    group at he
    exact ⟨a, he.symm, rfl⟩

theorem continuous_dressed (n : ℕ) : Continuous (dressed (n := n) (G := G)) :=
  ((continuous_snd.fst.inv).mul ((continuous_hol n).comp continuous_fst)).mul continuous_snd.snd

theorem continuous_relative (n : ℕ) : Continuous (relative (n := n) (G := G)) :=
  continuous_snd.fst.inv.mul continuous_snd.snd

/-- A continuous quotient coordinate with a continuous right inverse identifies
all continuous functions that are constant on its fibres. -/
theorem factors_iff {X B Y : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
    (p : X → B) (s : B → X) (hp : Continuous p) (hs : Continuous s) (hps : ∀ b, p (s b) = b)
    (f : X → Y) : (Continuous f ∧ ∀ x y, p x = p y → f x = f y) ↔
      ∃ F : B → Y, Continuous F ∧ ∀ x, f x = F (p x) := by
  constructor
  · rintro ⟨hf, hi⟩
    exact ⟨f ∘ s, hf.comp hs, fun x => hi _ _ (hps _).symm⟩
  · rintro ⟨F, hF, h⟩
    exact ⟨(hF.comp hp).congr (fun x => (h x).symm), fun x y hxy => by rw [h x, h y, hxy]⟩

theorem framed_free_functions {n : ℕ} {Y : Type*} [TopologicalSpace Y] (f : Framed G n → Y) :
    (Continuous f ∧ ∀ a z, f (actFramed a z) = f z) ↔
      ∃ F : G → Y, Continuous F ∧ ∀ z, f z = F (dressed z) := by
  let s (g : G) : Framed G n := (fun _ => 1, 1, g)
  have hc : Continuous s := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  rw [← factors_iff dressed s (continuous_dressed n) hc (fun g => by simp [s, dressed, hol_one])]
  apply and_congr_right
  intro _
  constructor
  · intro h x y he
    obtain ⟨a, rfl⟩ := (framed_free_orbit y x).2 he
    exact h a y
  · exact fun h a z => h _ _ (dressed_act a z)

theorem framed_tied_functions (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    (f : Framed G (n+1) → Y) :
    (Continuous f ∧ ∀ (a : Fin (n+2) → G), a 0 = a (Fin.last (n+1)) → ∀ z,
      f (actFramed a z) = f z) ↔
    ∃ F : G × G → Y, Continuous F ∧ ∀ z, f z = F (dressed z, relative z) := by
  let p (z : Framed G (n+1)) := (dressed z, relative z)
  let s (w : G × G) : Framed G (n+1) := (represent n (w.1 * w.2⁻¹), 1, w.2)
  have hp : Continuous p := (continuous_dressed _).prodMk (continuous_relative _)
  have hs : Continuous s := ((continuous_represent n).comp (continuous_fst.mul continuous_snd.inv)).prodMk
    (continuous_const.prodMk continuous_snd)
  have hps (w : G × G) : p (s w) = w := by simp [p, s, dressed, relative, hol_represent]
  rw [← factors_iff p s hp hs hps]
  apply and_congr_right
  intro _
  constructor
  · intro h x y he
    obtain ⟨a, ha, rfl⟩ := (framed_tied_orbit y x).2 he
    exact h a ha y
  · intro h a ha z
    exact h _ _ ((framed_tied_orbit z _).1 ⟨a, ha, rfl⟩)

/-- Requiring both endpoint transformations to be the identity leaves the entire
ordered product as an invariant. This is the finite-chain condition associated
with a generator that vanishes at both ends. -/
theorem based_iff_product {Y : Type*} [TopologicalSpace Y] (n : ℕ) (f : Links G (n+1) → Y) :
    (Continuous f ∧ ∀ (a : Fin (n+2) → G), a 0 = 1 → a (Fin.last (n+1)) = 1 → ∀ x,
      f (act a x) = f x) ↔ ∃ F : G → Y, Continuous F ∧ ∀ x, f x = F (hol x) := by
  rw [← factors_iff hol (represent n) (continuous_hol _) (continuous_represent n) (hol_represent n)]
  apply and_congr_right
  intro _
  constructor
  · intro h x y he
    obtain ⟨a, h0, hN, hr⟩ := (endpoints_iff y x 1 1).2 (by simpa using he)
    rw [← hr]
    exact h a h0 hN y
  · intro h a h0 hN x
    exact h _ _ (by simp [hol_act, h0, hN])

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- An empty chain has only one link configuration and the two site labels
already denote the same site. The dressed and relative frame coordinates agree. -/
theorem empty_chain (x y : Links G 0) (z : Framed G 0) :
    x = y ∧ hol x = 1 ∧ dressed z = relative z := by
  exact ⟨Subsingleton.elim _ _, rfl, by simp [dressed, relative, hol]⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_220

namespace LeanHEP.Topics.StrongCP.Extensions.T001_220

noncomputable section

abbrev UnitQuaternion := unitary (Quaternion ℝ)
abbrev TraceInterval := Set.Icc (-1 : ℝ) 1

theorem unitQuaternion_mem_iff (q : Quaternion ℝ) :
    q ∈ unitary (Quaternion ℝ) ↔ Quaternion.normSq q = 1 := by
  constructor
  · intro h
    have h' := (Unitary.mem_iff.mp h).1
    rw [Quaternion.star_mul_self] at h'
    exact congrArg QuaternionAlgebra.re h'
  · intro h
    simp [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, h]

theorem unitQuaternion_normSq (x : UnitQuaternion) : Quaternion.normSq x.val = 1 :=
  (unitQuaternion_mem_iff _).1 x.property

def halfTrace (x : UnitQuaternion) : TraceInterval :=
  ⟨x.val.re, by
    have h := unitQuaternion_normSq x
    rw [Quaternion.normSq_def'] at h
    constructor <;> nlinarith [sq_nonneg x.val.imI, sq_nonneg x.val.imJ,
      sq_nonneg x.val.imK, sq_nonneg (x.val.re - 1), sq_nonneg (x.val.re + 1)]⟩

theorem continuous_halfTrace : Continuous halfTrace :=
  (Quaternion.continuous_re.comp continuous_subtypeVal).subtype_mk _

def halfTraceSection (s : TraceInterval) : UnitQuaternion :=
  ⟨⟨s.val, Real.sqrt (1 - s.val ^ 2), 0, 0⟩, by
    apply (unitQuaternion_mem_iff _).2
    have h₁ : 0 ≤ 1 + s.val := by linarith [s.2.1]
    have h : 0 ≤ 1 - s.val ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) h₁]
    simp [Quaternion.normSq_def', Real.sq_sqrt h]⟩

@[simp] theorem halfTrace_section (s : TraceInterval) : halfTrace (halfTraceSection s) = s := rfl

theorem continuous_halfTraceSection : Continuous halfTraceSection := by
  apply Continuous.subtype_mk
  let e : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  have h : Continuous (fun s : TraceInterval =>
      (↑s.val : Quaternion ℝ) + Real.sqrt (1 - s.val ^ 2) • e) :=
    (Quaternion.continuous_coe.comp continuous_subtypeVal).add
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_subtypeVal.pow 2))).smul
        continuous_const)
  convert h using 1
  funext s
  ext <;> simp [e]

theorem isConj_of_quaternion_intertwiner {x y : UnitQuaternion} (w : Quaternion ℝ)
    (hne : w ≠ 0) (h : w * x.val = y.val * w) : IsConj x y := by
  let g : UnitQuaternion := ⟨‖w‖⁻¹ • w, by
    apply (unitQuaternion_mem_iff _).2
    rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self]
    have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    field_simp⟩
  have hg : g * x = y * g := Subtype.ext (by
    change (‖w‖⁻¹ • w) * x.val = y.val * (‖w‖⁻¹ • w)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h])
  exact isConj_iff.mpr ⟨g, by rw [hg, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- Rotate the imaginary vector onto the positive first axis.  On the opposite
axis the usual interpolating quaternion vanishes, and the second axis suffices. -/
theorem isConj_halfTraceSection (x : UnitQuaternion) :
    IsConj x (halfTraceSection (halfTrace x)) := by
  let s := Real.sqrt (1 - x.val.re ^ 2)
  let w : Quaternion ℝ := ⟨s + x.val.imI, 0, x.val.imK, -x.val.imJ⟩
  have hx := unitQuaternion_normSq x
  rw [Quaternion.normSq_def'] at hx
  have hs : s ^ 2 = 1 - x.val.re ^ 2 := Real.sq_sqrt (by
    nlinarith [sq_nonneg x.val.imI, sq_nonneg x.val.imJ, sq_nonneg x.val.imK])
  change IsConj x (halfTraceSection (halfTrace x))
  by_cases hw : w = 0
  · have hi : s + x.val.imI = 0 := congrArg QuaternionAlgebra.re hw
    have hk : x.val.imK = 0 := congrArg QuaternionAlgebra.imJ hw
    have hj : -x.val.imJ = 0 := congrArg QuaternionAlgebra.imK hw
    apply isConj_of_quaternion_intertwiner (⟨0,0,1,0⟩ : Quaternion ℝ)
    · intro he
      have hbad : (1 : ℝ) = 0 := congrArg QuaternionAlgebra.imJ he
      exact one_ne_zero hbad
    · change _ = (⟨x.val.re, s, 0, 0⟩ : Quaternion ℝ) * _
      ext <;> simp <;> linarith
  · apply isConj_of_quaternion_intertwiner w hw
    change w * x.val = (⟨x.val.re, s, 0, 0⟩ : Quaternion ℝ) * w
    ext <;> simp [w] <;> nlinarith

theorem halfTrace_conj (g x : UnitQuaternion) :
    halfTrace (g * x * g⁻¹) = halfTrace x := by
  apply Subtype.ext
  have cyclic (a b : Quaternion ℝ) : (a*b).re = (b*a).re := by
    simp only [Quaternion.re_mul]
    ring
  change ((g * x * g⁻¹).val).re = x.val.re
  rw [mul_assoc, Submonoid.coe_mul, cyclic, ← Submonoid.coe_mul, mul_assoc,
    inv_mul_cancel, mul_one]

theorem isConj_iff_halfTrace_eq (x y : UnitQuaternion) :
    IsConj x y ↔ halfTrace x = halfTrace y := by
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := isConj_iff.mp h
    exact (halfTrace_conj g x).symm
  · intro h
    have hx := isConj_halfTraceSection x
    rw [h] at hx
    exact hx.trans (isConj_halfTraceSection y).symm

theorem continuous_classFunction_factor (f : C(UnitQuaternion, ℂ))
    (hf : ∀ g x : UnitQuaternion, f (g*x*g⁻¹) = f x) :
    ∃! F : C(TraceInterval, ℂ), ∀ x, F (halfTrace x) = f x := by
  refine ⟨f.comp ⟨halfTraceSection, continuous_halfTraceSection⟩, ?_, ?_⟩
  · intro x
    obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_halfTraceSection x)
    change f (halfTraceSection (halfTrace x)) = f x
    rw [← hg, hf]
  · intro F hF
    ext s
    exact hF (halfTraceSection s)

end
end LeanHEP.Topics.StrongCP.Extensions.T001_220

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_220

/-- The complex two-dimensional representation of the Hamilton quaternions. -/
def matrixRep (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

theorem matrixRep_one : matrixRep 1 = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrixRep]

theorem matrixRep_mul (q r : Quaternion ℝ) : matrixRep (q*r) = matrixRep q * matrixRep r := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrixRep, Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem matrixRep_star (q : Quaternion ℝ) : matrixRep (star q) = star (matrixRep q) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrixRep]

theorem matrixRep_det (q : Quaternion ℝ) : (matrixRep q).det = Complex.ofReal (Quaternion.normSq q) := by
  rw [Quaternion.normSq_def']
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [matrixRep, Matrix.det_fin_two, Complex.mul_re]
    ring
  · rw [Complex.ofReal_im]
    simp [matrixRep, Matrix.det_fin_two, Complex.mul_im]
    ring

/-- Reading the real and imaginary parts of the first row recovers the quaternion. -/
def matrixFirstRow (A : Matrix (Fin 2) (Fin 2) ℂ) : Quaternion ℝ :=
  ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩

theorem matrixFirstRow_rep (q : Quaternion ℝ) : matrixFirstRow (matrixRep q) = q := rfl

theorem matrixRep_injective : Function.Injective matrixRep :=
  Function.LeftInverse.injective matrixFirstRow_rep

theorem matrixRep_mem (q : unitary (Quaternion ℝ)) :
    matrixRep q.val ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · rw [← matrixRep_star, ← matrixRep_mul, q.property.2, matrixRep_one]
  · have hn : Quaternion.normSq q.val = 1 := by
      rw [Quaternion.normSq_def, q.property.2]
      rfl
    rw [matrixRep_det, hn, Complex.ofReal_one]

/-- Every special unitary matrix of size two is determined by its first row. -/
theorem matrixRep_firstRow (A : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    matrixRep (matrixFirstRow A.val) = A.val := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp A.property
  have ha : A.val.adjugate = star A.val :=
    Matrix.right_inv_eq_left_inv (by rw [Matrix.mul_adjugate, hd, one_smul]) hu.1
  rw [Matrix.adjugate_fin_two] at ha
  have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) ha
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) ha
  change A.val 1 1 = star (A.val 0 0) at h₀
  change -A.val 1 0 = star (A.val 0 1) at h₁
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · refine Eq.trans ?_ (neg_eq_iff_eq_neg.mp h₁).symm
    apply Complex.ext <;> simp [matrixRep, matrixFirstRow]
  · exact h₀.symm

theorem matrixFirstRow_mem (A : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    matrixFirstRow A.val ∈ unitary (Quaternion ℝ) := by
  constructor <;> apply matrixRep_injective
  · rw [matrixRep_mul, matrixRep_star, matrixRep_firstRow, matrixRep_one]
    exact A.property.1.1
  · rw [matrixRep_mul, matrixRep_star, matrixRep_firstRow, matrixRep_one]
    exact A.property.1.2

/-- Unit Hamilton quaternions in their defining complex matrix representation. -/
def matrixSU2Equiv : unitary (Quaternion ℝ) ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun q := ⟨matrixRep q.val, matrixRep_mem q⟩
  invFun A := ⟨matrixFirstRow A.val, matrixFirstRow_mem A⟩
  left_inv q := Subtype.ext (matrixFirstRow_rep q.val)
  right_inv A := Subtype.ext (matrixRep_firstRow A)
  map_mul' q r := Subtype.ext (matrixRep_mul q.val r.val)

theorem matrixRep_continuous : Continuous matrixRep := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      (Quaternion.continuous_re.prodMk Quaternion.continuous_imI)
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      (Quaternion.continuous_imJ.prodMk Quaternion.continuous_imK)
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      (Quaternion.continuous_imJ.neg.prodMk Quaternion.continuous_imK)
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      (Quaternion.continuous_re.prodMk Quaternion.continuous_imI.neg)

theorem matrixFirstRow_continuous : Continuous matrixFirstRow := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Quaternion ℝ :=
    { toFun := matrixFirstRow
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r A
        apply Quaternion.ext <;> simp [matrixFirstRow, Matrix.smul_apply] }
  exact L.continuous_of_finiteDimensional

/-- The matrix identification and its first-row inverse are continuous. -/
def matrixSU2Homeomorph : unitary (Quaternion ℝ) ≃ₜ Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toEquiv := matrixSU2Equiv.toEquiv
  continuous_toFun := (matrixRep_continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (matrixFirstRow_continuous.comp continuous_subtypeVal).subtype_mk _

end LeanHEP.Topics.StrongCP.Extensions.T001_220

namespace LeanHEP.Topics.StrongCP.Extensions.T001_220

noncomputable section
open Polynomial Polynomial.Chebyshev
open T001_221

/-- The unit quaternion cos(t/2) + eᵤ sin(t/2) for axis u. -/
def axisRotation (u : Fin 3) (t : ℝ) : Quaternion ℝ :=
  let c := Real.cos (t/2)
  let s := Real.sin (t/2)
  ![⟨c,s,0,0⟩, ⟨c,0,s,0⟩, ⟨c,0,0,s⟩] u

theorem axisRotation_unit (u : Fin 3) (t : ℝ) :
    Quaternion.normSq (axisRotation u t) = 1 := by
  fin_cases u <;> simp [axisRotation, Quaternion.normSq_def']

/-- The imaginary quaternion coordinate selected by the rotation axis. -/
def axisComponent (q : Quaternion ℝ) (u : Fin 3) : ℝ := ![q.imI, q.imJ, q.imK] u

theorem quaternion_re_cyclic (a b : Quaternion ℝ) : (a*b).re = (b*a).re := by
  simp only [Quaternion.re_mul]
  ring

/-- After one link is rotated, the normalized trace of the ordered product depends
on the real part and one imaginary coordinate of the cyclically reordered product. -/
theorem rotation_halftrace (a b : Quaternion ℝ) (u : Fin 3) (t : ℝ) :
    (a * axisRotation u t * b).re =
      Real.cos (t/2) * (b*a).re - Real.sin (t/2) * axisComponent (b*a) u := by
  rw [mul_assoc, quaternion_re_cyclic a, mul_assoc]
  fin_cases u <;> simp [axisRotation, axisComponent, sub_eq_add_neg]

/-- Second derivative of a polynomial on one rotation through the identity. -/
theorem polynomial_trig_second (p : ℝ[X]) (x y : ℝ) :
    deriv (deriv (fun t : ℝ => p.eval (Real.cos (t/2)*x - Real.sin (t/2)*y))) 0 =
      (p.derivative.derivative.eval x * y^2 - p.derivative.eval x * x)/4 := by
  let z := fun t : ℝ => Real.cos (t/2)*x - Real.sin (t/2)*y
  let v := fun t : ℝ => (-Real.sin (t/2)*(1/2))*x - (Real.cos (t/2)*(1/2))*y
  have hr (t : ℝ) : HasDerivAt (fun s : ℝ => s/2) (1/2) t := (hasDerivAt_id t).div_const 2
  have hz (t : ℝ) : HasDerivAt z (v t) t :=
    (((hr t).cos).mul_const x).sub (((hr t).sin).mul_const y)
  have hv : HasDerivAt v ((-x)/4) 0 := by
    convert (((((hr 0).sin).neg.mul_const (1/2)).mul_const x).sub
      ((((hr 0).cos).mul_const (1/2)).mul_const y)) using 1
    simp
    ring
  have hp : deriv (fun t => p.eval (z t)) = fun t => p.derivative.eval (z t) * v t := by
    funext t
    exact ((p.hasDerivAt (z t)).comp t (hz t)).deriv
  change deriv (deriv (fun t => p.eval (z t))) 0 = _
  rw [hp]
  apply ((((p.derivative.hasDerivAt (z 0)).comp 0 (hz 0)).mul hv).deriv).trans
  simp [z, v]
  ring

/-- At any cut of the chain the three link derivatives give the one-link
radial Casimir. Only the unit norm of the total product enters. -/
theorem cut_casimir (κ : ℝ) (p : ℝ[X]) (a b : Quaternion ℝ)
    (hab : Quaternion.normSq (a * b) = 1) :
    -κ * (∑ u : Fin 3,
      deriv (deriv (fun t : ℝ => p.eval (a * axisRotation u t * b).re)) 0) =
      radial κ p (a*b).re := by
  simp_rw [rotation_halftrace, polynomial_trig_second]
  rw [quaternion_re_cyclic a b, Fin.sum_univ_three]
  have h : Quaternion.normSq (b*a) = 1 := by simpa [map_mul, mul_comm] using hab
  rw [Quaternion.normSq_def'] at h
  change -κ * (((p.derivative.derivative.eval (b*a).re * (b*a).imI^2 -
    p.derivative.eval (b*a).re * (b*a).re)/4 +
    (p.derivative.derivative.eval (b*a).re * (b*a).imJ^2 -
    p.derivative.eval (b*a).re * (b*a).re)/4) +
    (p.derivative.derivative.eval (b*a).re * (b*a).imK^2 -
    p.derivative.eval (b*a).re * (b*a).re)/4) = _
  unfold radial
  linear_combination (norm := ring_nf) (-κ/4 * p.derivative.derivative.eval (b*a).re) * h

/-- Changing just the indicated link by left multiplication. -/
def movedLinks (L : List (Quaternion ℝ)) (k : Fin L.length) (u : Fin 3) (t : ℝ) :
    List (Quaternion ℝ) :=
  L.take k ++ (axisRotation u t * L[k.val]) :: L.drop (k.val + 1)

theorem movedLinks_prod (L : List (Quaternion ℝ)) (k : Fin L.length) (u : Fin 3) (t : ℝ) :
    (movedLinks L k u t).prod = (L.take k).prod * axisRotation u t * (L.drop k).prod := by
  unfold movedLinks
  rw [List.drop_eq_getElem_cons (l := L) (i := k.val) k.isLt]
  simp only [List.prod_append, List.prod_cons, mul_assoc]

/-- Sum of the three second derivatives generated by left multiplication at
every link, weighted by −κ. -/
def chainKinetic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : ℝ) (F : List (Quaternion ℝ) → V) (L : List (Quaternion ℝ)) : V :=
  ∑ k : Fin L.length, (-κ) • ∑ u : Fin 3,
    deriv (deriv (fun t : ℝ => F (movedLinks L k u t))) 0

theorem chainKinetic_constant {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : ℝ) (c : V) (L : List (Quaternion ℝ)) :
    chainKinetic κ (fun _ => c) L = 0 := by simp [chainKinetic]

theorem chainKinetic_nil {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : ℝ) (F : List (Quaternion ℝ) → V) : chainKinetic κ F [] = 0 := by
  simp [chainKinetic]

/-- Every list of physical links has unit-norm ordered product. -/
theorem normSq_unitary_list (L : List (unitary (Quaternion ℝ))) :
    Quaternion.normSq (L.map (fun q : unitary (Quaternion ℝ) => (q : Quaternion ℝ))).prod = 1 := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have hq : Quaternion.normSq (q : Quaternion ℝ) = 1 := by
      have h := congrArg QuaternionAlgebra.re q.property.2
      exact h
    simp only [List.map_cons, List.prod_cons, map_mul, hq, ih, mul_one]

theorem chainKinetic_polynomial (κ : ℝ) (p : ℝ[X]) (L : List (Quaternion ℝ))
    (hL : Quaternion.normSq L.prod = 1) :
    chainKinetic κ (fun M => p.eval M.prod.re) L = (L.length : ℝ) * radial κ p L.prod.re := by
  have hcut (k : Fin L.length) : (L.take k).prod * (L.drop k).prod = L.prod := by
    rw [← List.prod_append, List.take_append_drop]
  unfold chainKinetic
  simp_rw [movedLinks_prod, smul_eq_mul]
  calc
    _ = ∑ _k : Fin L.length, radial κ p L.prod.re := by
      apply Finset.sum_congr rfl
      intro k _
      rw [cut_casimir κ p _ _ (by rwa [hcut]), hcut]
    _ = _ := by simp

theorem chainKinetic_character (κ : ℝ) (n : ℕ) (L : List (Quaternion ℝ))
    (hL : Quaternion.normSq L.prod = 1) :
    chainKinetic κ (fun M => character n M.prod.re) L =
      energy (L.length * κ) n * character n L.prod.re := by
  rw [show (fun M : List (Quaternion ℝ) => character n M.prod.re) =
    (fun M => (U ℝ n).eval M.prod.re) from rfl, chainKinetic_polynomial κ _ _ hL, radial_character]
  unfold energy
  ring

/-- Taking derivatives along smooth real curves commutes with the inclusion
of real functions into complex functions. -/
theorem second_ofReal (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    deriv (deriv (fun t : ℝ => (f t : ℂ))) (0 : ℝ) =
      Complex.ofReal (deriv (deriv f) (0 : ℝ)) := by
  have h₁ : deriv (fun t : ℝ => (f t : ℂ)) = fun t => Complex.ofReal (deriv f t) := by
    funext t
    exact ((hf.differentiable (by simp) t).hasDerivAt.ofReal_comp).deriv
  rw [h₁]
  exact ((hf.differentiable_deriv_two 0).hasDerivAt.ofReal_comp).deriv

theorem chainKinetic_complex_character (κ : ℝ) (n : ℕ) (L : List (Quaternion ℝ))
    (hL : Quaternion.normSq L.prod = 1) :
    chainKinetic κ (fun M => (character n M.prod.re : ℂ)) L =
      (energy (L.length * κ) n : ℂ) * (character n L.prod.re : ℂ) := by
  rw [← Complex.ofReal_mul, ← chainKinetic_character κ n L hL]
  unfold chainKinetic
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply second_ofReal
  simp_rw [movedLinks_prod, rotation_halftrace, character]
  have hp : ContDiff ℝ 2 (fun x : ℝ => (U ℝ n).eval x) := by
    simpa using (U ℝ n).contDiff_aeval (𝕜 := ℝ) 2
  apply hp.comp
  fun_prop

/-- A nonzero normalizable state of the regular diagonal closure on class
Peter–Weyl coefficients, without a central parity restriction. -/
def ChainLevel (N : ℕ) (κ E : ℝ) : Prop :=
  ∃ a : Coeff, InDomain (N*κ) a ∧ (∃ n, a n ≠ 0) ∧
    ∀ n, hamiltonian (N*κ) a n = (E : ℂ) * a n

theorem chain_levels (N : ℕ) (κ E : ℝ) :
    ChainLevel N κ E ↔ ∃ n : ℕ, E = N * κ * ((n:ℝ)/2) * ((n:ℝ)/2 + 1) := by
  have he (n : ℕ) : energy (N*κ) n = N*κ*((n:ℝ)/2)*((n:ℝ)/2+1) := by
    unfold energy
    ring
  constructor
  · rintro ⟨a, _, ⟨n, hn⟩, h⟩
    exact ⟨n, (Complex.ofReal_inj.mp (mul_right_cancel₀ hn (h n))).symm.trans (he n)⟩
  · rintro ⟨m, hm⟩
    rw [← he] at hm
    subst E
    refine ⟨_, single_in_domain _ m, ⟨m, by simp⟩, ?_⟩
    intro n
    by_cases h : n = m <;> simp [hamiltonian, h]

/-- In the Haar class space, existence of a nonzero eigenfunction in the
diagonal operator domain agrees with the coefficient condition. -/
theorem chain_level_iff_class_eigenfunction (B : CharacterBasis) (N : ℕ) (κ E : ℝ) :
    ChainLevel N κ E ↔ ∃ f : ClassSpace, f ≠ 0 ∧ InDomain (N*κ) (B.basis.repr f) ∧
      ∀ n, hamiltonian (N*κ) (B.basis.repr f) n = (E : ℂ) * B.basis.repr f n := by
  constructor
  · rintro ⟨a, hd, hn, hE⟩
    obtain ⟨f, hf, _⟩ := (coefficients_realized B a).mp hd.1
    refine ⟨f, ?_, ?_, ?_⟩
    · rintro rfl
      obtain ⟨n, hn⟩ := hn
      exact hn (by rw [← hf]; simp)
    · rwa [hf]
    · simpa only [hf] using hE
  · rintro ⟨f, hf, hd, hE⟩
    refine ⟨_, hd, ?_, hE⟩
    by_contra! hz
    apply hf
    apply B.basis.repr.injective
    rw [map_zero]
    exact lp.ext (funext hz)

/-- In the complete class-character basis every eigenstate at positive scale
is a scalar multiple of the unique character with that energy. -/
theorem chain_simple_level (B : CharacterBasis) {N : ℕ} (hN : 0 < N)
    {κ : ℝ} (hκ : 0 < κ) (f : ClassSpace) (m : ℕ)
    (hf : ∀ n, hamiltonian (N*κ) (B.basis.repr f) n =
      (energy (N*κ) m : ℂ) * B.basis.repr f n) :
    f = (B.basis.repr f m) • B.basis m := by
  have hscale : 0 < (N:ℝ)*κ := mul_pos (by exact_mod_cast hN) hκ
  have hs := eigenvector_single hscale hf
  apply B.basis.repr.injective
  apply lp.ext
  funext n
  rw [map_smul]
  by_cases hn : n = m <;> simp [hs n, hn, B.basis.repr_self, lp.single_apply]

theorem chain_zero_scale (N : ℕ) (κ : ℝ) (h : (N:ℝ)*κ = 0) :
    (∀ a : Coeff, hamiltonian (N*κ) a = 0) ∧ (∀ E, ChainLevel N κ E ↔ E = 0) := by
  constructor
  · intro a
    funext n
    simp [hamiltonian, h, energy]
  · intro E
    simp [chain_levels, h]

end
end LeanHEP.Topics.StrongCP.Extensions.T001_220

namespace LeanHEP.Topics.StrongCP.Extensions.T001_220
open T001_221 Polynomial Polynomial.Chebyshev
noncomputable section

/-- Write a tuple of unit quaternion links as the ordered list used in the
differential operator. -/
def quaternionLinks {n : ℕ} (x : Links (unitary (Quaternion ℝ)) n) :=
  (List.ofFn x).map (fun q : unitary (Quaternion ℝ) => (q : Quaternion ℝ))

theorem length_quaternionLinks {n : ℕ} (x : Links (unitary (Quaternion ℝ)) n) :
    (quaternionLinks x).length = n := by simp [quaternionLinks]

theorem prod_quaternionLinks {n : ℕ} (x : Links (unitary (Quaternion ℝ)) n) :
    (quaternionLinks x).prod = (hol (G := unitary (Quaternion ℝ)) x : Quaternion ℝ) := by
  induction n with
  | zero => simp [quaternionLinks, hol]
  | succ n ih =>
    rw [quaternionLinks, List.ofFn_succ, List.map_cons, List.prod_cons, hol]
    change (x 0 : Quaternion ℝ) * (quaternionLinks (Fin.tail x)).prod = _
    rw [ih]
    rfl

theorem su2_link_character {N : ℕ} (x : Links (unitary (Quaternion ℝ)) N) (κ : ℝ) (n : ℕ) :
    chainKinetic κ (fun L => character n L.prod.re) (quaternionLinks x) =
      energy (N * κ) n * character n (hol (G := unitary (Quaternion ℝ)) x : Quaternion ℝ).re := by
  have h : Quaternion.normSq (quaternionLinks x).prod = 1 := normSq_unitary_list (List.ofFn x)
  rw [chainKinetic_character κ n (quaternionLinks x) h, length_quaternionLinks, prod_quaternionLinks]

/-- At fixed endpoint frames, translated characters satisfy the link eigenvalue equation.
Here the two multipliers can absorb an arbitrary fixed group translation or an
inverse frame. The kinetic energy differentiates link variables only. -/
theorem dressed_link_character {N : ℕ} (x : Links (unitary (Quaternion ℝ)) N)
    (r s : unitary (Quaternion ℝ)) (κ : ℝ) (n : ℕ) :
    chainKinetic κ (fun L => character n ((r : Quaternion ℝ) * L.prod * s).re) (quaternionLinks x) =
      energy (N * κ) n * character n ((r : Quaternion ℝ) * (hol (G := unitary (Quaternion ℝ)) x : Quaternion ℝ) * s).re := by
  let L := quaternionLinks x
  let W := (r : Quaternion ℝ) * L.prod * (s : Quaternion ℝ)
  have he (k : Fin L.length) :
      ((r : Quaternion ℝ) * (L.take k).prod) * ((L.drop k).prod * (s : Quaternion ℝ)) = W := by
    simp only [W, mul_assoc]
    rw [← mul_assoc (L.take k).prod, ← List.prod_append, List.take_append_drop]
  have hw : Quaternion.normSq W = 1 := by
    change Quaternion.normSq ((r : Quaternion ℝ) * (quaternionLinks x).prod * (s : Quaternion ℝ)) = 1
    have hr : Quaternion.normSq (r : Quaternion ℝ) = 1 := by simpa using normSq_unitary_list [r]
    have hs : Quaternion.normSq (s : Quaternion ℝ) = 1 := by simpa using normSq_unitary_list [s]
    have hl : Quaternion.normSq (quaternionLinks x).prod = 1 := normSq_unitary_list _
    rw [map_mul, map_mul, hr, hs, hl, one_mul, one_mul]
  have hm (k : Fin L.length) (u : Fin 3) (t : ℝ) :
      (r : Quaternion ℝ) * (movedLinks L k u t).prod * s =
      ((r : Quaternion ℝ) * (L.take k).prod) * axisRotation u t * ((L.drop k).prod * (s : Quaternion ℝ)) := by
    rw [movedLinks_prod]
    simp only [mul_assoc]
  change chainKinetic κ (fun M => character n ((r : Quaternion ℝ) * M.prod * s).re) L = _
  unfold chainKinetic
  simp_rw [hm, smul_eq_mul, character]
  calc
    _ = ∑ _k : Fin L.length, radial κ (U ℝ n) W.re := by
      apply Finset.sum_congr rfl
      intro k _
      rw [cut_casimir κ _ _ _ (by rwa [he]), he]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, radial_character]
      rw [show L.length = N from length_quaternionLinks x]
      change (N : ℝ) * (energy κ n * character n ((r : Quaternion ℝ) * (quaternionLinks x).prod * s).re) = _
      rw [prod_quaternionLinks]
      unfold energy character
      ring

/-- With both frames retained, any observable of their relative orientation
alone has zero link energy at fixed frames. -/
theorem spectator_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} (x : Links (unitary (Quaternion ℝ)) N) (r s : unitary (Quaternion ℝ))
    (b : unitary (Quaternion ℝ) → V) (κ : ℝ) :
    chainKinetic κ (fun _ => b (r⁻¹ * s)) (quaternionLinks x) = 0 := chainKinetic_constant _ _ _

end
end LeanHEP.Topics.StrongCP.Extensions.T001_220

namespace LeanHEP.Topics.StrongCP.Extensions.T001_220
noncomputable section

/-- The subspace topology on unit quaternions is compatible with multiplication
and with inversion by quaternion conjugation. -/
theorem unitQuaternionTopologicalGroup : IsTopologicalGroup UnitQuaternion where
  continuous_mul := continuous_mul
  continuous_inv := continuous_subtypeVal.star.subtype_mk _

/-- On a nonempty SU(2) chain, the normalized real trace of the ordered
product separates the orbits for equal endpoint transformations. -/
theorem tied_trace_orbit (n : ℕ) (x y : Links UnitQuaternion (n+1)) :
    (∃ a : Fin (n+2) → UnitQuaternion, a 0 = a (Fin.last (n+1)) ∧ act a x = y) ↔
      halfTrace (hol x) = halfTrace (hol y) := by
  rw [tied_orbit, ← isConj_iff_halfTrace_eq, isConj_iff]
  exact exists_congr fun _ => eq_comm

/-- For tied endpoints, the continuous complex invariant functions are precisely the pullbacks of
continuous functions on the closed interval of normalized traces. Both central
products, of traces −1 and 1, are included. -/
theorem su2_tied_continuous (n : ℕ) (f : Links UnitQuaternion (n+1) → ℂ) :
    (Continuous f ∧ TiedInvariant f) ↔
      ∃ F : C(TraceInterval, ℂ), ∀ x, f x = F (halfTrace (hol x)) := by
  let _ := unitQuaternionTopologicalGroup
  constructor
  · intro h
    obtain ⟨g, hg, hc, he⟩ := (tied_iff_class n f).1 h
    obtain ⟨F, hF, _⟩ := continuous_classFunction_factor ⟨g, hg⟩ hc
    exact ⟨F, fun x => (he x).trans (hF (hol x)).symm⟩
  · rintro ⟨F, hf⟩
    exact (tied_iff_class n f).2 ⟨fun g => F (halfTrace g), F.continuous.comp continuous_halfTrace,
      fun g h => congrArg F (halfTrace_conj g h), hf⟩

end
end LeanHEP.Topics.StrongCP.Extensions.T001_220

namespace LeanHEP.Topics.StrongCP.Extensions.T001_220

noncomputable section
open T001_221

/-- The axis rotations lie in the group at every value of the path parameter. -/
def axisUnit (u : Fin 3) (t : ℝ) : UnitQuaternion :=
  ⟨axisRotation u t, (unitQuaternion_mem_iff _).2 (axisRotation_unit u t)⟩

/-- The differentiated paths change a single link, within the original
configuration space with fixed length and unit-norm links. -/
def turnLink {N : ℕ} (x : Links UnitQuaternion N) (i : Fin N) (u : Fin 3) (t : ℝ) :
    Links UnitQuaternion N := Function.update x i (axisUnit u t * x i)

def intrinsicKinetic {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : ℝ) (f : Links UnitQuaternion N → V) (x : Links UnitQuaternion N) : V :=
  ∑ i : Fin N, (-κ) • ∑ u : Fin 3, deriv (deriv (fun t : ℝ => f (turnLink x i u t))) 0

theorem intrinsic_free_energy {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : ℝ) (f : Links UnitQuaternion N → V) (hf : FreeInvariant f)
    (x : Links UnitQuaternion N) : intrinsicKinetic κ f x = 0 := by
  obtain ⟨c, hc⟩ := (free_iff_constant f).mp hf
  simp [intrinsicKinetic, hc]

/-- Every nonzero eigenfunction with unrestricted endpoint transformations
has energy zero, and this value is attained. -/
theorem intrinsic_free_levels (N : ℕ) (κ E : ℝ) :
    (∃ f : Links UnitQuaternion N → ℂ, FreeInvariant f ∧ (∃ x, f x ≠ 0) ∧
      ∀ x, intrinsicKinetic κ f x = (E : ℂ) * f x) ↔ E = 0 := by
  constructor
  · rintro ⟨f, hf, ⟨x, hx⟩, hE⟩
    have he := hE x
    rw [intrinsic_free_energy κ f hf] at he
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hx)
  · rintro rfl
    exact ⟨fun _ => 1, fun _ _ => rfl, ⟨fun _ => 1, one_ne_zero⟩,
      fun x => by simp [intrinsicKinetic]⟩

/-- A chain fixed at length zero has no terms in its kinetic operator. -/
theorem intrinsic_empty_energy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : ℝ) (f : Links UnitQuaternion 0 → V) (x : Links UnitQuaternion 0) :
    intrinsicKinetic κ f x = 0 := by simp [intrinsicKinetic]

theorem quaternionLinks_turn {N : ℕ} (x : Links UnitQuaternion N) (i : Fin N) (u : Fin 3) (t : ℝ) :
    quaternionLinks (turnLink x i u t) =
      movedLinks (quaternionLinks x) (Fin.cast (length_quaternionLinks x).symm i) u t := by
  rw [movedLinks, ← List.set_eq_take_cons_drop _ (Fin.cast (length_quaternionLinks x).symm i).isLt]
  apply List.ext_getElem
  · simp [length_quaternionLinks]
  · intro j hj₁ hj₂
    have hj : j < N := by simpa only [length_quaternionLinks] using hj₁
    change (quaternionLinks (turnLink x i u t))[j] =
      ((quaternionLinks x).set i.val (axisRotation u t * (quaternionLinks x)[i.val]'(by
        rw [length_quaternionLinks]; exact i.isLt)))[j]
    by_cases h : j = i.val
    · subst j
      simp [quaternionLinks, turnLink, axisUnit]
    · have h' : (⟨j,hj⟩ : Fin N) ≠ i := fun e => h (congrArg Fin.val e)
      simp [quaternionLinks, Ne.symm h, turnLink, Function.update_of_ne h']

/-- For any extension of the wavefunction to lists of quaternions, the
ambient calculation restricts to the intrinsic operator on the chain. -/
theorem intrinsic_restrict {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : ℝ) (F : List (Quaternion ℝ) → V) (x : Links UnitQuaternion N) :
    intrinsicKinetic κ (fun y => F (quaternionLinks y)) x = chainKinetic κ F (quaternionLinks x) := by
  unfold intrinsicKinetic chainKinetic
  simp_rw [quaternionLinks_turn]
  exact (finCongr (length_quaternionLinks x).symm).sum_comp
    (fun k : Fin (quaternionLinks x).length => (-κ) • ∑ u : Fin 3,
      deriv (deriv (fun t : ℝ => F (movedLinks (quaternionLinks x) k u t))) 0)

/-- The kinetic energy of a character on the fixed, group-valued chain. -/
theorem intrinsic_character_energy {N : ℕ} (κ : ℝ) (n : ℕ) (x : Links UnitQuaternion N) :
    intrinsicKinetic κ (fun y => (character n (hol y).val.re : ℂ)) x =
      (energy (N*κ) n : ℂ) * (character n (hol x).val.re : ℂ) := by
  have hL : Quaternion.normSq (quaternionLinks x).prod = 1 := normSq_unitary_list _
  simp_rw [← prod_quaternionLinks]
  rw [intrinsic_restrict κ (fun M => (character n M.prod.re : ℂ)) x,
    chainKinetic_complex_character κ n _ hL, length_quaternionLinks]

end
end LeanHEP.Topics.StrongCP.Extensions.T001_220

namespace LeanHEP.Topics.StrongCP.Extensions.T001_220

noncomputable section
open T001_221

/-! ### The regular coefficient space for marked endpoints

The spin-`n/2` matrix coefficients carry two indices ranging from 1 to
`n+1`. We compute the point spectrum in these coordinates. To interpret it
on the full Haar space of a dressed product requires the regular Peter–Weyl
identification, including the Casimir action on its matrix coefficients.
The multiplicity space `V` is scalar for one product. For an additional
relative frame it is the Hilbert space of that frame. In this calculation
the Hamiltonian differentiates only the links.
-/

abbrev MarkedEntry (n : ℕ) := Fin (n+1) × Fin (n+1)

abbrev MarkedCoefficients (V : Type*) := (n : ℕ) → MarkedEntry n → V

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Sum of the squared norms of all entries, grouped into finite spin blocks. -/
def MarkedSummable (a : MarkedCoefficients V) : Prop :=
  Summable (fun n => ∑ i : MarkedEntry n, ‖a n i‖ ^ 2)

/-- Diagonal link-only action with scale `s = N * κ`. -/
def markedAction (s : ℝ) (a : MarkedCoefficients V) : MarkedCoefficients V :=
  fun n i => (energy s n : ℂ) • a n i

def MarkedDomain (s : ℝ) (a : MarkedCoefficients V) : Prop :=
  MarkedSummable a ∧ MarkedSummable (markedAction s a)

/-- Solutions of the diagonal equation. At positive scale every solution
at a spin energy is automatically in the regular operator domain. -/
def markedSolutions (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s E : ℝ) : Submodule ℂ (MarkedCoefficients V) where
  carrier := {a | ∀ n i, (energy s n : ℂ) • a n i = (E : ℂ) • a n i}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb n i
    change _ • (a n i + b n i) = _ • (a n i + b n i)
    rw [smul_add, smul_add, ha n i, hb n i]
  smul_mem' := by
    intro z a ha n i
    change _ • (z • a n i) = _ • (z • a n i)
    rw [smul_comm _ z, smul_comm _ z, ha n i]

theorem markedDomain_of_support {s : ℝ} {a : MarkedCoefficients V} (m : ℕ)
    (ha : ∀ n, n ≠ m → a n = 0) : MarkedDomain s a := by
  constructor <;> apply summable_of_ne_finset_zero (s := {m}) <;>
    intro n hn <;> simp only [Finset.mem_singleton] at hn <;>
    simp [markedAction, ha n hn]

theorem markedSolution_support {s : ℝ} (hs : 0 < s) {m : ℕ} {a : MarkedCoefficients V}
    (ha : a ∈ markedSolutions V s (energy s m)) {n : ℕ} (hn : n ≠ m) : a n = 0 := by
  funext i
  change a n i = 0
  by_contra h
  exact hn ((energy_strictMono hs).injective (Complex.ofReal_inj.mp
    (smul_left_injective ℂ h (ha n i))))

theorem markedSolutions_in_domain {s : ℝ} (hs : 0 < s) {m : ℕ}
    {a : MarkedCoefficients V} (ha : a ∈ markedSolutions V s (energy s m)) :
    MarkedDomain s a :=
  markedDomain_of_support m fun _ hn => markedSolution_support hs ha hn

theorem markedSingle_solution (s : ℝ) (m : ℕ) (b : MarkedEntry m → V) :
    Pi.single m b ∈ markedSolutions V s (energy s m) := by
  intro n i
  by_cases hn : n = m
  · subst n
    rfl
  · simp [Pi.single_eq_of_ne hn]

/-- For a nontrivial coefficient space V, all real eigenvalues of nonzero
states in the regular domain, including the collapsed spectrum at scale zero. -/
theorem marked_levels [Nontrivial V] (s E : ℝ) :
    (∃ a : MarkedCoefficients V, MarkedDomain s a ∧ a ≠ 0 ∧ a ∈ markedSolutions V s E)
      ↔ ∃ n : ℕ, E = energy s n := by
  classical
  constructor
  · rintro ⟨a, _, ha, he⟩
    obtain ⟨n, i, hi⟩ : ∃ n i, a n i ≠ 0 := by
      by_contra! h
      exact ha (funext fun n => funext (h n))
    exact ⟨n, (Complex.ofReal_inj.mp (smul_left_injective ℂ hi (he n i))).symm⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let b : MarkedEntry m → V := fun _ => v
    refine ⟨Pi.single m b, markedDomain_of_support m (fun n hn => Pi.single_eq_of_ne hn _),
      ?_, markedSingle_solution s m b⟩
    intro h
    have := congrArg (fun a : MarkedCoefficients V => a m (0,0)) h
    exact hv (by simpa [b] using this)

/-- For a nontrivial coefficient space V, the point spectrum over the complex scalar field consists of the same
real energies. This statement uses the operator directly on its domain. -/
theorem marked_complex_levels [Nontrivial V] (s : ℝ) (z : ℂ) :
    (∃ a : MarkedCoefficients V, MarkedDomain s a ∧ a ≠ 0 ∧ markedAction s a = z • a)
      ↔ ∃ n : ℕ, z = (energy s n : ℂ) := by
  constructor
  · rintro ⟨a, _, ha, he⟩
    obtain ⟨n, i, hi⟩ : ∃ n i, a n i ≠ 0 := by
      by_contra! h
      exact ha (funext fun n => funext (h n))
    exact ⟨n, (smul_left_injective ℂ hi (congrFun (congrFun he n) i)).symm⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨a, hd, ha, he⟩ := (marked_levels (V := V) s (energy s n)).2 ⟨n, rfl⟩
    exact ⟨a, hd, ha, funext fun m => funext (he m)⟩

/-- At positive scale, evaluation at spin `m/2` and extension by zero are inverse linear maps. -/
def markedBlockEquiv {s : ℝ} (hs : 0 < s) (m : ℕ) :
    markedSolutions V s (energy s m) ≃ₗ[ℂ] (MarkedEntry m → V) where
  toFun a := a.val m
  invFun b := ⟨Pi.single m b, markedSingle_solution s m b⟩
  left_inv a := by
    apply Subtype.ext
    funext n
    change (Pi.single m (a.val m) : MarkedCoefficients V) n = a.val n
    by_cases hn : n = m
    · subst n
      simp
    · rw [Pi.single_eq_of_ne hn, markedSolution_support hs a.property hn]
  right_inv b := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem marked_block_dimension {s : ℝ} (hs : 0 < s) (m : ℕ) :
    Module.finrank ℂ (markedSolutions ℂ s (energy s m)) = (m+1)^2 := by
  rw [(markedBlockEquiv (V := ℂ) hs m).finrank_eq]
  simp [MarkedEntry, pow_two]

/-- At positive scale, when a second group coordinate survives, the link-only zero eigenspace
is a copy of the complete spectator coefficient space. -/
def markedSpectatorZeroEquiv {s : ℝ} (hs : 0 < s) :
    markedSolutions V s 0 ≃ₗ[ℂ] V := by
  letI : Unique (MarkedEntry 0) := {
    default := (0, 0)
    uniq := by
      rintro ⟨i, j⟩
      exact Prod.ext (Fin.eq_zero i) (Fin.eq_zero j) }
  have hz : energy s 0 = 0 := by norm_num [energy]
  have e := (markedBlockEquiv (V := V) hs 0).trans
    (LinearEquiv.funUnique (MarkedEntry 0) ℂ V)
  rwa [hz] at e

/-- The spin and two matrix indices of the independent relative frame. -/
abbrev RelativeFrameHilbert := lp (fun _ : (Σ n : ℕ, MarkedEntry n) => ℂ) 2

def tiedMarkedZeroEquiv {s : ℝ} (hs : 0 < s) :
    markedSolutions RelativeFrameHilbert s 0 ≃ₗ[ℂ] RelativeFrameHilbert :=
  markedSpectatorZeroEquiv hs

end
end LeanHEP.Topics.StrongCP.Extensions.T001_220

namespace LeanHEP.Topics.StrongCP.Extensions.T001_220

def based_iff_product_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-15"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_220.based_iff_product"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 596, lineEnd := 599, latexLabel := some "eq:Gauss:law" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def framed_tied_functions_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-16"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_220.framed_tied_functions"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 603, lineEnd := 610, latexLabel := some "Q:Omega" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def intrinsic_character_energy_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_220.intrinsic_character_energy"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 615, lineEnd := 620, latexLabel := some "H:Q:commute" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_220
