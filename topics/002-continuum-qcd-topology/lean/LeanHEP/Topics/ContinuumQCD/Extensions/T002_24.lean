import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_17

/-! # The gluonic pseudoscalar at horizon eight

We consider the three pairings of four distinct curvature indices in the
orientation 0123. The cap counts twice the engineering weight. A constant
Maxwell field with equal unit-color 01 and 23 components detects the resulting
free symbol. Each pairing contains the time index once, so time reflection
changes the sign of the oriented contraction.

For a comparison frame satisfying `Bases.Content` and a Euclidean kernel,
T002-17 gives a nonpositive two-point function at every positive time
separation. At each comparison scale, some positive separation from the
origin gives a strictly negative value.
-/

noncomputable section

namespace LeanHEP.Topics.ContinuumQCD.GluonicDensity

open YM YM.Massive YM.Massive.UV YM.Massive.Fields YM.QCD YM.QCD.Lat YM.QCD.Grass TensorProduct
open scoped BigOperators TensorProduct InnerProductSpace ComplexOrder

/-- The order-zero curvature as a real linear function of the radial Taylor jet. -/
def curlAt (a b : Axis) : Labels.Taylor su 0 →ₗ[ℝ] su.Color :=
  (ContinuousMultilinearMap.apply ℝ _ su.Color (fun _ : Fin 0 => (0 : E4))).toLinearMap ∘ₗ
    LinearMap.proj b ∘ₗ LinearMap.proj a ∘ₗ (Maxwell.formSpace 0 su.Color).subtype ∘ₗ
      Maxwell.potential.toLinearMap

theorem coord_sum_repr (J : Labels.Jet su) (f : Labels.Taylor su 0 →ₗ[ℝ] ℝ) :
    ∑ i, ((f (Labels.axes su 0 i) : ℝ) : ℂ) * Labels.coord J ⟨0,i⟩ =
      ((f (J 0) : ℝ) : ℂ) := by
  conv_rhs => rw [← (Labels.axes su 0).sum_repr (J 0)]
  simp only [map_sum, map_smul, Labels.coord, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- Evaluation of one curvature coordinate in the upstream polynomial convention. -/
theorem read_curvature (J : Labels.Jet su) (a b : Axis) (k : su.ColorIndex) :
    Labels.read J (UV.curvature a b k) =
      (((Maxwell.takeCurl (J 0) a b (fun _ => 0)) k : ℝ) : ℂ) := by
  let f : Labels.Taylor su 0 →ₗ[ℝ] ℝ := (EuclideanSpace.proj k).toLinearMap.comp (curlAt a b)
  have he (A : Labels.Taylor su 0) : f A = (Maxwell.takeCurl A a b (fun _ => 0)) k := rfl
  simp only [Labels.read, UV.curvature, map_sum, map_mul, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ← he]
  exact coord_sum_repr J f

/-- Contracting color components gives the real inner product of the two curvatures. -/
theorem read_curvature_pair (J : Labels.Jet su) (a b c e : Axis) :
    Labels.read J (∑ k, UV.curvature a b k * UV.curvature c e k) =
      ((inner ℝ (Maxwell.takeCurl (J 0) a b (fun _ => 0))
        (Maxwell.takeCurl (J 0) c e (fun _ => 0)) : ℝ) : ℂ) := by
  simp only [map_sum, map_mul, read_curvature, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem curlAt_paint (A : Labels.Taylor su 0) (u : su.El) (a b : Axis) :
    curlAt a b (Labels.Taylor.paint u A) = su.adjoint u (curlAt a b A) := by
  change Maxwell.takeCurl _ a b (fun _ => 0) = su.adjoint u (Maxwell.takeCurl _ a b (fun _ => 0))
  simp only [Maxwell.takeCurl, Nat.zero_add, Nat.cast_one, one_smul, sub_apply, map_sub]
  rfl

/-- A curvature coordinate is linear in variables of gauge weight two. -/
theorem curvature_grade (a b : Axis) (k : su.ColorIndex) :
    MvPolynomial.IsWeightedHomogeneous Labels.generation (UV.curvature a b k) 2 :=
  MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    (MvPolynomial.isWeightedHomogeneous_X ℂ Labels.generation
      (⟨0,i⟩ : Labels.Key su)).C_mul _

/-- Tensoring with the exterior unit preserves the doubled gauge weight bound.
The span argument follows `YM/Tawny/Perla.lean` in the pinned source. -/
theorem tmul_one_mem_cap (p : UV.GPol) (h : p ∈ Labels.limited su 4) :
    p ⊗ₜ[ℂ] (1 : UV.SpinPol 8) ∈ UV.cap 8 := by
  let L := LinearMap.flip (TensorProduct.mk ℂ UV.GPol (UV.SpinPol 8)) (1 : UV.SpinPol 8)
  change L p ∈ UV.cap 8
  rw [Labels.limited, MvPolynomial.restrictSupport_eq_span] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    change Labels.height i ≤ 4 at hi
    have hw : UV.weight (d := 8) (i, ∅) ≤ 8 := by
      simp only [UV.weight, Finset.sum_empty, add_zero]
      omega
    have hgen : L (MvPolynomial.monomial i 1) = UV.gen (d := 8) (i, ∅) := by
      simp [L, UV.gen]
    rw [hgen]
    exact Submodule.subset_span ⟨_, hw, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx

/-- Each contraction lies in the horizon-eight, constant-color-invariant label space. -/
theorem dotF_mem (a b c e : Axis) : UV.dotF (d := 8) a b c e ∈ UV.labels 8 := by
  classical
  rw [show ∀ x : UV.Pol 8, x ∈ UV.labels 8 ↔ x ∈ UV.cap 8 ∧ ∀ u, UV.colorAct u x = x
      from fun x => by simp [UV.labels, sub_eq_zero]]
  constructor
  · apply tmul_one_mem_cap
    have hgrade : MvPolynomial.IsWeightedHomogeneous Labels.generation
        (∑ k, UV.curvature a b k * UV.curvature c e k) 4 :=
      MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (curvature_grade a b k).mul (curvature_grade c e k)
    apply (MvPolynomial.mem_restrictSupport_iff ℂ).mpr
    intro m hm
    exact (hgrade (MvPolynomial.mem_support_iff.mp hm)).le
  · intro u
    rw [UV.dotF, UV.colorAct, TensorProduct.map_tmul]
    simp only [AlgHom.toLinearMap_apply, map_one]
    congr 1
    apply Labels.eval_ext
    intro J
    rw [Labels.eval_changed, read_curvature_pair, read_curvature_pair]
    change ((inner ℝ (curlAt a b (Labels.Taylor.paint u (J 0)))
      (curlAt c e (Labels.Taylor.paint u (J 0))) : ℝ) : ℂ) = _
    rw [curlAt_paint, curlAt_paint]
    exact congrArg Complex.ofReal ((LinearIsometry.inner_map_map
      (⟨su.adjoint u, su.norm_adjoint u⟩ : su.Color →ₗᵢ[ℝ] su.Color)) _ _)

def reflectionSign (r i : Axis) : ℝ := if r = i then -1 else 1

theorem reflection_inv (r : Axis) : (Signed.reflect r)⁻¹ = Signed.reflect r :=
  (map_inv Signed.inclusionO (Signed.mirror r)).symm

theorem reflection_entry (r i j : Axis) : (Signed.reflect r).val i j =
    if j = i then reflectionSign r i else 0 := by
  change (Signed.mirror r).matrix i j = _
  rw [Signed.matrix_at]
  split_ifs <;> simp_all [Signed.mirror, reflectionSign]

theorem reflection_basis (r a : Axis) :
    Ortho.move (Signed.reflect r) (basis a) = reflectionSign r a • basis a := by
  ext1 i
  by_cases hi : i = a
  · subst i; by_cases hr : r = a <;> simp [reflectionSign, hr, eq_comm]
  · simp [basis_eq, hi]

theorem reflected_value (r a b : Axis) (A : Labels.Taylor su 0) :
    (Labels.Taylor.turn (Signed.reflect r)⁻¹ A).value b (basis a) =
      (reflectionSign r a * reflectionSign r b) • A.value b (basis a) := by
  rw [Labels.Taylor.turn_value, inv_inv, reflection_inv, reflection_basis]
  simp [reflection_entry, ite_smul, Labels.Taylor.value_hom, smul_smul, mul_comm]

theorem curl_at_zero (A : Labels.Taylor su 0) (a b : Axis) :
    Maxwell.takeCurl A a b (fun _ => 0) = A.value b (basis a) - A.value a (basis b) := by
  simp only [Maxwell.takeCurl, zero_add, Nat.cast_one, one_smul,
    sub_apply, ContinuousMultilinearMap.curryLeft_apply]
  unfold Labels.Taylor.value Tensor.diagonal
  congr 2 <;> funext i <;> fin_cases i <;> rfl

theorem reflected_curl (r a b : Axis) (A : Labels.Taylor su 0) :
    Maxwell.takeCurl (Labels.Taylor.turn (Signed.reflect r)⁻¹ A) a b (fun _ => 0) =
      (reflectionSign r a * reflectionSign r b) •
        Maxwell.takeCurl A a b (fun _ => 0) := by
  rw [curl_at_zero, curl_at_zero, reflected_value, reflected_value, smul_sub,
    mul_comm (reflectionSign r b) (reflectionSign r a)]

theorem adj_dotF (r a b i j : Axis) :
    UV.adj r (UV.dotF a b i j : UV.Pol 8) =
      (((reflectionSign r a * reflectionSign r b) *
        (reflectionSign r i * reflectionSign r j) : ℝ) : ℂ) • UV.dotF a b i j := by
  classical
  let p : UV.GPol := ∑ k, UV.curvature a b k * UV.curvature i j k
  let s := (reflectionSign r a * reflectionSign r b) *
    (reflectionSign r i * reflectionSign r j)
  have hg : Labels.rotated (Signed.reflect r) (UV.conjGPol p) = (s : ℂ) • p := by
    apply Labels.eval_ext
    intro J
    rw [Labels.rotated, Labels.eval_changed]
    change Labels.read _ (Labels.conjPol p) = _
    rw [Labels.conj_value, map_smul]
    simp only [p, map_sum, map_mul, read_curvature, Labels.changedJet, reflected_curl,
      PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, star_sum, star_mul',
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [s, Complex.ofReal_mul]
    ring
  change UV.adj r (p ⊗ₜ[ℂ] 1) = (s : ℂ) • (p ⊗ₜ[ℂ] 1)
  rw [UV.adj, TensorProduct.map_tmul]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, dagger_one, map_one, hg,
    TensorProduct.smul_tmul']

theorem negate_signed_sum (x y z : UV.Pol 8) :
    (-1 : ℂ) • x - (-1 : ℂ) • y + (-1 : ℂ) • z = -(x - y + z) := by
  calc
    _ = -x - -y + -z := congrArg₂ (· + ·)
      (congrArg₂ (· - ·) (neg_one_smul ℂ x) (neg_one_smul ℂ y)) (neg_one_smul ℂ z)
    _ = _ := by abel

theorem adj_density_polynomial :
    UV.adj timeAxis (UV.dotF 0 1 2 3 - UV.dotF 0 2 1 3 + UV.dotF 0 3 1 2 : UV.Pol 8) =
      -(UV.dotF 0 1 2 3 - UV.dotF 0 2 1 3 + UV.dotF 0 3 1 2) := by
  rw [map_add, map_sub, adj_dotF, adj_dotF,
    adj_dotF]
  have h0 : reflectionSign timeAxis 0 = 1 := if_neg (by decide)
  have h1 : reflectionSign timeAxis 1 = 1 := if_neg (by decide)
  have h2 : reflectionSign timeAxis 2 = 1 := if_neg (by decide)
  have h3 : reflectionSign timeAxis 3 = -1 := if_pos rfl
  simp only [h0, h1, h2, h3, one_mul, mul_one, Complex.ofReal_neg, Complex.ofReal_one]
  exact negate_signed_sum _ _ _

/-- The nonzero upper-triangular entries of the constant two-form. -/
def upperEntry (a b : Axis) : ℝ :=
  if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then 1 else 0

def mixedField (c : su.ColorIndex) : Maxwell.Field su.Color :=
  fun a b _ => (upperEntry a b - upperEntry b a) • Maxwell.unitColor su c

theorem mixedField_wave (c : su.ColorIndex) :
    Maxwell.WaveOn Set.univ (mixedField c) := by
  have hg (i a b : Axis) (x : E4) : Maxwell.grad i (mixedField c a b) x = 0 := by
    change (fderiv ℝ (fun _ : E4 => (upperEntry a b - upperEntry b a) • Maxwell.unitColor su c)
      x) (basis i) = 0
    simp
  refine ⟨fun _ _ _ _ => contDiffAt_const, ?_, ?_, ?_⟩
  · intro a b x _
    simp only [mixedField, ← neg_smul, neg_sub]
  all_goals simp [hg]

def mixedTower (c : su.ColorIndex) : Maxwell.TaylorTower su :=
  fun j => ⟨Maxwell.WaveOn.nth (mixedField c) j 0,
    (mixedField_wave c).jets isOpen_univ (Set.mem_univ _)⟩

theorem projection_ne_zero_of_contraction (x : UV.Label 8)
    (hx : x.val = dotF 0 1 2 3 - dotF 0 2 1 3 + dotF 0 3 1 2) :
    Free.projection x ≠ 0 := by
  classical
  let c : su.ColorIndex := ⟨0, by rw [Roots.lie_dimension]; decide⟩
  let X := mixedTower c
  let J : Labels.Jet su := fun n => Maxwell.gaugeJet (X n)
  let pairPol (a b i j : Axis) : GPol := ∑ k, curvature a b k * curvature i j k
  let q := pairPol 0 1 2 3 - pairPol 0 2 1 3 + pairPol 0 3 1 2
  have ht : x.val = q ⊗ₜ[ℂ] 1 := by
    simpa only [q, pairPol, dotF, TensorProduct.add_tmul, TensorProduct.sub_tmul] using hx
  have hc (a b : Axis) (k : su.ColorIndex) :
      Labels.read J (curvature a b k) =
      (((upperEntry a b - upperEntry b a) * (if k = c then 1 else 0) : ℝ) : ℂ) := by
    rw [read_curvature]
    change (((Maxwell.takeCurl (Maxwell.gaugeJet (X 0)) a b (fun _ => 0)) k : ℝ) : ℂ) = _
    rw [Maxwell.match_leg]
    change (((Tensor.coeff (mixedField c a b) 0 0 (fun _ => 0)) k : ℝ) : ℂ) = _
    rw [Tensor.coeff_apply_zero]
    simp only [mixedField, PiLp.smul_apply, smul_eq_mul, Maxwell.unitPaint]
  have hev : Maxwell.probe X (Maxwell.reduceEq q) = 1 := by
    rw [Maxwell.jet_value]
    change Labels.read J q = 1
    simp [q, pairPol, hc, upperEntry]
    rw [Finset.sum_eq_single c]
    · simp
    · intro k _ hne
      simp [hne]
    · simp
  intro hz
  have hred : Free.reduceEq x.val = 0 := congrArg Subtype.val hz
  rw [ht, Free.reduceEq, TensorProduct.map_tmul] at hred
  simp only [AlgHom.toLinearMap_apply, map_one] at hred
  have hr := congrArg (fun z => TensorProduct.lid ℂ _
    (TensorProduct.map (Maxwell.probe X).toLinearMap LinearMap.id z)) hred
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
    TensorProduct.lid_tmul, map_zero, hev, one_smul] at hr
  exact one_ne_zero hr

/-- The oriented contraction at doubled horizon eight. -/
def density : Label 8 :=
  ⟨dotF 0 1 2 3 - dotF 0 2 1 3 + dotF 0 3 1 2,
   (labels 8).add_mem ((labels 8).sub_mem (dotF_mem ..) (dotF_mem ..)) (dotF_mem ..)⟩

/-- A constant on-shell curvature detects the free symbol of the label. -/
theorem projection_ne_zero : Free.projection density ≠ 0 :=
  projection_ne_zero_of_contraction density rfl

/-- The calibrated label adjunction acts by the same sign as the raw adjunction. -/
theorem density_adj (A : RawSym) : A.adj 8 timeAxis density = -density := by
  apply Subtype.ext
  rw [A.adjActs]
  exact adj_density_polynomial

/-- At every comparison scale the free symbol determines a nonzero field. -/
theorem choice_ne_zero {F : Fields} (X : Bases F) (k : ℕ) :
    X.choice k density ≠ 0 := by
  intro h
  have he : X.frame k 8 (Free.projection density) = 0 := Subtype.ext h
  exact projection_ne_zero ((X.frame k 8).map_eq_zero_iff.mp he)

/-- The projection, comparison frame and inclusion preserve negation. -/
theorem choice_neg {F : Fields} (X : Bases F) (k : ℕ) (x : Label 8) :
    X.choice k (-x) = -X.choice k x := by
  let L : Label 8 →ₗ[ℂ] F.W :=
    (F.level 8).subtype.comp ((X.frame k 8).toLinearMap.comp Free.projection)
  exact L.map_neg x

/-- Compatibility of the comparison frame with adjunction makes this field odd. -/
theorem choice_adj {F : Fields} (X : Bases F) {C : Sequence}
    {P : Calibration C} {T : Momentum F} (hc : X.Content P T) (k : ℕ) :
    F.adj timeAxis (X.choice k density) = -X.choice k density := by
  rw [← hc.reality, density_adj]
  exact choice_neg X k density

/-- For a frame satisfying `Bases.Content` and a kernel satisfying `Fields.Euclidean`,
the density two-point function at each comparison scale is nonpositive at every
positive time separation from any base point. It is strictly negative at some
positive separation from the origin. -/
theorem time_correlator {F : Fields} (X : Bases F) {C : Sequence}
    {P : Calibration C} {T : Momentum F} (hc : X.Content P T)
    {S : F.Kernel} (hS : Fields.Euclidean S) (k : ℕ) :
    (∀ (z : E4) (r : ℝ), 0 < r →
      S 2 (points ![z, z + r • basis timeAxis]) ![X.choice k density, X.choice k density] ≤ 0) ∧
    ∃ r : ℝ, 0 < r ∧
      S 2 (points ![0, r • basis timeAxis]) ![X.choice k density, X.choice k density] < 0 := by
  have hodd := choice_adj X hc k
  exact ⟨fun z _ hr => ReflectionOdd.time_nonpos hS hodd z hr,
    ReflectionOdd.exists_time_neg hS hodd (choice_ne_zero X k)⟩

def ref (moduleName declaration : Lean.Name) : LeanSource := {moduleName, declaration}

/-- Primary-source declarations in the pinned continuum package. -/
def sources : LeanProvenance where
  localDecl := ``time_correlator
  sources := [
    ref `YM.Gauge.Colors ``YM.Gauge.norm_adjoint,
    ref `YM.Massive.Target.Labels ``YM.Massive.UV.Label,
    ref `YM.Massive.Target.Labels ``YM.Massive.UV.labels,
    ref `YM.Massive.Target.Labels ``YM.Massive.UV.cap,
    ref `YM.Massive.Target.Labels ``YM.Massive.UV.gen,
    ref `YM.Massive.Target.Labels ``YM.Massive.UV.weight,
    ref `YM.Massive.Target.Labels ``YM.Massive.UV.colorAct,
    ref `YM.Massive.Target.Labels ``YM.Massive.UV.curvature,
    ref `YM.Massive.Target.Labels ``YM.Massive.UV.dotF,
    ref `YM.Massive.Target.Labels ``YM.Massive.UV.adj,
    ref `YM.Massive.Target.Labels ``YM.Massive.UV.conjGPol,
    ref `YM.Labels.Polynomial ``YM.Labels.limited,
    ref `YM.Labels.Polynomial ``YM.Labels.axes,
    ref `YM.Labels.Polynomial ``YM.Labels.read,
    ref `YM.Labels.Polynomial ``YM.Labels.generation,
    ref `YM.Labels.Polynomial ``YM.Labels.eval_ext,
    ref `YM.Labels.Action ``YM.Labels.eval_changed,
    ref `YM.Labels.Action ``YM.Labels.conj_value,
    ref `YM.Labels.Jet ``YM.Labels.Taylor.paint,
    ref `YM.Labels.Jet ``YM.Labels.Taylor.turn_value,
    ref `YM.Labels.Jet ``YM.Labels.Taylor.value_hom,
    ref `YM.Maxwell.Exterior ``YM.Maxwell.formSpace,
    ref `YM.Maxwell.Exterior ``YM.Maxwell.potential,
    ref `YM.Maxwell.Exterior ``YM.Maxwell.takeCurl,
    ref `YM.Maxwell.Shell ``YM.Maxwell.gaugeJet,
    ref `YM.Maxwell.Shell ``YM.Maxwell.WaveOn.nth,
    ref `YM.Maxwell.Shell ``YM.Maxwell.WaveOn.jets,
    ref `YM.Maxwell.Equation ``YM.Maxwell.jet_value,
    ref `YM.Maxwell.Shell ``YM.Maxwell.match_leg,
    ref `YM.Maxwell.Equation ``YM.Maxwell.probe,
    ref `YM.Maxwell.Equation ``YM.Maxwell.reduceEq,
    ref `YM.Maxwell.Bilinear ``YM.Maxwell.unitPaint,
    ref `YM.Maxwell.Leg ``YM.Maxwell.unitColor,
    ref `YM.Analysis.Exchange ``YM.Tensor.coeff_apply_zero,
    ref `YM.QCD.Casimir ``YM.QCD.Roots.lie_dimension,
    ref `YM.QCD.Grass.Super ``YM.QCD.Grass.dagger_one,
    ref `YM.Space.Index ``YM.timeAxis,
    ref `YM.Space.Orthogonal ``YM.Signed.reflect,
    ref `YM.Space.Index ``YM.Signed.mirror,
    ref `YM.Space.Orthogonal ``YM.Signed.matrix_at,
    ref `YM.Massive.Target.Wick ``YM.Massive.UV.Free.reduceEq,
    ref `YM.Massive.Target.Wick ``YM.Massive.UV.Free.projection,
    ref `YM.Massive.Target.Calibration ``YM.Massive.UV.RawSym.adjActs,
    ref `YM.Massive.Target.Physics ``YM.Massive.Bases.choice,
    ref `YM.Massive.Target.Physics ``YM.Massive.Bases.frame,
    ref `YM.Massive.Target.Physics ``YM.Massive.Bases.Content.reality,
    ref `YM.Massive.Target.Euclidean ``YM.Massive.Fields.Euclidean]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.GluonicDensity
