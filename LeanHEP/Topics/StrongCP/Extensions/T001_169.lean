/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_168
import LeanHEP.Topics.StrongCP.Extensions.T001_159
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Classical propagation of the Gauss constraint on a box

We work in temporal gauge on the closed unit cube, using fields given on the
ambient space. We use normalized canonical variables with E = κB − P, Ȧ = −E
and Hamiltonian density tr(E² + B²)/2 summed over the three components. The
curvature and the covariant derivative use the same commutator coefficient.
For Hermitian matrix potentials it is −i. The constant κ describes the shift
of the momentum. Setting g = 1 in the component convention of `torus.tex`
L292–300 gives κ = θ/(8π²).

The classical calculation concerns Ai:2024vfa#CLAIM-03, `torus.tex` L615–620.
It retains the surface variation of the Hamiltonian and uses the bulk canonical
bracket in the order {H,Q}. The time derivative of the smeared charge involves
the outward flux of the momentum velocity. The smearing field is independent
of time. The operator commutator on wave functionals is outside this calculation.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_169

open T001_152 T001_168 MeasureTheory Set Matrix Filter
open scoped Matrix.Norms.Operator ContDiff Topology

noncomputable section

section CovariantCommutator

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- The commutator of two spatial covariant derivatives acts by the curvature. -/
theorem covD_commutator (c : ℂ) {A : Fin 3 → Space → R} {u : Space → R}
    (hA : ∀ i, Differentiable ℝ (A i)) (hu : ContDiff ℝ 2 u) (j k : Fin 3) (x : Space) :
    covD c A j (covD c A k u) x - covD c A k (covD c A j u) x =
      c • (curvatureComponent c A j k x * u x - u x * curvatureComponent c A j k x) := by
  have hd := hu.differentiable two_ne_zero x
  have expand (a b : Fin 3) :
      pd a (covD c A b u) x = pd a (pd b u) x +
        c • ((pd a (A b) x * u x + A b x * pd a u x) -
          (pd a u x * A b x + u x * pd a (A b) x)) := by
    have hl := (contDiff_pd hu b).differentiable one_ne_zero x
    have hp : DifferentiableAt ℝ (fun y => A b y * u y) x := (hA b x).mul hd
    have hq : DifferentiableAt ℝ (fun y => u y * A b y) x := hd.mul (hA b x)
    have hbr : DifferentiableAt ℝ (fun y => A b y * u y - u y * A b y) x := hp.sub hq
    have hc : DifferentiableAt ℝ (fun y => c • (A b y * u y - u y * A b y)) x :=
      hbr.const_smul c
    change pd a (fun y => pd b u y + c • (A b y * u y - u y * A b y)) x = _
    rw [pd_add hl hc, pd_const_smul c hbr,
      pd_sub hp hq, pd_mul (hA b x) hd, pd_mul hd (hA b x)]
  unfold covD
  change pd j (covD c A k u) x + _ - (pd k (covD c A j u) x + _) = _
  rw [expand, expand, pd_comm hu j k x]
  simp only [curvatureComponent, linearCurvature, mul_add, add_mul, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, mul_assoc]
  abel

end CovariantCommutator

section LocalEvolution

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- Covariant curl in the orientation 012. -/
def covCurl (c : ℂ) (A H : Fin 3 → Space → R) : Fin 3 → Space → R :=
  ![fun x => covD c A 1 (H 2) x - covD c A 2 (H 1) x,
    fun x => covD c A 2 (H 0) x - covD c A 0 (H 2) x,
    fun x => covD c A 0 (H 1) x - covD c A 1 (H 0) x]

variable [CompleteSpace R]

/-- Differentiating the electric divergence commutes the spatial and temporal
partials. The variation of the connection gives the commutator of Eᵢ with itself. -/
theorem gauss_velocity (c : ℂ) {A E : ℝ → Fin 3 → Space → R} (t : ℝ)
    {W : Fin 3 → Space → R}
    (hE : ∀ i, ContDiff ℝ 2 (Function.uncurry (fun s => E s i)))
    (x : Space) (hAt : ∀ i, HasDerivAt (fun s => A s i x) (-E t i x) t)
    (hEt : ∀ i x, HasDerivAt (fun s => E s i x)
      (W i x) t) :
    HasDerivAt (fun s => ∑ i, covD c (A s) i (E s i) x) (∑ i, covD c (A t) i (W i) x) t := by
  have hi (i : Fin 3) : HasDerivAt (fun s => covD c (A s) i (E s i) x)
      (covD c (A t) i (W i) x) t := by
    have htime : T001_159.pdt (fun s => E s i) t = W i := funext fun y => (hEt i y).deriv
    have hpd := T001_159.pdt_pd_comm (hE i) i t x
    rw [htime] at hpd
    have he : HasDerivAt (fun s => E s i x) (W i x) t := hEt i x
    have hprod := (((hAt i).mul he).sub (he.mul (hAt i))).const_smul c
    have heq : -E t i x * E t i x + A t i x * W i x -
        (W i x * A t i x + E t i x * -E t i x) =
        A t i x * W i x - W i x * A t i x := by
      simp only [neg_mul, mul_neg]
      abel
    rw [heq] at hprod
    exact hpd.add hprod
  exact HasDerivAt.fun_sum fun i _ => hi i

end LocalEvolution

section WeakCurl

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem continuous_pd_one {f : Space → V} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (pd i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem pd_test_comm {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i j : Fin 3) (x : Space) : pd i (pd j φ) x = pd j (pd i φ) x := by
  have hd := (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h (a b : Fin 3) : pd a (pd b φ) x =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single a 1) (Pi.single b 1) := by
    change fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single b 1)) x (Pi.single a 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

omit [CompleteSpace V] in
theorem pd_test_ibp (i : Fin 3) {φ : Space → ℝ} {f : Space → V}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hf : ContDiff ℝ 1 f) :
    (∫ x, φ x • pd i f x) = - ∫ x, pd i φ x • f x := by
  let v : Space := Pi.single i 1
  have hk : HasCompactSupport (pd i φ) := hc.fderiv_apply ℝ v
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact hf.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (continuous_pd_one hφ i) hk
  · exact (continuous_pd_one hf i).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hφ.continuous hc
  · exact hf.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  · exact fun x _ => hφ.differentiable one_ne_zero x
  · exact fun x _ => hf.differentiable one_ne_zero x

/-- Ordinary curl in the orientation 012. -/
def spatialCurl (H : Fin 3 → Space → V) : Fin 3 → Space → V :=
  ![fun x => pd 1 (H 2) x - pd 2 (H 1) x, fun x => pd 2 (H 0) x - pd 0 (H 2) x,
    fun x => pd 0 (H 1) x - pd 1 (H 0) x]

/-- If a C¹ field agrees with the curl of a C¹ field on the cube, its
classical divergence vanishes up to and including the boundary. -/
theorem div_eqOn_spatialCurl_on_cube {H W : Fin 3 → Space → V} (hH : ∀ i, ContDiff ℝ 1 (H i))
    (hW : ∀ i, ContDiff ℝ 1 (W i))
    (hEq : ∀ i z, z ∈ Set.Icc (0 : Space) 1 → W i z = spatialCurl H i z)
    (x : Space) (hx : x ∈ Set.Icc (0 : Space) 1) : (∑ i, pd i (W i) x) = 0 := by
  let f (z : Space) := ∑ i, pd i (W i) z
  have hf : Continuous f := continuous_finsetSum _ fun i _ => continuous_pd_one (hW i) i
  have hopen : IsOpen openCube := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hsub : openCube ⊆ Set.Icc 0 1 := closure_openCube ▸ subset_closure
  have hzero := hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hf.locallyIntegrable.locallyIntegrableOn openCube) (fun φ hφ hk hs => by
    have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hφi (i : Fin 3) : ContDiff ℝ 1 (pd i φ) :=
      (hφ₂.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hki (i : Fin 3) : HasCompactSupport (pd i φ) := hk.fderiv_apply ℝ _
    have hparts (i j k : Fin 3) :
        (∫ z, pd i φ z • (pd j (H k) z - pd k (H j) z)) =
          -(∫ z, pd j (pd i φ) z • H k z) + ∫ z, pd k (pd i φ) z • H j z := by
      have hint (a b : Fin 3) : Integrable (fun z => pd i φ z • pd a (H b) z) :=
        (continuous_pd_one (hH b) a).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
          (hφi i).continuous (hki i)
      simp only [smul_sub]
      rw [integral_sub (hint j k) (hint k j), pd_test_ibp j (hφi i) (hki i) (hH k),
        pd_test_ibp k (hφi i) (hki i) (hH j), sub_neg_eq_add]
    have agree (i : Fin 3) : (∫ z, pd i φ z • W i z) =
        ∫ z, pd i φ z • spatialCurl H i z := by
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ Set.Icc (0 : Space) 1
      · rw [hEq i z hz]
      · have ho : z ∉ tsupport (pd i φ) := fun h =>
          hz (hsub (hs (tsupport_fderiv_apply_subset ℝ _ h)))
        rw [image_eq_zero_of_notMem_tsupport ho, zero_smul, zero_smul]
    simp only [f, Finset.smul_sum]
    rw [integral_finsetSum]
    · simp_rw [pd_test_ibp _ hφ₁ hk (hW _), agree]
      rw [Fin.sum_univ_three]
      change -(∫ z, pd 0 φ z • (pd 1 (H 2) z - pd 2 (H 1) z)) +
        -(∫ z, pd 1 φ z • (pd 2 (H 0) z - pd 0 (H 2) z)) +
        -(∫ z, pd 2 φ z • (pd 0 (H 1) z - pd 1 (H 0) z)) = 0
      rw [hparts, hparts, hparts]
      simp_rw [pd_test_comm hφ₂ 1 0, pd_test_comm hφ₂ 2 0, pd_test_comm hφ₂ 2 1]
      abel
    · exact fun i _ => (continuous_pd_one (hW i) i).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        hφ.continuous hk)
  have he : Set.EqOn f (fun _ => 0) openCube :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hopen.measurableSet).mpr hzero)
      hopen hf.continuousOn continuousOn_const
  exact he.closure hf continuous_const (closure_openCube.symm ▸ hx)

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- Covariant curl identity at C¹ regularity, assuming its full curl is C¹.
Individual second derivatives of H need not exist. -/
theorem covD_eqOn_covCurl_on_cube (c : ℂ) {A H W : Fin 3 → Space → R}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hH : ∀ i, ContDiff ℝ 1 (H i))
    (hW : ∀ i, ContDiff ℝ 1 (W i))
    (hEq : ∀ i z, z ∈ Set.Icc (0 : Space) 1 → W i z = covCurl c A H i z)
    (x : Space) (hx : x ∈ Set.Icc (0 : Space) 1) : (∑ i, covD c A i (W i) x) =
      ∑ i, c • (magneticField c A i x * H i x - H i x * magneticField c A i x) := by
  let n (j k : Fin 3) (z : Space) := c • (A j z * H k z - H k z * A j z)
  have hn (j k : Fin 3) : ContDiff ℝ 1 (n j k) :=
    (((hA j).mul (hH k)).sub ((hH k).mul (hA j))).const_smul c
  let N : Fin 3 → Space → R := ![fun z => n 1 2 z - n 2 1 z,
    fun z => n 2 0 z - n 0 2 z, fun z => n 0 1 z - n 1 0 z]
  have hN (i : Fin 3) : ContDiff ℝ 1 (N i) := by
    fin_cases i <;> exact (hn _ _).sub (hn _ _)
  have hsplit (i : Fin 3) (z : Space) :
      covCurl c A H i z = spatialCurl H i z + N i z := by
    fin_cases i <;> simp [covCurl, spatialCurl, N, n, covD] <;> abel
  let L (i : Fin 3) (z : Space) := W i z - N i z
  have hR (i : Fin 3) : ContDiff ℝ 1 (L i) := (hW i).sub (hN i)
  have hL (i : Fin 3) (z : Space) (hz : z ∈ Set.Icc 0 1) : L i z = spatialCurl H i z := by
    change W i z - N i z = _
    rw [hEq i z hz, hsplit, add_sub_cancel_right]
  have hdecomp (i : Fin 3) : W i = fun z => L i z + N i z :=
    funext fun _ => (sub_add_cancel _ _).symm
  let m (i j k : Fin 3) := pd i (n j k) x +
    c • (A i x * covD c A j (H k) x - covD c A j (H k) x * A i x)
  have component (i j k : Fin 3)
      (hvec : N i = fun z => n j k z - n k j z)
      (hw : covCurl c A H i x = covD c A j (H k) x - covD c A k (H j) x) :
      covD c A i (W i) x = pd i (L i) x + m i j k - m i k j := by
    have hd : pd i (W i) x = pd i (L i) x + (pd i (n j k) x - pd i (n k j) x) := by
      conv_lhs => rw [hdecomp i]
      rw [pd_add ((hR i).differentiable one_ne_zero x)
        ((hN i).differentiable one_ne_zero x), hvec,
        pd_sub ((hn j k).differentiable one_ne_zero x) ((hn k j).differentiable one_ne_zero x)]
    change pd i (W i) x + c • (A i x * W i x - W i x * A i x) = _
    rw [hd, hEq i x hx, hw]
    simp only [m, mul_sub, sub_mul, smul_sub]
    abel
  have expand (i j k : Fin 3) : pd i (n j k) x =
      c • ((pd i (A j) x * H k x + A j x * pd i (H k) x) -
        (pd i (H k) x * A j x + H k x * pd i (A j) x)) := by
    have ha := (hA j).differentiable one_ne_zero x
    have hh := (hH k).differentiable one_ne_zero x
    have p : DifferentiableAt ℝ (fun z => A j z * H k z) x := ha.mul hh
    have q : DifferentiableAt ℝ (fun z => H k z * A j z) x := hh.mul ha
    have pq : DifferentiableAt ℝ (fun z => A j z * H k z - H k z * A j z) x := p.sub q
    change pd i (fun z => c • (A j z * H k z - H k z * A j z)) x = _
    rw [pd_const_smul c pq, pd_sub p q, pd_mul ha hh, pd_mul hh ha]
  have comm (i j k : Fin 3) : m i j k - m j i k =
      c • (curvatureComponent c A i j x * H k x - H k x * curvatureComponent c A i j x) := by
    simp only [m, expand, covD, curvatureComponent, linearCurvature, mul_add, add_mul, mul_sub,
      sub_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, mul_assoc]
    abel
  have hzero := div_eqOn_spatialCurl_on_cube hH hR hL x hx
  rw [Fin.sum_univ_three] at hzero
  rw [Fin.sum_univ_three, Fin.sum_univ_three, component 0 1 2 rfl rfl,
    component 1 2 0 rfl rfl, component 2 0 1 rfl rfl]
  change _ =
    c • (curvatureComponent c A 1 2 x * H 0 x - H 0 x * curvatureComponent c A 1 2 x) +
    c • (curvatureComponent c A 2 0 x * H 1 x - H 1 x * curvatureComponent c A 2 0 x) +
    c • (curvatureComponent c A 0 1 x * H 2 x - H 2 x * curvatureComponent c A 0 1 x)
  rw [← comm, ← comm, ← comm]
  abel_nf at hzero ⊢
  linear_combination (norm := abel) hzero

/-- The linearized Gauss law for P = −E + κB, with Ȧ = −E and the
momentum velocity F specified by Hamilton's equation only on the closed cube. -/
theorem linearized_gauss_shifted_on_cube (c κ : ℂ) {A E F : Fin 3 → Space → R}
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hE : ∀ i, ContDiff ℝ 1 (E i))
    (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hforce : ∀ i z, z ∈ Set.Icc (0 : Space) 1 →
      F i z = -covCurl c A (fun j y => magneticField c A j y + κ • E j y) i z)
    (x : Space) (hx : x ∈ Set.Icc (0 : Space) 1) :
    (∑ i, (covD c A i (F i) x +
      c • ((-E i x) * (-E i x + κ • magneticField c A i x) -
        (-E i x + κ • magneticField c A i x) * (-E i x)))) = 0 := by
  let B := magneticField c A
  let K (j : Fin 3) (z : Space) := B j z + κ • E j z
  have hK (i : Fin 3) : ContDiff ℝ 1 (K i) := (magneticField_regular c hA i).add ((hE i).const_smul κ)
  have hc := covD_eqOn_covCurl_on_cube c (fun i => (hA i).of_le one_le_two) hK
    (W := fun j y => -F j y) (fun i => (hF i).neg)
    (fun i z hz => neg_eq_iff_eq_neg.mpr (hforce i z hz)) x hx
  have hneg (i : Fin 3) : covD c A i (fun y => -F i y) x = -covD c A i (F i) x := by
    simp [covD, pd, fderiv_fun_neg, smul_sub]
    abel
  simp_rw [hneg] at hc
  rw [Finset.sum_neg_distrib] at hc
  have he (i : Fin 3) :
      c • ((-E i x) * (-E i x + κ • B i x) - (-E i x + κ • B i x) * (-E i x)) =
      c • (B i x * K i x - K i x * B i x) := by
    simp only [K, mul_add, add_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      smul_neg, neg_neg, smul_add, smul_sub]
    abel
  change (∑ i, (covD c A i (F i) x + c • ((-E i x) * (-E i x + κ • B i x) -
    (-E i x + κ • B i x) * (-E i x)))) = 0
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← hc, add_neg_cancel]

/-- The temporal equations on the closed cube imply conservation of the electric
Gauss density there. C² regularity of E supplies a C¹ extension of its velocity,
which agrees on the cube with the covariant curl of the magnetic curvature. -/
theorem gauss_hasDerivAt_zero_on_cube (c : ℂ) {A E : ℝ → Fin 3 → Space → R} (t : ℝ)
    (hA : ∀ i, ContDiff ℝ 2 (A t i))
    (hE : ∀ i, ContDiff ℝ 2 (Function.uncurry (fun s => E s i)))
    (hAt : ∀ i x, x ∈ Set.Icc (0 : Space) 1 → HasDerivAt (fun s => A s i x) (-E t i x) t)
    (hEt : ∀ i x, x ∈ Set.Icc (0 : Space) 1 → HasDerivAt (fun s => E s i x)
      (covCurl c (A t) (magneticField c (A t)) i x) t)
    (x : Space) (hx : x ∈ Set.Icc (0 : Space) 1) :
    HasDerivAt (fun s => ∑ i, covD c (A s) i (E s i) x) 0 t := by
  let W (i : Fin 3) := T001_159.pdt (fun s => E s i) t
  have hW (i : Fin 3) : ContDiff ℝ 1 (W i) :=
    (T001_159.contDiff_pdt_uncurry (hE i)).comp (contDiff_const.prodMk contDiff_id)
  have htime (i : Fin 3) (z : Space) : HasDerivAt (fun s => E s i z) (W i z) t :=
    ((T001_159.contDiff_H_time (hE i) z).differentiable two_ne_zero t).hasDerivAt
  have hz : (∑ i, covD c (A t) i (W i) x) = 0 := by
    rw [covD_eqOn_covCurl_on_cube c (fun i => (hA i).of_le one_le_two)
      (magneticField_regular c hA) hW (fun i z hz => (htime i z).unique (hEt i z hz)) x hx]
    simp
  rw [← hz]
  exact gauss_velocity c t hE x (fun i => hAt i x hx) htime

/-- At every point of the closed cube, the electric Gauss density equals its
initial value throughout the time interval where the temporal equations hold. -/
theorem gauss_eq_on_interval_on_cube (c : ℂ) {A E : ℝ → Fin 3 → Space → R} (a b : ℝ)
    (hA : ∀ s ∈ Set.Icc a b, ∀ i, ContDiff ℝ 2 (A s i))
    (hE : ∀ i, ContDiff ℝ 2 (Function.uncurry (fun s => E s i)))
    (hAt : ∀ s ∈ Set.Icc a b, ∀ i x, x ∈ Set.Icc (0 : Space) 1 →
      HasDerivAt (fun t => A t i x) (-E s i x) s)
    (hEt : ∀ s ∈ Set.Icc a b, ∀ i x, x ∈ Set.Icc (0 : Space) 1 →
      HasDerivAt (fun t => E t i x) (covCurl c (A s) (magneticField c (A s)) i x) s)
    (x : Space) (hx : x ∈ Set.Icc (0 : Space) 1) (t : ℝ) (ht : t ∈ Set.Icc a b) :
    (∑ i, covD c (A t) i (E t i) x) = ∑ i, covD c (A a) i (E a i) x := by
  have hd (s : ℝ) (hs : s ∈ Set.Icc a b) :=
    gauss_hasDerivAt_zero_on_cube c s (hA s hs) hE (hAt s hs) (hEt s hs) x hx
  exact constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Set.mem_Icc_of_Ico hs)).hasDerivWithinAt) t ht

end WeakCurl

section CanonicalVelocity


variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- First variation of one curvature component along a jointly C² connection.
The supplied velocity is the time derivative on the spatial slice. -/
theorem curvature_velocity (c : ℂ) {A : ℝ → Fin 3 → Space → R} {V : Fin 3 → Space → R}
    (t : ℝ) (hA : ∀ i, ContDiff ℝ 2 (Function.uncurry (fun s => A s i)))
    (hV : ∀ i x, HasDerivAt (fun s => A s i x) (V i x) t) (j k : Fin 3) (x : Space) :
    HasDerivAt (fun s => curvatureComponent c (A s) j k x)
      (covD c (A t) j (V k) x - covD c (A t) k (V j) x) t := by
  have hp (i l : Fin 3) : HasDerivAt (fun s => pd i (A s l) x) (pd i (V l) x) t := by
    have hv : T001_159.pdt (fun s => A s l) t = V l := funext fun y => (hV l y).deriv
    rw [← hv]
    exact T001_159.pdt_pd_comm (hA l) i t x
  have hd := ((hp j k).sub (hp k j)).add
    ((((hV j x).mul (hV k x)).sub ((hV k x).mul (hV j x))).const_smul c)
  change HasDerivAt _ _ _ at hd
  apply hd.congr_deriv
  simp only [covD, smul_sub, smul_add]
  abel

theorem magnetic_velocity (c : ℂ) {A : ℝ → Fin 3 → Space → R} {V : Fin 3 → Space → R}
    (t : ℝ) (hA : ∀ i, ContDiff ℝ 2 (Function.uncurry (fun s => A s i)))
    (hV : ∀ i x, HasDerivAt (fun s => A s i x) (V i x) t) (i : Fin 3) (x : Space) :
    HasDerivAt (fun s => magneticField c (A s) i x) (covCurl c (A t) V i x) t := by
  fin_cases i
  · exact curvature_velocity c t hA hV 1 2 x
  · exact curvature_velocity c t hA hV 2 0 x
  · exact curvature_velocity c t hA hV 0 1 x

omit [CompleteSpace R] in
/-- Linearity in the vector field at a fixed connection. -/
theorem covCurl_add_smul (c κ : ℂ) (A B E : Fin 3 → Space → R)
    (hB : ∀ i, Differentiable ℝ (B i)) (hE : ∀ i, Differentiable ℝ (E i))
    (i : Fin 3) (x : Space) :
    covCurl c A (fun j y => B j y + κ • E j y) i x =
      covCurl c A B i x + κ • covCurl c A E i x := by
  have h (j k : Fin 3) :
      covD c A j (fun y => B k y + κ • E k y) x =
        covD c A j (B k) x + κ • covD c A j (E k) x := by
    unfold covD
    rw [pd_add (F := B k) (G := fun y => κ • E k y) (hB k x) ((hE k x).const_smul κ), pd_const_smul κ (hE k x)]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_comm c κ]
    abel
  fin_cases i <;> simp [covCurl, h, smul_sub] <;> abel

omit [CompleteSpace R] in
theorem covCurl_neg (c : ℂ) (A E : Fin 3 → Space → R) (i : Fin 3) (x : Space) :
    covCurl c A (fun j y => -E j y) i x = -covCurl c A E i x := by
  have h (j k : Fin 3) : covD c A j (fun y => -E k y) x = -covD c A j (E k) x := by
    simp [covD, pd, fderiv_fun_neg, smul_sub]
    abel
  fin_cases i <;> simp [covCurl, h] <;> abel

end CanonicalVelocity

section HamiltonianVariation

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- Pointwise trace pairing of spatial vectors, in the order displayed. -/
def vectorPair (τ : R →L[ℂ] ℂ) (U V : Fin 3 → Space → R) (x : Space) : ℂ :=
  ∑ i, τ (U i x * V i x)

/-- Outward surface term in the first variation of the magnetic energy.
For cyclic τ, each component is τ applied to the corresponding component of V × C. -/
def curlCurrent (τ : R →L[ℂ] ℂ) (V C : Fin 3 → Space → R) : Fin 3 → Space → ℂ :=
  ![fun x => τ (C 2 x * V 1 x) - τ (C 1 x * V 2 x),
    fun x => τ (C 0 x * V 2 x) - τ (C 2 x * V 0 x),
    fun x => τ (C 1 x * V 0 x) - τ (C 0 x * V 1 x)]

def outwardFlux (f : Fin 3 → Space → ℂ) : ℂ :=
  ∑ i : Fin 3, ((∫ y in Icc (0 : Fin 2 → ℝ) 1, f i (i.insertNth 1 y)) -
      ∫ y in Icc (0 : Fin 2 → ℝ) 1, f i (i.insertNth 0 y))

omit [CompleteSpace R] in
theorem curl_current_divergence (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a*b) = τ (b*a))
    (c : ℂ) (A C V : Fin 3 → Space → R) (hC : ∀ i, Differentiable ℝ (C i))
    (hV : ∀ i, Differentiable ℝ (V i)) (x : Space) :
    (∑ i, pd i (curlCurrent τ V C i) x) =
      vectorPair τ C (covCurl c A V) x - vectorPair τ (covCurl c A C) V x := by
  have ht (i j k : Fin 3) := pd_trace_covD τ hτ c A i (hC j x) (hV k x)
  have hd (j k : Fin 3) : DifferentiableAt ℝ (fun y => τ (C j y * V k y)) x :=
    (τ.restrictScalars ℝ).differentiableAt.comp x ((hC j x).mul (hV k x))
  simp only [Fin.sum_univ_three, vectorPair, covCurl, curlCurrent,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    pd_sub (hd _ _) (hd _ _), ht, mul_sub, sub_mul, map_sub]
  abel

omit [CompleteSpace R] in
/-- Covariant curl integration by parts on the closed unit cube, with the six face integrals. -/
theorem curl_integration_by_parts (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a*b) = τ (b*a))
    (c : ℂ) (A C V : Fin 3 → Space → R) (hA : ∀ i, Continuous (A i))
    (hC : ∀ i, ContDiff ℝ 1 (C i)) (hV : ∀ i, ContDiff ℝ 1 (V i)) :
    (∫ x in Icc (0 : Space) 1, vectorPair τ C (covCurl c A V) x) =
      (∫ x in Icc (0 : Space) 1, vectorPair τ (covCurl c A C) V x) +
        outwardFlux (curlCurrent τ V C) := by
  have hc (j k : Fin 3) : ContDiff ℝ 1 (fun x => τ (C j x * V k x)) :=
    (τ.restrictScalars ℝ).contDiff.comp ((hC j).mul (hV k))
  have hf (i : Fin 3) : ContDiff ℝ 1 (curlCurrent τ V C i) := by
    fin_cases i <;> apply (hc _ _).sub (hc _ _)
  have hd : Continuous fun x => ∑ i, pd i (curlCurrent τ V C i) x :=
    continuous_finsetSum _ fun i _ => ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdiv : (∫ x in Icc (0 : Space) 1, ∑ i, pd i (curlCurrent τ V C i) x) =
      outwardFlux (curlCurrent τ V C) :=
    integral_divergence_of_hasFDerivAt_off_countable' (0 : Space) 1 zero_le_one
      _ _ ∅ Set.countable_empty (fun i => (hf i).continuous.continuousOn)
      (fun x _ i => ((hf i).differentiable one_ne_zero x).hasFDerivAt) hd.integrableOn_Icc
  have hcurl (W : Fin 3 → Space → R) (hW : ∀ i, ContDiff ℝ 1 (W i)) (i : Fin 3) :
      Continuous (covCurl c A W i) := by
    fin_cases i <;> apply (continuous_covD c hA _ (hW _)).sub (continuous_covD c hA _ (hW _))
  have hp (U W : Fin 3 → Space → R) (hU : ∀ i, Continuous (U i)) (hW : ∀ i, Continuous (W i)) :
      Continuous (vectorPair τ U W) :=
    continuous_finsetSum _ fun i _ => τ.continuous.comp ((hU i).mul (hW i))
  simp_rw [curl_current_divergence τ hτ c A C V
    (fun i => (hC i).differentiable one_ne_zero) (fun i => (hV i).differentiable one_ne_zero)] at hdiv
  rw [integral_sub (hp _ _ (fun i => (hC i).continuous) (hcurl _ hV)).integrableOn_Icc
    (hp _ _ (hcurl _ hC) (fun i => (hV i).continuous)).integrableOn_Icc] at hdiv
  linear_combination hdiv

/-- Normalized quadratic energy density. -/
def energyDensity (τ : R →L[ℂ] ℂ) (E B : Fin 3 → Space → R) (x : Space) : ℂ :=
  (vectorPair τ E E x + vectorPair τ B B x) / 2

omit [CompleteSpace R] in
theorem energyDensity_velocity (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a*b) = τ (b*a)) (κ : ℂ)
    {B P : ℝ → Fin 3 → Space → R} (dB dP : Fin 3 → Space → R) (t : ℝ) (x : Space)
    (hb : ∀ i, HasDerivAt (fun s => B s i x) (dB i x) t)
    (hp : ∀ i, HasDerivAt (fun s => P s i x) (dP i x) t) :
    let E := fun s i y => κ • B s i y - P s i y
    HasDerivAt (fun s => energyDensity τ (E s) (B s) x)
      (vectorPair τ (fun i y => B t i y + κ • E t i y) dB x - vectorPair τ (E t) dP x) t := by
  intro E
  have quad (U : ℝ → Fin 3 → Space → R) (dU : Fin 3 → Space → R)
      (hU : ∀ i, HasDerivAt (fun s => U s i x) (dU i x) t) :
      HasDerivAt (fun s => vectorPair τ (U s) (U s) x) (2 * vectorPair τ (U t) dU x) t := by
    have h (i : Fin 3) := (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ((hU i).mul (hU i))
    have ht (i : Fin 3) : HasDerivAt (fun s => τ (U s i x * U s i x))
        (2 * τ (U t i x * dU i x)) t := by
      apply (h i).congr_deriv
      change τ (_ + _) = _
      rw [map_add, hτ (dU i x) (U t i x)]
      ring
    simpa [vectorPair, Finset.mul_sum] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ht i)
  have he (i : Fin 3) : HasDerivAt (fun s => E s i x) (κ • dB i x - dP i x) t :=
    ((hb i).const_smul κ).sub (hp i)
  have h := ((quad E (fun i y => κ • dB i y - dP i y) he).add (quad B _ hb)).div_const (2 : ℂ)
  apply h.congr_deriv
  simp only [vectorPair, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, map_sub, map_add,
    map_smul, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end HamiltonianVariation

section ChargeEvolution

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- Joint continuity of a time-dependent field and its first time derivative on
the ambient space. It gives local uniform bounds on the compact integration box. -/
structure RegularTimeField (F V : ℝ → Fin 3 → Space → R) : Prop where
  continuous_field : ∀ i, Continuous fun z : ℝ × Space => F z.1 i z.2
  continuous_velocity : ∀ i, Continuous fun z : ℝ × Space => V z.1 i z.2
  time_derivative : ∀ t i x, HasDerivAt (fun s => F s i x) (V t i x) t

/-- Time variation of the smeared gradient pairing with a fixed test field. -/
def chargeRate (τ : R →L[ℂ] ℂ) (c : ℂ) (A P dA dP : Fin 3 → Space → R)
    (u : Space → R) : ℂ :=
  ∫ x in Icc (0 : Space) 1, ∑ i, τ (dP i x * covD c A i u x +
    P i x * (c • (dA i x * u x - u x * dA i x)))

set_option maxHeartbeats 800000 in
/-- Differentiation of the smeared charge on the closed unit cube, at any real
time of an ambient field. The derivative acts on both canonical fields. -/
theorem hasDerivAt_smearedGradient (τ : R →L[ℂ] ℂ) (c : ℂ)
    {A P dA dP : ℝ → Fin 3 → Space → R} (hA : RegularTimeField A dA)
    (hP : RegularTimeField P dP) {u : Space → R} (hu : ContDiff ℝ 1 u) (t : ℝ) :
    HasDerivAt (fun s => smearedGradient τ c (A s) (P s) u)
      (chargeRate τ c (A t) (P t) (dA t) (dP t) u) t := by
  let F (s : ℝ) (x : Space) := ∑ i, τ (P s i x * covD c (A s) i u x)
  let V (s : ℝ) (x : Space) := ∑ i, τ (dP s i x * covD c (A s) i u x +
    P s i x * (c • (dA s i x * u x - u x * dA s i x)))
  have huc : Continuous fun z : ℝ × Space => u z.2 := hu.continuous.comp continuous_snd
  have hDu (i : Fin 3) : Continuous fun z : ℝ × Space => covD c (A z.1) i u z.2 := by
    have hpd : Continuous (pd i u) := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hpd.comp continuous_snd).add ((((hA.continuous_field i).mul huc).sub
      (huc.mul (hA.continuous_field i))).const_smul c)
  have hcF : Continuous (Function.uncurry F) := continuous_finsetSum _ fun i _ =>
    τ.continuous.comp ((hP.continuous_field i).mul (hDu i))
  have hcV : Continuous (Function.uncurry V) := continuous_finsetSum _ fun i _ =>
    τ.continuous.comp (((hP.continuous_velocity i).mul (hDu i)).add ((hP.continuous_field i).mul
      ((((hA.continuous_velocity i).mul huc).sub (huc.mul (hA.continuous_velocity i))).const_smul c)))
  have hline (s : ℝ) (x : Space) : HasDerivAt (fun w => F w x) (V s x) s := by
    apply HasDerivAt.fun_sum
    intro i _
    have ha := hA.time_derivative s i x
    have hd : HasDerivAt (fun w => covD c (A w) i u x)
        (c • (dA s i x * u x - u x * dA s i x)) s :=
      ((((ha.mul_const (u x)).sub (ha.const_mul (u x))).const_smul c).const_add (pd i u x))
    exact (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s ((hP.time_derivative s i x).mul hd)
  have hshift : Continuous fun z : ℝ × Space => (z.1 + t, z.2) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have h := hasDerivAt_cubeIntegral (fun s => F (s + t)) (fun s => V (s + t))
    (hcF.comp hshift) (hcV.comp hshift) (fun x s => (hline (s + t) x).comp_add_const s t)
  have h₀ : HasDerivAt (fun s => ∫ x in Icc (0 : Space) 1, F (s + t) x)
      (∫ x in Icc (0 : Space) 1, V t x) (t - t) := by simpa using h
  change HasDerivAt (fun s => ∫ x in Icc (0 : Space) 1, F s x)
    (∫ x in Icc (0 : Space) 1, V t x) t
  simpa only [sub_add_cancel] using h₀.comp_sub_const t t

/-- Cyclically moving the test through a trace turns the connection variation
into its pairing with the configuration derivative of the charge. -/
theorem trace_charge_variation (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : ℂ) (p a u : R) :
    τ (p * (c • (a * u - u * a))) = τ (a * (c • (u * p - p * u))) := by
  simp only [mul_smul_comm, map_smul, mul_sub, map_sub]
  rw [hτ p (a * u), mul_assoc, ← mul_assoc p u a, hτ (p * u) a]

/-- The coefficient of the test after covariant integration by parts. -/
theorem trace_charge_variation_div (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : ℂ) (p a u : R) :
    τ (p * (c • (a * u - u * a))) = -τ ((c • (a * p - p * a)) * u) := by
  simp only [mul_smul_comm, smul_mul_assoc, map_smul, mul_sub, sub_mul, map_sub, mul_assoc]
  rw [← mul_assoc p u a, hτ (p * u) a]
  simp only [smul_eq_mul]
  ring

/-- If the linearized covariant divergence vanishes, only the change in normal
momentum on the six oriented faces contributes to the charge rate. -/
theorem chargeRate_eq_faceFlux (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : ℂ) {A P dA dP : Fin 3 → Space → R} {u : Space → R}
    (hA : ∀ i, Continuous (A i)) (hdP : ∀ i, ContDiff ℝ 1 (dP i)) (hu : ContDiff ℝ 1 u)
    (hloc : ∀ x ∈ Icc (0 : Space) 1, (∑ i, (covD c A i (dP i) x +
      c • (dA i x * P i x - P i x * dA i x))) = 0) :
    chargeRate τ c A P dA dP u = faceFlux τ dP u := by
  have hg : Continuous fun x => ∑ i, τ (dP i x * covD c A i u x) :=
    continuous_finsetSum _ fun i _ => τ.continuous.comp
      ((hdP i).continuous.mul (continuous_covD c hA i hu))
  have hb : Continuous fun x => τ ((∑ i, covD c A i (dP i) x) * u x) :=
    τ.continuous.comp ((continuous_finsetSum _ fun i _ => continuous_covD c hA i (hdP i)).mul
      hu.continuous)
  have hsplit : chargeRate τ c A P dA dP u =
      smearedGradient τ c A dP u + smearedBulk τ c A dP u := by
    unfold chargeRate smearedGradient smearedBulk
    rw [← integral_add hg.integrableOn_Icc hb.integrableOn_Icc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have he := hloc x hx
    rw [Finset.sum_add_distrib, add_eq_zero_iff_eq_neg] at he
    simp only [map_add, Finset.sum_add_distrib, trace_charge_variation_div τ hτ,
      he, neg_mul, map_neg, Finset.sum_mul, map_sum, Finset.sum_neg_distrib]
  rw [hsplit, covariant_integration_by_parts τ hτ c hA hdP hu, sub_add_cancel]

/-- The bulk canonical bracket in the order of its two arguments. The four
fields are the configuration and momentum derivatives of the first and second
functionals in that order. Surface variations of a Hamiltonian must be treated
when identifying this expression with its Poisson bracket on a phase space. -/
def bulkPoisson (τ : R →L[ℂ] ℂ) (hA hP qA qP : Fin 3 → Space → R) : ℂ :=
  ∫ x in Icc (0 : Space) 1, ∑ i, τ (hA i x * qP i x - hP i x * qA i x)

/-- In canonical Hamiltonian evolution the variational derivatives of the
Hamiltonian are minus the momentum velocity and the connection velocity,
respectively. The ordered bulk bracket equals minus the charge rate. -/
theorem bulkPoisson_charge (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : ℂ) (A P dA dP : Fin 3 → Space → R) (u : Space → R) :
    bulkPoisson τ (fun i x => -dP i x) dA (fun i x => c • (u x * P i x - P i x * u x))
      (fun i => covD c A i u) = -chargeRate τ c A P dA dP u := by
  unfold bulkPoisson chargeRate
  rw [← integral_neg]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  simp only [← Finset.sum_neg_distrib, neg_mul, map_sub, map_neg, map_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_charge_variation τ hτ c (P i x) (dA i x) (u x)]
  abel

/-- Fixed normal momentum on each face has zero normal time variation there.
Its pairing with any test field has vanishing net flux. -/
theorem faceFlux_fixed_normal (τ : R →L[ℂ] ℂ) (dP : Fin 3 → Space → R) (u : Space → R)
    (hf : ∀ (i : Fin 3) (y : Fin 2 → ℝ), y ∈ Icc 0 1 →
      dP i (i.insertNth 1 y) = 0 ∧ dP i (i.insertNth 0 y) = 0) : faceFlux τ dP u = 0 := by
  apply faceFlux_eq_zero_of_matching
  intro i y hy
  simp [(hf i y hy).1, (hf i y hy).2]

/-- A linear variation in both canonical fields identifies both derivatives of
the smeared charge. The gradient of the smearing appears in the momentum slot,
and the commutator with the momentum appears in the configuration slot. -/
theorem firstVariation_charge (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : ℂ) (A P V W : Fin 3 → Space → R) {u : Space → R}
    (hA : ∀ i, Continuous (A i)) (hP : ∀ i, Continuous (P i))
    (hV : ∀ i, Continuous (V i)) (hW : ∀ i, Continuous (W i)) (hu : ContDiff ℝ 1 u) :
    HasDerivAt (fun s : ℝ => smearedGradient τ c (fun i x => A i x + s • V i x)
      (fun i x => P i x + s • W i x) u)
      (∫ x in Icc (0 : Space) 1, ∑ i, (τ (W i x * covD c A i u x) +
        τ (V i x * (c • (u x * P i x - P i x * u x))))) 0 := by
  have affine (F G : Fin 3 → Space → R) (hF : ∀ i, Continuous (F i))
      (hG : ∀ i, Continuous (G i)) :
      RegularTimeField (fun s i x => F i x + s • G i x) (fun _ i x => G i x) := by
    refine ⟨fun i => ?_, fun i => (hG i).comp continuous_snd, ?_⟩
    · exact ((hF i).comp continuous_snd).add (continuous_fst.smul ((hG i).comp continuous_snd))
    · intro s i x
      simpa using ((hasDerivAt_id s).smul_const (G i x)).const_add (F i x)
  have he := hasDerivAt_smearedGradient τ c (affine A V hA hV) (affine P W hP hW) hu 0
  convert he using 1
  unfold chargeRate
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  simp only [zero_smul, add_zero, map_add]
  rw [trace_charge_variation τ hτ c (P i x) (V i x) (u x)]

/-- The two Hamiltonian statements on the box, with the surface term retained. -/
theorem charge_boundary_law (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : ℂ) {A P dA dP : ℝ → Fin 3 → Space → R} (hA : RegularTimeField A dA)
    (hP : RegularTimeField P dP) {u : Space → R} (hu : ContDiff ℝ 1 u) (t : ℝ)
    (hdP : ∀ i, ContDiff ℝ 1 (dP t i))
    (hloc : ∀ x ∈ Icc (0 : Space) 1, (∑ i, (covD c (A t) i (dP t i) x +
      c • (dA t i x * P t i x - P t i x * dA t i x))) = 0) :
    HasDerivAt (fun s => smearedGradient τ c (A s) (P s) u) (faceFlux τ (dP t) u) t ∧
    bulkPoisson τ (fun i x => -dP t i x) (dA t)
      (fun i x => c • (u x * P t i x - P t i x * u x)) (fun i => covD c (A t) i u) =
      -faceFlux τ (dP t) u := by
  have he := chargeRate_eq_faceFlux τ hτ c (A := A t) (P := P t) (dA := dA t)
    (fun i => (hA.continuous_field i).comp (continuous_const.prodMk continuous_id))
    hdP hu hloc
  exact ⟨he ▸ hasDerivAt_smearedGradient τ c hA hP hu t,
    (bulkPoisson_charge τ hτ c (A t) (P t) (dA t) (dP t) u).trans (congrArg Neg.neg he)⟩

/-- The normal momentum is held at its initial value on both faces in each
direction. Tangential components are unrestricted. -/
def FixedNormalMomentum (P : ℝ → Fin 3 → Space → R) : Prop :=
  ∀ s (i : Fin 3) (y : Fin 2 → ℝ), y ∈ Icc 0 1 →
    P s i (i.insertNth 1 y) = P 0 i (i.insertNth 1 y) ∧
    P s i (i.insertNth 0 y) = P 0 i (i.insertNth 0 y)

/-- Under the charge boundary law, a stationary charge is equivalent to zero
net outward flux of the momentum velocity. Periodic data, a test with zero
Dirichlet values, and fixed normal momentum each suffice. -/
theorem charge_conservation_cases (τ : R →L[ℂ] ℂ) {P dP : ℝ → Fin 3 → Space → R}
    (hP : RegularTimeField P dP) (u : Space → R) {Q : ℝ → ℂ} {t : ℝ}
    (hQ : HasDerivAt Q (faceFlux τ (dP t) u) t) :
    (deriv Q t = 0 ↔ faceFlux τ (dP t) u = 0) ∧
    (((∀ s i, Periodic3 (P s i)) ∧ Periodic3 u) ∨ ConstantOnFaces u 0 ∨ FixedNormalMomentum P →
      deriv Q t = 0) := by
  rw [hQ.deriv]
  refine ⟨Iff.rfl, ?_⟩
  rintro (⟨hp, hu⟩ | hu | hf)
  · apply faceFlux_periodic τ _ hu
    intro i j x
    have he : (fun s => P s i (x + Pi.single j 1)) = fun s => P s i x :=
      funext fun s => hp s i j x
    have hv := hP.time_derivative t i (x + Pi.single j 1)
    rw [he] at hv
    exact hv.unique (hP.time_derivative t i x)
  · exact faceFlux_zero_boundary τ _ hu
  · apply faceFlux_fixed_normal
    intro i y hy
    have fixed {x : Space} (h : ∀ s, P s i x = P 0 i x) : dP t i x = 0 := by
      have hv := hP.time_derivative t i x
      rw [show (fun s => P s i x) = fun _ => P 0 i x from funext h] at hv
      exact hv.unique (hasDerivAt_const _ _)
    exact ⟨fixed (fun s => (hf s i y hy).1), fixed (fun s => (hf s i y hy).2)⟩

end ChargeEvolution

section HamiltonianIntegral

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

omit [CompleteSpace R] in
theorem energy_variation_ibp (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a*b) = τ (b*a)) (c : ℂ)
    (A C V : Fin 3 → Space → R) (G : Space → ℂ) (hA : ∀ i, Continuous (A i))
    (hC : ∀ i, ContDiff ℝ 1 (C i)) (hV : ∀ i, ContDiff ℝ 1 (V i)) (hG : Continuous G) :
    (∫ x in Icc (0 : Space) 1, vectorPair τ C (covCurl c A V) x - G x) =
    (∫ x in Icc (0 : Space) 1, vectorPair τ (covCurl c A C) V x - G x) +
      outwardFlux (curlCurrent τ V C) := by
  have hcurl (G : Fin 3 → Space → R) (hG : ∀ i, ContDiff ℝ 1 (G i)) (i : Fin 3) :
      Continuous (covCurl c A G i) := by
    fin_cases i <;> apply (continuous_covD c hA _ (hG _)).sub (continuous_covD c hA _ (hG _))
  have hpair (U G : Fin 3 → Space → R) (hU : ∀ i, Continuous (U i)) (hG : ∀ i, Continuous (G i)) :
      Continuous (vectorPair τ U G) :=
    continuous_finsetSum _ fun i _ => τ.continuous.comp ((hU i).mul (hG i))
  rw [integral_sub (hpair _ _ (fun i => (hC i).continuous) (hcurl _ hV)).integrableOn_Icc
        hG.integrableOn_Icc,
      integral_sub (hpair _ _ (hcurl _ hC) (fun i => (hV i).continuous)).integrableOn_Icc
        hG.integrableOn_Icc, curl_integration_by_parts τ hτ c A C V hA hC hV]
  abel

omit [CompleteSpace R] in
/-- The derivative of the integrated quadratic density for a regular path of
magnetic fields and canonical momenta. Joint continuity on the ambient space
gives integrable bounds on the compact cube. -/
theorem energy_path_derivative (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a*b) = τ (b*a)) (κ : ℂ)
    {B P L W : ℝ → Fin 3 → Space → R} (hB : RegularTimeField B L) (hP : RegularTimeField P W) :
    let E := fun s i y => κ • B s i y - P s i y
    HasDerivAt (fun s => ∫ x in Icc (0 : Space) 1, energyDensity τ (E s) (B s) x)
      (∫ x in Icc (0 : Space) 1, vectorPair τ (fun i y => B 0 i y + κ • E 0 i y) (L 0) x -
        vectorPair τ (E 0) (W 0) x) 0 := by
  intro E
  have hcE (i : Fin 3) : Continuous fun z : ℝ × Space => E z.1 i z.2 :=
    ((hB.continuous_field i).const_smul κ).sub (hP.continuous_field i)
  have hcPair (U G : ℝ → Fin 3 → Space → R)
      (hu : ∀ i, Continuous fun z : ℝ × Space => U z.1 i z.2)
      (hg : ∀ i, Continuous fun z : ℝ × Space => G z.1 i z.2) :
      Continuous fun z : ℝ × Space => vectorPair τ (U z.1) (G z.1) z.2 :=
    continuous_finsetSum _ fun i _ => τ.continuous.comp ((hu i).mul (hg i))
  let C := fun (s : ℝ) (i : Fin 3) (y : Space) => B s i y + κ • E s i y
  have hcC (i : Fin 3) : Continuous fun z : ℝ × Space => C z.1 i z.2 :=
    (hB.continuous_field i).add ((hcE i).const_smul κ)
  exact hasDerivAt_cubeIntegral (fun s x => energyDensity τ (E s) (B s) x)
    (fun s x => vectorPair τ (C s) (L s) x - vectorPair τ (E s) (W s) x)
    (((hcPair E E hcE hcE).add (hcPair B B hB.continuous_field hB.continuous_field)).div_const (2 : ℂ))
    ((hcPair C L hcC hB.continuous_velocity).sub (hcPair E W hcE hP.continuous_velocity))
    (fun x s => energyDensity_velocity τ hτ κ (B := B) (P := P) (L s) (W s) s x
      (fun i => hB.time_derivative s i x) (fun i => hP.time_derivative s i x))

omit [CompleteSpace R] in
/-- The first variation of the Hamiltonian on the unit cube. The magnetic
velocity along the connection variation V is its covariant curl. This
kinematic hypothesis follows from `magnetic_velocity` for jointly C²
connections. The six face integrals are retained. -/
theorem firstVariation_energy (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a*b) = τ (b*a)) (c κ : ℂ)
    (A V : Fin 3 → Space → R) {B P L W : ℝ → Fin 3 → Space → R}
    (hB : RegularTimeField B L) (hP : RegularTimeField P W)
    (hL : L 0 = covCurl c A V) (hA : ∀ i, Continuous (A i)) (hV : ∀ i, ContDiff ℝ 1 (V i))
    (hB₀ : ∀ i, ContDiff ℝ 1 (B 0 i)) (hP₀ : ∀ i, ContDiff ℝ 1 (P 0 i)) :
    let E := fun s i y => κ • B s i y - P s i y
    let C := fun i y => B 0 i y + κ • E 0 i y
    HasDerivAt (fun s => ∫ x in Icc (0 : Space) 1, energyDensity τ (E s) (B s) x)
      ((∫ x in Icc (0 : Space) 1, vectorPair τ (covCurl c A C) V x - vectorPair τ (E 0) (W 0) x) +
        outwardFlux (curlCurrent τ V C)) 0 := by
  intro E C
  have hd := energy_path_derivative τ hτ κ hB hP
  apply hd.congr_deriv
  rw [hL]
  have he (i : Fin 3) : ContDiff ℝ 1 (E 0 i) := ((hB₀ i).const_smul κ).sub (hP₀ i)
  have hC (i : Fin 3) : ContDiff ℝ 1 (C i) := (hB₀ i).add ((he i).const_smul κ)
  apply energy_variation_ibp τ hτ c A C V _ hA hC hV
  exact continuous_finsetSum _ fun i _ => τ.continuous.comp
    ((he i).continuous.mul ((hP.continuous_velocity i).comp (continuous_const.prodMk continuous_id)))

/-- Substitution of both bulk Hamilton equations gives the charge law without
a separate assumption on the linearized momentum divergence. -/
theorem canonical_charge_law (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a*b) = τ (b*a)) (c κ : ℂ)
    {A P dA dP : ℝ → Fin 3 → Space → R} (hA : RegularTimeField A dA) (hP : RegularTimeField P dP)
    {u : Space → R} (hu : ContDiff ℝ 1 u) (t : ℝ) (E : Fin 3 → Space → R)
    (hAx : ∀ i, ContDiff ℝ 2 (A t i))
    (hE : ∀ i, ContDiff ℝ 1 (E i)) (hdP : ∀ i, ContDiff ℝ 1 (dP t i))
    (hshift : ∀ i x, x ∈ Icc (0 : Space) 1 → P t i x = -E i x + κ • magneticField c (A t) i x)
    (ha : ∀ i x, x ∈ Icc (0 : Space) 1 → dA t i x = -E i x)
    (hp : ∀ i x, x ∈ Icc (0 : Space) 1 → dP t i x =
      -covCurl c (A t) (fun j y => magneticField c (A t) j y + κ • E j y) i x) :
    HasDerivAt (fun s => smearedGradient τ c (A s) (P s) u) (faceFlux τ (dP t) u) t ∧
    bulkPoisson τ (fun i x => -dP t i x) (dA t)
      (fun i x => c • (u x * P t i x - P t i x * u x)) (fun i => covD c (A t) i u) =
      -faceFlux τ (dP t) u := by
  apply charge_boundary_law τ hτ c hA hP hu t hdP
  intro x hx
  simp only [ha _ x hx, hshift _ x hx]
  exact linearized_gauss_shifted_on_cube c κ hAx hE hdP hp x hx

end HamiltonianIntegral

section CartanExample

/-- A real multiple of the third Pauli matrix, in the Hermitian convention. -/
def cartanZ (a : ℝ) : Mat := a • pauli 0 0 1

theorem cartanZ_colour (a : ℝ) : (cartanZ a).IsHermitian ∧ (cartanZ a).trace = 0 := by
  constructor
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [cartanZ, pauli, conjTranspose_apply, Complex.real_smul]
  · simp [cartanZ, pauli, trace_fin_two]

theorem cartan_comm (a b : ℝ) : cartanZ a * cartanZ b - cartanZ b * cartanZ a = 0 := by
  simp [cartanZ, smul_smul, mul_comm a b]

theorem cartan_deriv {f : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f b a) :
    HasDerivAt (fun r => cartanZ (f r)) (cartanZ b) a := hf.smul_const _

/-- A polynomial connection with just one nonzero spatial component. -/
def cartanA (t : ℝ) (i : Fin 3) (x : Space) : Mat :=
  cartanZ (if i = 2 then -(x 0 ^ 2 + t ^ 2) / 2 else 0)

def cartanE (t : ℝ) (i : Fin 3) (_ : Space) : Mat := cartanZ (if i = 2 then t else 0)

def cartanB (i : Fin 3) (x : Space) : Mat := cartanZ (if i = 1 then x 0 else 0)

/-- Smearing in the same colour direction, linear in the last coordinate. -/
def cartanTest (x : Space) : Mat := cartanZ (x 2)

theorem pd_cartan_coord {f : ℝ → ℝ} (i k : Fin 3) (x : Space) {d : ℝ}
    (hf : HasDerivAt f d (x k)) :
    pd i (fun y : Space => cartanZ (f (y k))) x = cartanZ (if i = k then d else 0) := by
  apply pd_eq_of_line
  · exact ((hf.differentiableAt.comp x (differentiableAt_apply k x)).smul_const _)
  · by_cases h : i = k
    · subst k
      simpa [cartanZ] using! hf.smul_const (pauli 0 0 1)
    · simpa [h, Function.update_of_ne (Ne.symm h), cartanZ] using!
        hasDerivAt_const (x i) (cartanZ (f (x k)))

theorem quad_deriv (r t : ℝ) :
    HasDerivAt (fun s : ℝ => -(s ^ 2 + t ^ 2) / 2) (-r) r := by
  convert ((((hasDerivAt_pow 2 r).add_const (t ^ 2)).neg).div_const 2) using 1; ring

theorem pd_cartanA (t : ℝ) (i j : Fin 3) (x : Space) :
    pd i (cartanA t j) x = cartanZ (if j = 2 ∧ i = 0 then -x 0 else 0) := by
  unfold cartanA
  by_cases h : j = 2
  · simpa [h] using pd_cartan_coord i 0 x (quad_deriv (x 0) t)
  · simp [h, pd_const, cartanZ]

/-- The spatial dual of the curvature is linear in the first coordinate and
independent of time. All commutators vanish in this colour direction. -/
theorem cartan_magnetic (c : ℂ) (t : ℝ) : magneticField c (cartanA t) = cartanB := by
  funext i x
  fin_cases i <;>
    simp [magneticField, curvatureComponent, linearCurvature, pd_cartanA, cartanA,
      cartanB, cartanZ]

/-- The electric field satisfies the pointwise Gauss equation. -/
theorem cartan_gauss (c : ℂ) (t : ℝ) (x : Space) :
    (∑ i, covD c (cartanA t) i (cartanE t i) x) = 0 := by
  unfold covD cartanA cartanE
  simp [cartan_comm, pd_const]

/-- The time derivative of the connection is minus the electric field. -/
theorem cartanA_time (t : ℝ) (i : Fin 3) (x : Space) :
    HasDerivAt (fun s => cartanA s i x) (-cartanE t i x) t := by
  by_cases h : i = 2
  · simpa [cartanA, cartanE, h, cartanZ, add_comm] using cartan_deriv (quad_deriv t (x 0))
  · simpa [cartanA, cartanE, h, cartanZ] using! hasDerivAt_const t (0 : Mat)

/-- Explicit canonical momentum and magnetic intensity for a real constant shift. -/
def cartanP (k t : ℝ) (i : Fin 3) (x : Space) : Mat :=
  cartanZ (if i = 2 then -t else if i = 1 then k * x 0 else 0)

def cartanH (k t : ℝ) (i : Fin 3) (x : Space) : Mat :=
  cartanZ (if i = 1 then x 0 else if i = 2 then k * t else 0)

theorem cartanP_eq (c : ℂ) (k t : ℝ) (i : Fin 3) (x : Space) :
    cartanP k t i x = -cartanE t i x + (k : ℂ) • magneticField c (cartanA t) i x := by
  rw [cartan_magnetic]
  fin_cases i <;> simp [cartanP, cartanE, cartanB, cartanZ, ← Complex.coe_smul, smul_smul]

theorem cartanH_eq (c : ℂ) (k t : ℝ) (i : Fin 3) (x : Space) :
    cartanH k t i x = magneticField c (cartanA t) i x + (k : ℂ) • cartanE t i x := by
  rw [cartan_magnetic]
  fin_cases i <;> simp [cartanH, cartanE, cartanB, cartanZ, ← Complex.coe_smul, smul_smul]

theorem covD_cartanH (c : ℂ) (k t : ℝ) (i j : Fin 3) (x : Space) :
    covD c (cartanA t) i (cartanH k t j) x =
      cartanZ (if j = 1 ∧ i = 0 then 1 else 0) := by
  simp only [covD, cartanA, cartanH, cartan_comm, smul_zero, add_zero]
  unfold cartanH
  by_cases h : j = 1
  · simpa [h] using pd_cartan_coord i 0 x (hasDerivAt_id (x 0))
  · simp [h, pd_const, cartanZ]

/-- The momentum derivative equals minus the cyclic covariant curl of the
magnetic intensity. -/
theorem cartanP_time (c : ℂ) (k t : ℝ) (i : Fin 3) (x : Space) :
    HasDerivAt (fun s => cartanP k s i x)
      (-(covD c (cartanA t) (i+1) (cartanH k t (i+2)) x -
         covD c (cartanA t) (i+2) (cartanH k t (i+1)) x)) t := by
  simp only [covD_cartanH]
  fin_cases i
  · simpa [cartanP, cartanZ] using! hasDerivAt_const t (0 : Mat)
  · simpa [cartanP, cartanZ] using! hasDerivAt_const t (cartanZ (k * x 0))
  · simpa [cartanP, cartanZ] using (cartan_deriv (hasDerivAt_neg t))

theorem covD_cartanTest (c : ℂ) (t : ℝ) (i : Fin 3) (x : Space) :
    covD c (cartanA t) i cartanTest x = cartanZ (if i = 2 then 1 else 0) := by
  unfold covD cartanA cartanTest
  simpa [cartan_comm] using
    pd_cartan_coord i 2 x (hasDerivAt_id (x 2))

/-- The unrestricted smeared generator evaluates to a nonconstant function
of time on this solution of the bulk equations. -/
theorem cartan_charge (c : ℂ) (k t : ℝ) :
    smearedGradient (traceCLM 2) c (cartanA t) (cartanP k t) cartanTest = -2 * (t : ℂ) := by
  unfold smearedGradient
  simp only [Fin.sum_univ_three, covD_cartanTest]
  norm_num [cartanP, cartanZ, smul_mul_assoc, mul_smul_comm, pauli_sq, traceCLM_apply,
    Matrix.trace_one, Real.volume_Icc_pi, Measure.real, Complex.real_smul]
  ring

/-- Every spatial component is a smooth polynomial on the ambient space. -/
theorem cartan_smooth (k t : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (cartanA t i) ∧ ContDiff ℝ ∞ (cartanE t i) ∧
    ContDiff ℝ ∞ (cartanP k t i) ∧ ContDiff ℝ ∞ cartanTest := by
  unfold cartanA cartanE cartanP cartanTest cartanZ
  by_cases h : i = 2 <;> by_cases j : i = 1 <;>
    simp only [h, j, ↓reduceIte, ite_eq_right (by decide : (1 : Fin 3) ≠ 2)] <;> exact
    ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

/-- On this solution both divergences vanish, so the entire charge comes
from the surface of the cube. -/
theorem cartan_charge_flux (c : ℂ) (k t : ℝ) :
    (∀ x, (∑ i, covD c (cartanA t) i (cartanP k t i) x) = 0) ∧
    faceFlux (traceCLM 2) (cartanP k t) cartanTest = -2 * (t : ℂ) := by
  have hp : cartanP k t = fun i x =>
      -cartanE t i x + (k : ℂ) • magneticField c (cartanA t) i x :=
    funext fun i => funext (cartanP_eq c k t i)
  have hg (x : Space) : (∑ i, covD c (cartanA t) i (cartanP k t i) x) = 0 := by
    rw [hp, shifted_divergence c (k : ℂ) (fun i => (cartan_smooth k t i).1.of_le (by simp))
      (fun i => (cartan_smooth k t i).2.1.of_le (by simp)), cartan_gauss, neg_zero]
  have hb : smearedBulk (traceCLM 2) c (cartanA t) (cartanP k t) cartanTest = 0 := by
    simp [smearedBulk, hg]
  have eqn := cartan_charge c k t
  rw [matrix_covariant_integration_by_parts 2 c (fun i => (cartan_smooth k t i).1.continuous)
    (fun i => (cartan_smooth k t i).2.2.1.of_le (by simp))
    ((cartan_smooth k t 0).2.2.2.of_le (by simp)), hb, sub_zero] at eqn
  exact ⟨hg, eqn⟩

/-- Even at zero initial charge the boundary flux evolves with nonzero slope. -/
theorem cartan_charge_time (c : ℂ) (k t : ℝ) :
    HasDerivAt (fun s => smearedGradient (traceCLM 2) c (cartanA s) (cartanP k s) cartanTest)
      (-2 : ℂ) t := by
  simp only [cartan_charge]
  simpa using! (hasDerivAt_id t).ofReal_comp.const_mul (-2 : ℂ)

theorem cartan_charge_not_conserved (c : ℂ) (k : ℝ) :
    smearedGradient (traceCLM 2) c (cartanA 0) (cartanP k 0) cartanTest ≠
      smearedGradient (traceCLM 2) c (cartanA 1) (cartanP k 1) cartanTest := by
  norm_num [cartan_charge]

end CartanExample

section GaugeDirection

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- The covariant curl of the covariant gradient is the curvature acting on the
test field. This is the magnetic variation along the gauge direction. -/
theorem covCurl_covD (c : ℂ) {A : Fin 3 → Space → R} {u : Space → R}
    (hA : ∀ i, Differentiable ℝ (A i)) (hu : ContDiff ℝ 2 u) (i : Fin 3) (x : Space) :
    covCurl c A (fun j => covD c A j u) i x =
      c • (magneticField c A i x * u x - u x * magneticField c A i x) := by
  fin_cases i <;> apply covD_commutator c hA hu

omit [CompleteSpace R] in
/-- In the gauge direction the electric variation also acts by commutation. -/
theorem gauge_shifted_electric (c κ : ℂ) (e b u : R) :
    κ • (c • (b * u - u * b)) -
      c • ((-e + κ • b) * u - u * (-e + κ • b)) = c • (e * u - u * e) := by
  simp only [add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add, smul_neg, smul_comm κ c]
  abel

omit [CompleteSpace R] in
/-- The first variation of the local energy density vanishes in the gauge
direction. This uses cyclicity and the shifted electric variation. -/
theorem energy_gauge_direction (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a*b) = τ (b*a))
    (c κ : ℂ) (E B : Fin 3 → Space → R) (u : Space → R) (x : Space) :
    let P := fun i y => -E i y + κ • B i y
    vectorPair τ (fun i y => B i y + κ • E i y) (fun i y => c • (B i y * u y - u y * B i y)) x -
      vectorPair τ E (fun i y => c • (P i y * u y - u y * P i y)) x = 0 := by
  intro P
  have selfPair (v : R) : τ (v * (c • (v * u x - u x * v))) = 0 := by
    rw [mul_smul_comm, mul_sub, ← mul_assoc v (u x) v, map_smul, map_sub,
      hτ (v * u x) v, sub_self, smul_zero]
  unfold vectorPair
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i _
  let b := B i x
  let e := E i x
  let db := c • (b * u x - u x * b)
  let dp := c • ((-e + κ • b) * u x - u x * (-e + κ • b))
  change τ ((b + κ • e) * db) - τ (e * dp) = 0
  calc
    _ = τ (b * db) + τ (e * (κ • db - dp)) := by
      simp only [add_mul, smul_mul_assoc, mul_smul_comm, mul_sub, map_sub, map_add]
      abel
    _ = 0 := by rw [show κ • db - dp = _ from gauge_shifted_electric c κ e b (u x),
      selfPair e, show τ (b * db) = 0 from selfPair b, add_zero]

/-- The surface variation of the Hamiltonian cancels its ordered bulk bracket
with the gauge charge. On an unrestricted box their sum is zero for every
smooth test, even when the bulk bracket and the charge rate are nonzero. -/
theorem bulkPoisson_add_gauge_surface (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a*b) = τ (b*a))
    (c κ : ℂ) {A E : Fin 3 → Space → R} {u : Space → R}
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hE : ∀ i, ContDiff ℝ 1 (E i)) (hu : ContDiff ℝ 2 u) :
    let B := magneticField c A
    let P := fun i x => -E i x + κ • B i x
    let C := fun i x => B i x + κ • E i x
    let V := fun i => covD c A i u
    bulkPoisson τ (covCurl c A C) (fun i x => -E i x)
      (fun i x => c • (u x * P i x - P i x * u x)) V +
      outwardFlux (curlCurrent τ V C) = 0 := by
  intro B P C V
  let W := fun (i : Fin 3) (x : Space) => c • (P i x * u x - u x * P i x)
  have hcA (i : Fin 3) : Continuous (A i) := (hA i).continuous
  have hC (i : Fin 3) : ContDiff ℝ 1 (C i) :=
    (magneticField_regular c hA i).add ((hE i).const_smul κ)
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hV (i : Fin 3) : ContDiff ℝ 1 (V i) := by
    have ha₁ : ContDiff ℝ 1 (A i) := (hA i).of_le (by norm_num)
    exact (contDiff_pd hu i).add (((ha₁.mul hu₁).sub (hu₁.mul ha₁)).const_smul c)
  have hW (i : Fin 3) : Continuous (W i) := by
    have hp : Continuous (P i) :=
      (hE i).continuous.neg.add ((magneticField_regular c hA i).continuous.const_smul κ)
    exact ((hp.mul hu.continuous).sub (hu.continuous.mul hp)).const_smul c
  have hcurl (i : Fin 3) : Continuous (covCurl c A C i) := by
    fin_cases i <;> apply (continuous_covD c hcA _ (hC _)).sub (continuous_covD c hcA _ (hC _))
  have hg := curl_integration_by_parts τ hτ c A C V hcA hC hV
  have he : (∫ x in Icc (0 : Space) 1, vectorPair τ C (covCurl c A V) x) =
      ∫ x in Icc (0 : Space) 1, vectorPair τ E W x := by
    have hmag : covCurl c A V = fun i x => c • (B i x * u x - u x * B i x) :=
      funext fun i => funext fun x => covCurl_covD c (fun j => (hA j).differentiable two_ne_zero) hu i x
    rw [hmag]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    exact sub_eq_zero.mp (energy_gauge_direction τ hτ c κ E B u x)
  have hbr : bulkPoisson τ (covCurl c A C) (fun i x => -E i x)
      (fun i x => c • (u x * P i x - P i x * u x)) V =
      (∫ x in Icc (0 : Space) 1, vectorPair τ (covCurl c A C) V x) -
      ∫ x in Icc (0 : Space) 1, vectorPair τ E W x := by
    have hpair (J K : Fin 3 → Space → R) (hJ : ∀ i, Continuous (J i)) (hK : ∀ i, Continuous (K i)) :
        Continuous (vectorPair τ J K) :=
      continuous_finsetSum _ fun i _ => τ.continuous.comp ((hJ i).mul (hK i))
    rw [← integral_sub (hpair _ _ hcurl (fun i => (hV i).continuous)).integrableOn_Icc
      (hpair _ _ (fun i => (hE i).continuous) hW).integrableOn_Icc]
    have hq (i : Fin 3) (x : Space) : c • (u x * P i x - P i x * u x) = -W i x := by
      rw [show W i x = c • (P i x * u x - u x * P i x) from rfl, ← smul_neg, neg_sub]
    simp only [bulkPoisson, vectorPair, hq, neg_mul_neg, map_sub, Finset.sum_sub_distrib]
  rw [he] at hg
  rw [hbr]
  linear_combination -hg

end GaugeDirection

section BoxCharge

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- At a fixed time, the canonical equations on the closed box express the
charge rate as the outward flux of the Hamiltonian surface current. This form
uses C² spatial connection and test fields and a C¹ electric field. The
ambient extensions need obey the canonical equations only on the box. -/
theorem charge_rate_gauge_surface_on_cube (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) (c κ : ℂ)
    {A P dA dP : ℝ → Fin 3 → Space → R} (hA : RegularTimeField A dA) (hP : RegularTimeField P dP)
    (t : ℝ) {u : Space → R} (hu : ContDiff ℝ 2 u) (E : Fin 3 → Space → R)
    (hAx : ∀ i, ContDiff ℝ 2 (A t i)) (hE : ∀ i, ContDiff ℝ 1 (E i))
    (hshift : ∀ x ∈ Icc (0 : Space) 1, ∀ i, P t i x = -E i x + κ • magneticField c (A t) i x)
    (ha : ∀ x ∈ Icc (0 : Space) 1, ∀ i, dA t i x = -E i x)
    (hp : ∀ x ∈ Icc (0 : Space) 1, ∀ i, dP t i x =
      -covCurl c (A t) (fun j y => magneticField c (A t) j y + κ • E j y) i x) :
    let V := fun i => covD c (A t) i u
    let C := fun i y => magneticField c (A t) i y + κ • E i y
    HasDerivAt (fun s => smearedGradient τ c (A s) (P s) u) (outwardFlux (curlCurrent τ V C)) t ∧
      bulkPoisson τ (fun i x => -dP t i x) (dA t)
        (fun i x => c • (u x * P t i x - P t i x * u x)) V = -outwardFlux (curlCurrent τ V C) := by
  intro V C
  let J := fun i x => -E i x + κ • magneticField c (A t) i x
  have eqn : bulkPoisson τ (fun i x => -dP t i x) (dA t)
      (fun i x => c • (u x * P t i x - P t i x * u x)) V =
    bulkPoisson τ (covCurl c (A t) C) (fun i x => -E i x)
      (fun i x => c • (u x * J i x - J i x * u x)) V := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    apply Finset.sum_congr rfl
    intro i _
    simp only [hp x hx i, neg_neg, ha x hx i, hshift x hx i, C, J]
  have hsum := bulkPoisson_add_gauge_surface τ hτ c κ hAx hE hu
  have hb := eqn.trans (eq_neg_of_add_eq_zero_left hsum)
  refine ⟨?_, hb⟩
  apply (hasDerivAt_smearedGradient τ c hA hP (hu.of_le (by norm_num)) t).congr_deriv
  have hr := bulkPoisson_charge τ hτ c (A t) (P t) (dA t) (dP t) u
  exact neg_injective (hr.symm.trans hb)

end BoxCharge

section BoxCanonicalVelocity

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- At each point of the closed cube, eliminating the constant momentum shift
gives the electric evolution equation. Both canonical equations are required
only on the cube. Joint C² extensions allow the time and space derivatives to
be taken at its boundary. -/
theorem electric_velocity_of_canonical_on_cube (c κ : ℂ) {A E : ℝ → Fin 3 → Space → R} (t : ℝ)
    (hA : ∀ i, ContDiff ℝ 2 (Function.uncurry (fun s => A s i)))
    (hE : ∀ i, ContDiff ℝ 2 (Function.uncurry (fun s => E s i)))
    (hAt : ∀ i x, x ∈ Icc (0 : Space) 1 → HasDerivAt (fun s => A s i x) (-E t i x) t)
    (hPt : ∀ i x, x ∈ Icc (0 : Space) 1 → HasDerivAt
      (fun s => -E s i x + κ • magneticField c (A s) i x)
      (-covCurl c (A t) (fun j y => magneticField c (A t) j y + κ • E t j y) i x) t)
    (i : Fin 3) (x : Space) (hx : x ∈ Icc (0 : Space) 1) :
    HasDerivAt (fun s => E s i x) (covCurl c (A t) (magneticField c (A t)) i x) t := by
  let V (j : Fin 3) := T001_159.pdt (fun s => A s j) t
  have hV (j : Fin 3) (z : Space) : HasDerivAt (fun s => A s j z) (V j z) t :=
    ((T001_159.contDiff_H_time (hA j) z).differentiable two_ne_zero t).hasDerivAt
  have hspace (j : Fin 3) : ContDiff ℝ 1 (V j) :=
    (T001_159.contDiff_pdt_uncurry (hA j)).comp (contDiff_const.prodMk contDiff_id)
  have he (j : Fin 3) : Differentiable ℝ (E t j) :=
    (T001_159.contDiff_H_space (hE j) t).differentiable two_ne_zero
  have eqV (j : Fin 3) : EqOn (V j) (fun z => -E t j z) (Icc (0 : Space) 1) :=
    fun z hz => (hV j z).unique (hAt j z hz)
  have hcube : UniqueDiffOn ℝ (Icc (0 : Space) 1) := by
    rw [← pi_univ_Icc]
    exact UniqueDiffOn.univ_pi (fun _ => uniqueDiffOn_Icc_zero_one)
  have hD (j l : Fin 3) : covD c (A t) j (V l) x = covD c (A t) j (fun z => -E t l z) x := by
    have d := fderivWithin_congr' (𝕜 := ℝ) (eqV l) hx
    rw [fderivWithin_eq_fderiv (hcube x hx) ((hspace l).differentiable one_ne_zero x),
      fderivWithin_eq_fderiv (f := fun z => -E t l z) (hcube x hx) ((he l x).neg)] at d
    unfold covD pd
    rw [d, eqV l hx]
  have hcurl : covCurl c (A t) V i x = -covCurl c (A t) (E t) i x := by
    rw [← covCurl_neg]
    fin_cases i <;> simp [covCurl, hD]
  have hb := magnetic_velocity c t hA hV i x
  rw [hcurl] at hb
  have hp := hPt i x hx
  rw [covCurl_add_smul c κ _ _ _ (fun j => (magneticField_regular c
    (fun l => T001_159.contDiff_H_space (hA l) t) j).differentiable one_ne_zero) he] at hp
  convert (hb.const_smul κ).sub hp using 1
  · funext s
    change E s i x = κ • magneticField c (A s) i x - (-E s i x + κ • magneticField c (A s) i x)
    abel
  · simp only [smul_neg]
    abel

end BoxCanonicalVelocity

section FixedConnection

/-- Either closed face normal to the coordinate `i`, including its edges. -/
def OnBoxFace (i : Fin 3) (x : Space) : Prop :=
  x ∈ Icc (0 : Space) 1 ∧ (x i = 0 ∨ x i = 1)

/-- Time-independent Dirichlet data for every spatial connection component
on every closed face. The prescribed value may vary within a face. -/
def FixedConnectionFaces {R : Type*} (T : ℝ) (A : ℝ → Fin 3 → Space → R) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ i j x, OnBoxFace i x → A t j x = A 0 j x

theorem update_on_face {i j : Fin 3} (hji : j ≠ i) {x : Space} (hx : OnBoxFace i x)
    {r : ℝ} (hr : r ∈ Icc 0 1) : OnBoxFace i (Function.update x j r) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro l
    by_cases h : l = j
    · simpa [h] using hr.1
    · simpa [Function.update_of_ne h] using hx.1.1 l
  · intro l
    by_cases h : l = j
    · simpa [h] using hr.2
    · simpa [Function.update_of_ne h] using hx.1.2 l
  · simpa [Function.update_of_ne (Ne.symm hji)] using hx.2

theorem inserted_on_face (i : Fin 3) {r : ℝ} (hr : r = 0 ∨ r = 1)
    {y : Fin 2 → ℝ} (hy : y ∈ Icc 0 1) : OnBoxFace i (i.insertNth r y) := by
  have hb : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> simp
  exact ⟨⟨Fin.le_insertNth_iff.mpr ⟨hb.1,hy.1⟩, Fin.insertNth_le_iff.mpr ⟨hb.2,hy.2⟩⟩,
    by simpa using hr⟩

/-- Agreement of differentiable fields on both closed faces normal to i gives
equal tangential partial derivatives there, including at the edges and corners. -/
theorem pd_eq_on_box_face {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F G : Space → V} {i j : Fin 3} (hji : j ≠ i)
    (heq : ∀ x, OnBoxFace i x → F x = G x) {x : Space} (hx : OnBoxFace i x)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pd j F x = pd j G x := by
  have line (f : Space → V) (hf : DifferentiableAt ℝ f x) :
      HasDerivAt (fun r => f (Function.update x j r)) (pd j f x) (x j) := by
    have h : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
      simpa using hf.hasFDerivAt
    exact h.comp_hasDerivAt _ (hasDerivAt_update x j (x j))
  have hs : x j ∈ Icc (0 : ℝ) 1 := ⟨hx.1.1 j,hx.1.2 j⟩
  have hu := uniqueDiffOn_Icc_zero_one (x j) hs
  have hd := (line G hG).hasDerivWithinAt.congr_of_mem
    (fun r hr => heq _ (update_on_face hji hx hr)) hs
  exact ((line F hF).hasDerivWithinAt.derivWithin hu).symm.trans (hd.derivWithin hu)

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- The two tangential derivatives and the algebraic commutator determine the
normal magnetic component from the restriction of the connection to the face. -/
theorem magnetic_normal_fixed {T : ℝ} {A : ℝ → Fin 3 → Space → R}
    (c : ℂ) (hfix : FixedConnectionFaces T A)
    (hA : ∀ t ∈ Icc 0 T, ∀ j, Differentiable ℝ (A t j))
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin 3) {x : Space} (hx : OnBoxFace i x) :
    magneticField c (A t) i x = magneticField c (A 0) i x := by
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hc (j l : Fin 3) (hj : j ≠ i) (hl : l ≠ i) :
      curvatureComponent c (A t) j l x = curvatureComponent c (A 0) j l x := by
    unfold curvatureComponent linearCurvature
    rw [pd_eq_on_box_face hj (fun y hy => hfix t ht i l y hy) hx (hA t ht l x) (hA 0 ht₀ l x),
      pd_eq_on_box_face hl (fun y hy => hfix t ht i j y hy) hx (hA t ht j x) (hA 0 ht₀ j x),
      hfix t ht i j x hx, hfix t ht i l x hx]
  fin_cases i
  · exact hc 1 2 (by decide) (by decide)
  · exact hc 2 0 (by decide) (by decide)
  · exact hc 0 1 (by decide) (by decide)

theorem time_deriv_eq_zero_of_fixed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) {f : ℝ → V} {v : V}
    (hf : HasDerivWithinAt f v (Icc 0 T) t) (hfix : ∀ s ∈ Icc 0 T, f s = f 0) : v = 0 := by
  have h := (hasDerivAt_const t (f 0)).hasDerivWithinAt.congr_of_mem hfix ht
  have hu := uniqueDiffOn_Icc hT t ht
  exact (hf.derivWithin hu).symm.trans (h.derivWithin hu)

/-- Fixing all connection components forces the electric field to vanish on
each face, by the first Hamilton equation including the time endpoints. -/
theorem electric_zero_on_fixed_face {T : ℝ} (hT : 0 < T) {A E : ℝ → Fin 3 → Space → R}
    (hfix : FixedConnectionFaces T A)
    (hAE : ∀ t ∈ Icc 0 T, ∀ j x, x ∈ Icc (0 : Space) 1 → HasDerivWithinAt (fun s => A s j x) (-E t j x) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i j : Fin 3) {x : Space} (hx : OnBoxFace i x) : E t j x = 0 := by
  exact neg_eq_zero.mp (time_deriv_eq_zero_of_fixed hT ht (hAE t ht j x hx.1)
    (fun s hs => hfix s hs i j x hx))

/-- For a fixed connection on the closed faces, the normal shifted momentum
is constant throughout the time interval. -/
theorem shifted_normal_fixed {T : ℝ} (hT : 0 < T) (c κ : ℂ) {A E P : ℝ → Fin 3 → Space → R}
    (hfix : FixedConnectionFaces T A)
    (hA : ∀ t ∈ Icc 0 T, ∀ j, Differentiable ℝ (A t j))
    (hAE : ∀ t ∈ Icc 0 T, ∀ j x, x ∈ Icc (0 : Space) 1 → HasDerivWithinAt (fun s => A s j x) (-E t j x) (Icc 0 T) t)
    (hP : ∀ t ∈ Icc 0 T, ∀ j x, x ∈ Icc (0 : Space) 1 → P t j x = -E t j x + κ • magneticField c (A t) j x)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin 3) {x : Space} (hx : OnBoxFace i x) :
    P t i x = P 0 i x := by
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  rw [hP t ht i x hx.1, hP 0 ht₀ i x hx.1, electric_zero_on_fixed_face hT hfix hAE ht i i hx,
    electric_zero_on_fixed_face hT hfix hAE ht₀ i i hx, magnetic_normal_fixed c hfix hA ht i hx]

/-- A fixed connection makes the time derivative of the normal momentum vanish
on the boundary. Its flux against any time-independent smearing is therefore zero. -/
theorem fixed_connection_flux_rate {T : ℝ} (hT : 0 < T) (c κ : ℂ) {A E P : ℝ → Fin 3 → Space → R}
    (hfix : FixedConnectionFaces T A)
    (hA : ∀ t ∈ Icc 0 T, ∀ j, Differentiable ℝ (A t j))
    (hAE : ∀ t ∈ Icc 0 T, ∀ j x, x ∈ Icc (0 : Space) 1 → HasDerivWithinAt (fun s => A s j x) (-E t j x) (Icc 0 T) t)
    (hP : ∀ t ∈ Icc 0 T, ∀ j x, x ∈ Icc (0 : Space) 1 → P t j x = -E t j x + κ • magneticField c (A t) j x)
    (τ : R →L[ℂ] ℂ) (u : Space → R) {t : ℝ} (ht : t ∈ Icc 0 T) {dP : Fin 3 → Space → R}
    (hdP : ∀ j x, x ∈ Icc (0 : Space) 1 → HasDerivWithinAt (fun s => P s j x) (dP j x) (Icc 0 T) t) :
    (∀ i x, OnBoxFace i x → dP i x = 0) ∧ faceFlux τ dP u = 0 := by
  have hn (i : Fin 3) (x : Space) (hx : OnBoxFace i x) : dP i x = 0 :=
    time_deriv_eq_zero_of_fixed hT ht (hdP i x hx.1) fun _ hs =>
      shifted_normal_fixed hT c κ hfix hA hAE hP hs i hx
  refine ⟨hn, faceFlux_eq_zero_of_matching τ dP u ?_⟩
  intro i y hy
  rw [hn i _ (inserted_on_face i (Or.inr rfl) hy), hn i _ (inserted_on_face i (Or.inl rfl) hy),
    zero_mul, zero_mul]

end FixedConnection

section Consequences

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- On a closed time interval, the two bulk Hamilton equations preserve the
initial electric divergence throughout the closed unit cube. The momentum is
−E + κB, with κ constant. The equations are imposed only at points of the box. -/
theorem canonical_gauss_on_box (c κ : ℂ) {A E : ℝ → Fin 3 → Space → R} (a b : ℝ)
    (hA : ∀ i, ContDiff ℝ 2 (Function.uncurry (fun s => A s i)))
    (hE : ∀ i, ContDiff ℝ 2 (Function.uncurry (fun s => E s i)))
    (hAt : ∀ s ∈ Icc a b, ∀ i x, x ∈ Icc (0 : Space) 1 →
      HasDerivAt (fun r => A r i x) (-E s i x) s)
    (hPt : ∀ s ∈ Icc a b, ∀ i x, x ∈ Icc (0 : Space) 1 →
      HasDerivAt (fun r => -E r i x + κ • magneticField c (A r) i x)
        (-covCurl c (A s) (fun j y => magneticField c (A s) j y + κ • E s j y) i x) s)
    (x : Space) (hx : x ∈ Icc (0 : Space) 1) (t : ℝ) (ht : t ∈ Icc a b) :
    (∑ i, covD c (A t) i (E t i) x) = ∑ i, covD c (A a) i (E a i) x :=
  gauss_eq_on_interval_on_cube c a b (fun s _ i => T001_159.contDiff_H_space (hA i) s) hE hAt
    (fun s hs => electric_velocity_of_canonical_on_cube c κ s hA hE (hAt s hs) (hPt s hs)) x hx t ht

omit [CompleteSpace R] in
/-- If the six oriented boundary terms sum to zero at each time, the smeared
charge retains its initial value on the interval. -/
theorem charge_eq_initial_of_zero_flux (τ : R →L[ℂ] ℂ) (u : Space → R)
    {Q : ℝ → ℂ} {dP : ℝ → Fin 3 → Space → R} (a b : ℝ)
    (hQ : ∀ t ∈ Icc a b, HasDerivAt Q (faceFlux τ (dP t) u) t)
    (hf : ∀ t ∈ Icc a b, faceFlux τ (dP t) u = 0)
    (t : ℝ) (ht : t ∈ Icc a b) : Q t = Q a :=
  constant_of_has_deriv_right_zero (fun s hs => (hQ s hs).continuousAt.continuousWithinAt)
    (fun s hs => by
      have h := hQ s (mem_Icc_of_Ico hs)
      rw [hf s (mem_Icc_of_Ico hs)] at h
      exact h.hasDerivWithinAt) t ht

end Consequences

/-- Classical continuum part of the time-evolution claim, in temporal gauge. -/
def classical_gauss_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_169.canonical_gauss_on_box"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1", file := "torus.tex",
              lineStart := 615, lineEnd := 620, latexLabel := some "H:Q:commute" }
  validityLimits := ["Ai:2024vfa#LIMIT-05"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

end

end LeanHEP.Topics.StrongCP.Extensions.T001_169
