import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Complex.RealDeriv
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_63
import LeanHEP.Topics.StrongCP.Extensions.T001_164
import LeanHEP.Topics.StrongCP.Extensions.T001_184

/-!
# Finite-volume link integrals and sector convolution on a rectangular lattice

We compare the orders of the infinite-volume limit and the charge sum in
`Ai:2020ptm#EQ-14` and `Ai:2024cnp#EQ-02` for the two-dimensional compact
U(1) lattice measures of T001-164. An admissible plaquette weight is strictly positive, continuous, even and
`2π`-periodic. Window limits use a fixed positive number of faces. The normalized link integrals distinguish
open and periodic boundary conditions. On the torus a finite window selects
Fourier modes, and a symmetric charge cutoff can cancel the leading
large-volume contribution. We evaluate the subleading term at these cutoffs.

The convolution identities in `Ai:2020ptm#EQ-08` and `Ai:2024cnp#EQ-14`
compare a sector on the joined region with independent sector sums on its
parts. We compute this ratio for the shifted Gaussian and bound it for
principal-angle weights, retaining the dependence on charge and both region
sizes. These are lattice-model statements. The four provenance records below
specify the source equations and their assumptions.
-/

noncomputable section

open Filter
open scoped Topology BigOperators
open LeanHEP.Topics.StrongCP.Extensions.T001_164

namespace LeanHEP.Topics.StrongCP.Extensions.T001_190

/-! ## Fixed-angle link integrals -/

open MeasureTheory
open scoped BigOperators

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Each link variable takes values in the circle of circumference `2π`. -/
abbrev Angle := AddCircle (2 * Real.pi)

abbrev circleHaar : Measure Angle := AddCircle.haarAddCircle

/-- Faces and oriented edges of an open rectangular lattice. -/
abbrev Face (L M : ℕ) := Fin L × Fin M
abbrev OpenEdge (L M : ℕ) := (Fin L × Fin (M+1)) ⊕ (Fin (L+1) × Fin M)

/-- Product of independent normalized Haar measures. -/
abbrev linkMeasure (ι : Type*) [Fintype ι] : Measure (ι → Angle) := Measure.pi fun _ => circleHaar

/-- Oriented sum of the four links around each face. -/
def openCurl (L M : ℕ) : (OpenEdge L M → Angle) →+ (Face L M → Angle) where
  toFun a p := a (.inl (p.1, p.2.castSucc)) + a (.inr (p.1.succ, p.2)) -
    a (.inl (p.1, p.2.succ)) - a (.inr (p.1.castSucc, p.2))
  map_zero' := by ext; simp
  map_add' a b := by ext; simp; abel

theorem openCurl_continuous (L M : ℕ) : Continuous (openCurl L M) := by
  apply continuous_pi
  intro p
  change Continuous (fun a : OpenEdge L M → Angle => a _ + a _ - a _ - a _)
  fun_prop

theorem openCurl_surjective (L M : ℕ) : Function.Surjective (openCurl L M) := by
  intro w
  refine ⟨Sum.elim (fun _ => 0) (fun p => Fin.partialSum (fun i => w (i,p.2)) p.1), ?_⟩
  ext ⟨i,j⟩
  simp [openCurl, Fin.partialSum_succ]

/-- Integrating open links pushes forward to independent plaquette angles. -/
theorem openCurl_measurePreserving (L M : ℕ) :
    MeasurePreserving (openCurl L M) (linkMeasure (OpenEdge L M)) (linkMeasure (Face L M)) :=
  AddMonoidHom.measurePreserving (openCurl_continuous L M) (openCurl_surjective L M) (by simp)

/-- The principal-angle Boltzmann weight with a real source frequency. -/
def faceMode (W : PlaquetteWeight) (s : ℝ) : Angle → ℂ :=
  AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fun t =>
    (W.w t : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (t : ℂ))

theorem faceMode_measurable (W : PlaquetteWeight) (s : ℝ) : Measurable (faceMode W s) := by
  let f (z : ℝ) : ℂ := (W.w z : ℂ) * Complex.exp (Complex.I * (s : ℂ) * z)
  have hc : Continuous f := (Complex.continuous_ofReal.comp W.cont).mul (by fun_prop)
  exact hc.measurable.comp (measurable_subtypeVal.comp (AddCircle.measurableEquivIoc (2*Real.pi) (-Real.pi)).measurable)

theorem integral_faceMode (W : PlaquetteWeight) (s : ℝ) :
    ∫ c, faceMode W s c ∂circleHaar = (modeCoeff W s : ℂ) := by
  unfold circleHaar faceMode
  rw [AddCircle.integral_haarAddCircle, AddCircle.integral_liftIoc_eq_intervalIntegral,
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  simpa only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, one_div]
    using complex_modeCoeff_eq W s

/-- Exact open-link integral with independently specified real frequencies on all plaquettes. -/
def openLinkIntegral (L M : ℕ) (W : PlaquetteWeight) (s : Face L M → ℝ) : ℂ :=
  ∫ a, ∏ p, faceMode W (s p) (openCurl L M a p) ∂linkMeasure (OpenEdge L M)

theorem openLinkIntegral_eq_prod (L M : ℕ) (W : PlaquetteWeight) (s : Face L M → ℝ) :
    openLinkIntegral L M W s = ∏ p, (modeCoeff W (s p) : ℂ) := by
  let F (c : Face L M → Angle) := ∏ p, faceMode W (s p) (c p)
  have hm : Measurable F := Finset.measurable_prod _ fun p _ =>
    (faceMode_measurable W (s p)).comp (measurable_pi_apply p)
  have hp := openCurl_measurePreserving L M
  calc openLinkIntegral L M W s = ∫ c, F c ∂(linkMeasure (OpenEdge L M)).map (openCurl L M) :=
      (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∏ p, ∫ c, faceMode W (s p) c ∂circleHaar := by
      rw [hp.map_eq]; exact integral_fintype_prod_eq_prod _
    _ = _ := by simp_rw [integral_faceMode]

/-- A zero-sum row on a finite cyclic lattice is a discrete derivative. -/
theorem cycle_integrate {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Fin (n+1) → G) (hf : ∑ i, f i = 0) :
    ∃ v : Fin (n+1) → G, ∀ i, v (i+1) - v i = f i := by
  let v := Fin.partialSum (Fin.init f)
  have hc (i : Fin n) : v (i.castSucc + 1) - v i.castSucc = f i.castSucc := by
    rw [Fin.coeSucc_eq_succ]
    simp [v, Fin.partialSum_succ, Fin.init]
  have hcyc : ∑ i, v (i+1) = ∑ i, v i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin (n+1))) _ _ (fun _ => rfl)
  have hsum : ∑ i, (v (i+1) - v i) = 0 := by rw [Finset.sum_sub_distrib, hcyc, sub_self]
  rw [Fin.sum_univ_castSucc] at hf hsum
  simp_rw [hc] at hsum
  exact ⟨v, Fin.lastCases (by rw [← hf] at hsum; exact add_left_cancel hsum) hc⟩

abbrev TorusFace (l m : ℕ) := Face (l+1) (m+1)
abbrev TorusEdge (l m : ℕ) := TorusFace l m ⊕ TorusFace l m

/-- On the torus the link leaving the last row or column returns on the opposite side. -/
def torusCurl (l m : ℕ) : (TorusEdge l m → Angle) →+ (TorusFace l m → Angle) where
  toFun a p := a (.inl p) + a (.inr (p.1+1,p.2)) - a (.inl (p.1,p.2+1)) - a (.inr p)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp; abel

theorem torusCurl_sum (l m : ℕ) (a : TorusEdge l m → Angle) : ∑ p, torusCurl l m a p = 0 := by
  have hH : (∑ p : TorusFace l m, a (.inl (p.1,p.2+1))) = ∑ p, a (.inl p) :=
    Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (1 : Fin (m+1)))) _ _ (fun _ => rfl)
  have hV : (∑ p : TorusFace l m, a (.inr (p.1+1,p.2))) = ∑ p, a (.inr p) :=
    Fintype.sum_equiv (Equiv.prodCongr (Equiv.addRight (1 : Fin (l+1))) (Equiv.refl _)) _ _ (fun _ => rfl)
  change ∑ p : TorusFace l m, (a (.inl p) + a (.inr (p.1+1,p.2)) - a (.inl (p.1,p.2+1)) - a (.inr p)) = 0
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hH, hV]
  abel

/-- The sum constraint is sufficient. The two integrations in the proof run along rows and columns. -/
theorem torusCurl_range {l m : ℕ} (f : TorusFace l m → Angle) :
    (∃ a, torusCurl l m a = f) ↔ ∑ p, f p = 0 := by
  constructor
  · rintro ⟨a,rfl⟩
    exact torusCurl_sum _ _ _
  intro hf
  let r (j : Fin (m+1)) := ∑ i : Fin (l+1), f (i,j)
  have hr : ∑ j, r j = 0 := by
    dsimp [r]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hf
  obtain ⟨h,hh⟩ := cycle_integrate r hr
  have hrow (j : Fin (m+1)) : ∑ i : Fin (l+1), (f (i,j) - if i = 0 then r j else 0) = 0 := by
    simp [Finset.sum_sub_distrib, r]
  choose v hv using fun j => cycle_integrate _ (hrow j)
  refine ⟨Sum.elim (fun p => if p.1 = 0 then -h p.2 else 0) (fun p => v p.2 p.1), ?_⟩
  ext ⟨i,j⟩
  change (if i=0 then -h j else 0) + v j (i+1) -
      (if i=0 then -h (j+1) else 0) - v j i = f (i,j)
  by_cases hi : i = 0
  · have hh' := hh j
    have hv' := hv j i
    simp only [ite_eq_left hi] at hv' ⊢
    abel_nf at hh' hv' ⊢
    grind
  · simpa [hi] using hv j i

abbrev OtherFace (l m : ℕ) := {p : TorusFace l m // p ≠ (0,0)}

def reducedCurl (l m : ℕ) : (TorusEdge l m → Angle) →+ (OtherFace l m → Angle) where
  toFun a p := torusCurl l m a p
  map_zero' := by funext p; simp
  map_add' a b := by ext; simp

def fillTorus {l m : ℕ} (c : OtherFace l m → Angle) (p : TorusFace l m) : Angle :=
  if hp : p ≠ (0,0) then c ⟨p,hp⟩ else -(∑ i, c i)

theorem fillTorus_sum {l m : ℕ} (c : OtherFace l m → Angle) : ∑ p, fillTorus c p = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (0,0)]
  have hsum : (∑ i : OtherFace l m, fillTorus c i.val) = ∑ i, c i :=
    Finset.sum_congr rfl (fun i _ => dite_eq_left i.property)
  rw [hsum]
  simp [fillTorus]

theorem reducedCurl_measurePreserving (l m : ℕ) :
    MeasurePreserving (reducedCurl l m) (linkMeasure (TorusEdge l m)) (linkMeasure (OtherFace l m)) := by
  apply AddMonoidHom.measurePreserving
  · apply continuous_pi
    intro p
    change Continuous (fun a : TorusEdge l m → Angle => a _ + a _ - a _ - a _)
    fun_prop
  · intro c
    obtain ⟨a,ha⟩ := (torusCurl_range (fillTorus c)).mpr (fillTorus_sum c)
    exact ⟨a, funext fun p => by change torusCurl l m a p = _; rw [ha]; simp [fillTorus, p.property]⟩
  · simp

theorem fillTorus_reducedCurl (l m : ℕ) (a : TorusEdge l m → Angle) :
    fillTorus (reducedCurl l m a) = torusCurl l m a := by
  funext p
  by_cases hp : p ≠ (0,0)
  · simp [fillTorus, hp, reducedCurl]
  · have hs := torusCurl_sum l m a
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (0,0)] at hs
    have he := eq_neg_of_add_eq_zero_left hs
    simp only [not_not] at hp
    subst p
    simpa [fillTorus, reducedCurl] using! he.symm

/-- For a measurable integrand, all but one plaquette integrate independently.
The remaining angle is the negative sum of the independent angles. -/
theorem torusLinkIntegral_eq_constrained (l m : ℕ) (F : (TorusFace l m → Angle) → ℂ)
    (hF : Measurable F) :
    (∫ a, F (torusCurl l m a) ∂linkMeasure (TorusEdge l m)) =
      ∫ c, F (fillTorus c) ∂linkMeasure (OtherFace l m) := by
  have hfill : Measurable (fillTorus (l := l) (m := m)) := by
    apply Measurable.of_eval
    intro p
    by_cases hp : p ≠ (0,0)
    · simpa [fillTorus, hp] using (measurable_pi_apply (⟨p,hp⟩ : OtherFace l m) : Measurable (fun c : OtherFace l m → Angle => c ⟨p,hp⟩))
    · simp [fillTorus, hp]
      fun_prop
  have h := reducedCurl_measurePreserving l m
  rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable (show AEStronglyMeasurable (fun c => F (fillTorus c)) _ from (hF.comp hfill).aestronglyMeasurable)]
  simp [fillTorus_reducedCurl]

/-- At fixed angle `2πu` the open partition function is a power of one coefficient. -/
theorem openPartition_eq (L M : ℕ) (W : PlaquetteWeight) (u : ℝ) :
    openLinkIntegral L M W (fun _ => u) = (modeCoeff W u : ℂ) ^ (L * M) := by
  simp [openLinkIntegral_eq_prod, Face, Fintype.card_prod]

/-- For a nonzero open partition coefficient, the normalized insertion of charge `k`
shifts the principal-angle frequency on the faces in `S`. -/
theorem openLoop_eq {L M : ℕ} (W : PlaquetteWeight) (u : ℝ) (k : ℤ)
    (S : Finset (Face L M)) (hu : modeCoeff W u ≠ 0) :
    openLinkIntegral L M W (fun p => if p ∈ S then u + k else u) /
        openLinkIntegral L M W (fun _ => u) =
      ((modeCoeff W (u+k) : ℂ) / (modeCoeff W u : ℂ)) ^ S.card := by
  classical
  rw [openLinkIntegral_eq_prod, openLinkIntegral_eq_prod, ← Finset.prod_div_distrib]
  have h (p : Face L M) : (modeCoeff W (if p ∈ S then u + k else u) : ℂ) / (modeCoeff W u : ℂ) =
      if p ∈ S then (modeCoeff W (u+k) : ℂ) / (modeCoeff W u : ℂ) else 1 := by
    split_ifs <;> simp [hu]
  simp_rw [h]
  rw [Fintype.prod_ite_mem]
  simp [div_pow]

open LeanHEP.Topics.StrongCP.Extensions.T001_184
open scoped ComplexConjugate

theorem faceMode_bound (W : PlaquetteWeight) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ℝ) (c : Angle), ‖faceMode W s c‖ ≤ B := by
  obtain ⟨b,B,hb,hbB,h⟩ := exists_plaquetteWeight_bounds W
  refine ⟨B,hb.le.trans hbB,?_⟩
  intro s c
  let t : ℝ := (AddCircle.equivIoc (2*Real.pi) (-Real.pi) c).val
  change ‖(W.w t : ℂ) * Complex.exp (Complex.I * (s : ℂ) * t)‖ ≤ B
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (W.pos t).le, Complex.norm_exp]
  simp [Complex.mul_re, (h t).2]

theorem faceMode_fourier_mul (W : PlaquetteWeight) (s : ℝ) (j : ℤ) (c : Angle) :
    fourier j c * faceMode W s c = faceMode W (s+j) c := by
  let t : ℝ := (AddCircle.equivIoc (2*Real.pi) (-Real.pi) c).val
  have ht : (t : Angle) = c := AddCircle.coe_equivIoc
  change fourier j c * ((W.w t : ℂ) * Complex.exp (Complex.I * s * t)) =
      (W.w t : ℂ) * Complex.exp (Complex.I * ((s + j : ℝ) : ℂ) * t)
  rw [← ht, fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * t / ((2 * Real.pi : ℝ) : ℂ) =
      Complex.I * j * t := by push_cast; field_simp [hpi]
  rw [ha, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem fourier_neg_sum {ι : Type*} [Fintype ι] (j : ℤ) (c : ι → Angle) :
    fourier j (-(∑ i, c i)) = ∏ i, fourier (-j) (c i) := by
  have h (S : Finset ι) : fourier (-j) (∑ i ∈ S, c i) = ∏ i ∈ S, fourier (-j) (c i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
      simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  simpa only [fourier_apply, neg_smul, smul_neg] using h Finset.univ

def negSum (ι : Type*) [Fintype ι] : (ι → Angle) →+ Angle where
  toFun c := -∑ i, c i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib, add_comm]

theorem negSum_preserves (ι : Type*) [Fintype ι] [Nonempty ι] :
    MeasurePreserving (negSum ι) (linkMeasure ι) circleHaar := by
  classical
  apply AddMonoidHom.measurePreserving
  · change Continuous (fun c : ι → Angle => -∑ i, c i)
    fun_prop
  · intro c
    let i := Classical.arbitrary ι
    exact ⟨fun j => if j=i then -c else 0, by simp [negSum]⟩
  · simp

/-- For at least one independent face, the Fourier expansion integrates the last
plaquette at the negative sum of the independent angles. -/
theorem hasSum_constrained_modes {ι : Type*} [Fintype ι] [Nonempty ι]
    (W : PlaquetteWeight) (u : ℝ) (s : ι → ℝ) :
    HasSum (fun j : ℤ => (modeCoeff W (u-j) : ℂ) * ∏ i, (modeCoeff W (s i-j) : ℂ))
      (∫ c, faceMode W u (-(∑ i, c i)) * ∏ i, faceMode W (s i) (c i) ∂linkMeasure ι) := by
  classical
  let G (c : ι → Angle) := ∏ i, faceMode W (s i) (c i)
  have hG : Measurable G := Finset.measurable_prod _ fun i _ =>
    (faceMode_measurable W (s i)).comp (measurable_pi_apply i)
  obtain ⟨B,hB,hb⟩ := faceMode_bound W
  have hf : MemLp (faceMode W u) 2 circleHaar := MemLp.of_bound
    (faceMode_measurable W u).aestronglyMeasurable B (.of_forall fun c => hb u c)
  have hg : MemLp (fun c => conj (G c)) 2 (linkMeasure ι) := by
    apply MemLp.of_bound (Complex.continuous_conj.measurable.comp hG).aestronglyMeasurable (∏ _i : ι, B)
    refine .of_forall fun c => ?_
    change ‖conj (G c)‖ ≤ _
    rw [RCLike.norm_conj]
    dsimp only [G]
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb _ _)
  let z := negSum ι
  have hz := negSum_preserves ι
  let F : Lp ℂ 2 circleHaar →L[ℂ] ℂ := (innerSL ℂ (hg.toLp _)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ z hz).toContinuousLinearMap
  have hF (v : Lp ℂ 2 circleHaar) (v' : Angle → ℂ) (hvv : v =ᵐ[circleHaar] v') :
      F v = ∫ c, v' (z c) * G c ∂linkMeasure ι := by
    change inner ℂ (hg.toLp _) (Lp.compMeasurePreserving z hz v) = _
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, Lp.coeFn_compMeasurePreserving v hz,
      hz.quasiMeasurePreserving.ae_eq_comp hvv] with c hc hv he
    rw [hc, hv, RCLike.inner_apply']
    change conj (conj (G c)) * v (z c) = _
    change v (z c) = v' (z c) at he
    simp [he, mul_comm]
  have hs := F.hasSum (hasSum_fourier_series_L2 (hf.toLp _))
  rw [hF _ _ hf.coeFn_toLp] at hs
  refine hs.congr_fun (fun j => ?_)
  symm
  rw [map_smul, smul_eq_mul, hF _ _ (coeFn_fourierLp 2 j)]
  have hc : fourierCoeff (hf.toLp (faceMode W u)) j = (modeCoeff W (u - j) : ℂ) := by
    rw [← integral_faceMode]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with c hc'
    rw [hc', smul_eq_mul, faceMode_fourier_mul]
    simp [sub_eq_add_neg]
  rw [hc]
  congr 1
  change (∫ c : ι → Angle, fourier j (-(∑ i, c i)) * (∏ i, faceMode W (s i) (c i)) ∂linkMeasure ι) = _
  simp_rw [fourier_neg_sum, ← Finset.prod_mul_distrib, faceMode_fourier_mul]
  rw [integral_fintype_prod_eq_prod]
  simp_rw [integral_faceMode]
  simp [sub_eq_add_neg]

/-- Fixed-angle periodic link integral with a real source frequency on each face. -/
def torusLinkIntegral (l m : ℕ) (W : PlaquetteWeight) (s : TorusFace l m → ℝ) : ℂ :=
  ∫ a, ∏ p, faceMode W (s p) (torusCurl l m a p) ∂linkMeasure (TorusEdge l m)

/-- The periodic link integral is an absolutely convergent sum of products of
Fourier coefficients whenever the torus has at least two faces. -/
theorem torusLinkIntegral_hasSum {l m : ℕ} [Nonempty (OtherFace l m)] (W : PlaquetteWeight)
    (s : TorusFace l m → ℝ) :
    HasSum (fun j : ℤ => ∏ p, (modeCoeff W (s p + j) : ℂ)) (torusLinkIntegral l m W s) := by
  let F (c : TorusFace l m → Angle) := ∏ p, faceMode W (s p) (c p)
  have hm : Measurable F := Finset.measurable_prod _ fun p _ =>
    (faceMode_measurable W (s p)).comp (measurable_pi_apply p)
  have h := hasSum_constrained_modes W (s (0,0)) (fun p : OtherFace l m => s p)
  change HasSum _ (∫ a, F (torusCurl l m a) ∂linkMeasure (TorusEdge l m))
  rw [torusLinkIntegral_eq_constrained l m F hm]
  have hG (c : OtherFace l m → Angle) : F (fillTorus c) =
      faceMode W (s (0,0)) (-(∑ i, c i)) * ∏ i : OtherFace l m, faceMode W (s i) (c i) := by
    dsimp only [F]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (0,0)]
    have hc (i : OtherFace l m) : fillTorus c i = c i := dite_eq_left i.property
    simp_rw [hc]
    simp [fillTorus]
  simp_rw [hG]
  have h' := (Equiv.neg ℤ).hasSum_iff.mpr h
  refine h'.congr_fun fun j => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ (0,0)]
  simp

/-- On a one-face torus the link curl vanishes identically. -/
theorem torusLinkIntegral_singleton (W : PlaquetteWeight) (s : TorusFace 0 0 → ℝ) :
    torusLinkIntegral 0 0 W s = W.w 0 := by
  let : Unique (TorusFace 0 0) :=
    { default := (0, 0), uniq := fun p => Prod.ext
        (Fin.ext (by have := p.1.isLt; change p.1.val = 0; omega))
        (Fin.ext (by have := p.2.isLt; change p.2.val = 0; omega)) }
  have hc (a : TorusEdge 0 0 → Angle) : torusCurl 0 0 a (0,0) = 0 := by
    change a _ + a _ - a _ - a _ = 0
    simp
  have hf (u : ℝ) : faceMode W u 0 = W.w 0 := by
    have hz : (0 : ℝ) ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      exact ⟨neg_lt_zero.mpr Real.pi_pos, by linarith [Real.pi_pos]⟩
    change AddCircle.liftIoc (2*Real.pi) (-Real.pi) _ ((0:ℝ) : Angle) = _
    rw [AddCircle.liftIoc_coe_apply hz]
    simp
  have h (a : TorusEdge 0 0 → Angle) : (∏ p, faceMode W (s p) (torusCurl 0 0 a p)) =
      (W.w 0 : ℂ) := by
    rw [Fintype.prod_unique]
    change faceMode W (s (0,0)) (torusCurl 0 0 a (0,0)) = _
    rw [hc, hf]
  simp only [torusLinkIntegral, h, integral_const, probReal_univ, one_smul]

/-- On a torus with at least two faces, two source frequencies give the mode sum
for a loop insertion. -/
theorem torusInserted_eq_tsum {l m : ℕ} [Nonempty (OtherFace l m)] (W : PlaquetteWeight)
    (u : ℝ) (k : ℤ) (S : Finset (TorusFace l m)) :
    torusLinkIntegral l m W (fun p => if p ∈ S then u + k else u) =
      ((∑' j : ℤ, modeCoeff W (u+j+k) ^ S.card * modeCoeff W (u+j) ^ Sᶜ.card : ℝ) : ℂ) := by
  rw [← (torusLinkIntegral_hasSum W _).tsum_eq, Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  have he (p : TorusFace l m) :
      (modeCoeff W ((if p ∈ S then u + k else u) + j) : ℂ) =
      if p ∈ S then (modeCoeff W (u+j+k) : ℂ) else (modeCoeff W (u+j) : ℂ) := by
    split_ifs <;> simp [add_right_comm]
  simp_rw [he]
  rw [Finset.prod_ite]
  simp [Finset.filter_notMem_eq_sdiff, Finset.compl_eq_univ_sdiff]

/-- On a torus with at least two faces the fixed-angle partition function is a
sum over a single integer mode. -/
theorem torusPartition_eq_tsum {l m : ℕ} [Nonempty (OtherFace l m)] (W : PlaquetteWeight)
    (u : ℝ) : torusLinkIntegral l m W (fun _ => u) =
    ((∑' j : ℤ, modeCoeff W (u+j) ^ Fintype.card (TorusFace l m) : ℝ) : ℂ) := by
  rw [← (torusLinkIntegral_hasSum W _).tsum_eq, Complex.ofReal_tsum]
  simp

/-! ## Exterior limit of the mode sums -/

/-- Ratio of the integer-mode sums with an insertion on `A` faces. -/
def modeSumRatio (W : PlaquetteWeight) (A B : ℕ) (u : ℝ) (k : ℤ) : ℝ :=
  (∑' j : ℤ, modeCoeff W (u + j + k) ^ A * modeCoeff W (u + j) ^ B) /
    ∑' j : ℤ, modeCoeff W (u + j) ^ (A + B)

/-- Absolute convergence of the inserted mode sum once the exterior contains two faces. -/
theorem summable_insertedModes (W : PlaquetteWeight) (A B : ℕ) (u : ℝ) (k : ℤ)
    (hB : 2 ≤ B) :
    Summable (fun j : ℤ => modeCoeff W (u + j + k) ^ A * modeCoeff W (u + j) ^ B) := by
  have hs : Summable (fun j : ℤ => modeCoeff W (u + j) ^ B) := by
    simpa only [sub_neg_eq_add, add_comm u] using summable_modeCoeff_pow_shift W hB (-u)
  apply (hs.norm.mul_left (modeCoeff W 0 ^ A)).of_norm_bounded
  intro j
  rw [norm_mul, Real.norm_eq_abs (modeCoeff W _ ^ A), abs_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_modeCoeff_le_zero W _) _) (norm_nonneg _)


/-- Two total faces suffice for absolute convergence, even if the insertion covers
all but one face or the whole volume. -/
theorem summable_insertedModes_total (W : PlaquetteWeight) (A B : ℕ) (u : ℝ) (k : ℤ)
    (hAB : 2 ≤ A + B) :
    Summable (fun j : ℤ => modeCoeff W (u + j + k) ^ A * modeCoeff W (u + j) ^ B) := by
  by_cases hB : 2 ≤ B
  · exact summable_insertedModes W A B u k hB
  by_cases hA : 2 ≤ A
  · apply (summable_insertedModes W B A (u + k) (-k) hA).congr
    intro j
    rw [Int.cast_neg, show u + (k : ℝ) + (j : ℝ) + -(k : ℝ) = u + j by ring,
      show u + (k : ℝ) + (j : ℝ) = u + j + k by ring, mul_comm]
  have ha : A = 1 := by omega
  have hb : B = 1 := by omega
  subst A; subst B
  have hsq (v : ℝ) : Summable (fun j : ℤ => modeCoeff W (v + j) ^ 2) := by
    simpa only [sub_neg_eq_add, add_comm v] using (hasSum_modeCoeff_sq_shift W (-v)).summable
  apply ((hsq (u + k)).add (hsq u)).of_norm_bounded
  intro j
  simp only [pow_one, Real.norm_eq_abs, abs_mul,
    show u + (k : ℝ) + (j : ℝ) = u + j + k by ring]
  nlinarith [sq_nonneg (|modeCoeff W (u + j + k)| - |modeCoeff W (u + j)|),
    sq_abs (modeCoeff W (u + j + k)), sq_abs (modeCoeff W (u + j)), sq_nonneg (modeCoeff W (u + j)),
    sq_nonneg (modeCoeff W (u + j + k))]

/-- For a nonzero bound on the absolute mode coefficients, bounded multipliers,
and diverging exponents, the pointwise limits of the normalized powers may be summed. -/
theorem scaledModeSum_tendsto (W : PlaquetteWeight) (u r : ℝ) (hr : r ≠ 0)
    (hmax : ∀ j : ℤ, |modeCoeff W (u + j)| ≤ |r|)
    (f L : ℤ → ℝ) (C : ℝ) (hf : ∀ j, |f j| ≤ C)
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)
    (hL : ∀ j : ℤ, Tendsto (fun n => (modeCoeff W (u + j) / r) ^ v n) atTop (𝓝 (L j))) :
    Tendsto (fun n => (∑' j : ℤ, f j * modeCoeff W (u + j) ^ v n) / r ^ v n)
      atTop (𝓝 (∑' j : ℤ, f j * L j)) := by
  have hsq : Summable (fun j : ℤ => modeCoeff W (u + j) ^ 2) := by
    simpa only [sub_neg_eq_add, add_comm u] using (hasSum_modeCoeff_sq_shift W (-u)).summable
  have hdom : Summable (fun j : ℤ => C * ((modeCoeff W (u + j) / r) ^ 2)) := by
    simpa only [div_pow] using (hsq.div_const (r ^ 2)).mul_left C
  have h := tendsto_tsum_of_dominated_convergence (f := fun n j =>
      f j * (modeCoeff W (u + j) / r) ^ v n) hdom (fun j => (hL j).const_mul (f j)) (by
    filter_upwards [hv.eventually_ge_atTop 2] with n hn
    intro j
    rw [Real.norm_eq_abs, abs_mul, abs_pow, ← sq_abs (modeCoeff W (u + j) / r)]
    have hb : |modeCoeff W (u + j) / r| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hr)]
      exact hmax j
    exact mul_le_mul (hf j) (pow_le_pow_of_le_one (abs_nonneg _) hb hn)
      (by positivity) ((abs_nonneg _).trans (hf j)))
  simpa only [div_pow, ← mul_div_assoc, tsum_div_const] using h

/-- A nonzero unique largest mode in absolute value selects a single coefficient
ratio, including when its sign is negative. The denominator is eventually nonzero. -/
theorem modeSumRatio_tendsto_unique (W : PlaquetteWeight) (A : ℕ) (u : ℝ) (k j₀ : ℤ)
    (h₀ : modeCoeff W (u + j₀) ≠ 0)
    (hmax : ∀ j : ℤ, j ≠ j₀ → |modeCoeff W (u + j)| < |modeCoeff W (u + j₀)|) :
    (∀ᶠ B : ℕ in atTop, (∑' j : ℤ, modeCoeff W (u + j) ^ (A + B)) ≠ 0) ∧
    Tendsto (fun B => modeSumRatio W A B u k) atTop
      (𝓝 ((modeCoeff W (u + j₀ + k) / modeCoeff W (u + j₀)) ^ A)) := by
  let c := fun j : ℤ => modeCoeff W (u + j)
  let r := c j₀
  have hr : r ≠ 0 := h₀
  have hb (j : ℤ) : |c j| ≤ |r| := by
    by_cases hj : j = j₀
    · subst j; exact le_rfl
    · exact (hmax j hj).le
  have hp (j : ℤ) : Tendsto (fun B : ℕ => (c j / r) ^ B) atTop
      (𝓝 (if j = j₀ then (1 : ℝ) else 0)) := by
    by_cases hj : j = j₀
    · subst j; simp [r, div_self hr]
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hj h))]
      apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      rw [abs_div, div_lt_one (abs_pos.mpr hr)]
      exact hmax j hj
  have hs (f : ℤ → ℝ) (hf : ∀ j, |f j| ≤ modeCoeff W 0 ^ A) :
      Tendsto (fun B : ℕ => (∑' j, f j * c j ^ B) / r ^ B) atTop (𝓝 (f j₀)) := by
    simpa [mul_ite] using scaledModeSum_tendsto W u r hr hb f _ _ hf id tendsto_id hp
  have hg (x : ℝ) : |modeCoeff W x ^ A| ≤ modeCoeff W 0 ^ A := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_modeCoeff_le_zero W _) _
  have hn := hs (fun j => modeCoeff W (u + j + k) ^ A) (fun j => hg _)
  have hd : Tendsto (fun B : ℕ => (∑' j : ℤ, c j ^ (A + B)) / r ^ B)
      atTop (𝓝 (r ^ A)) := by
    simpa only [pow_add] using hs (fun j => c j ^ A) (fun j => hg _)
  refine ⟨?_, ?_⟩
  · filter_upwards [hd.eventually_ne (pow_ne_zero A hr)] with B hB
    exact fun h => hB (by simp [c, h])
  · have hh := hn.div hd (pow_ne_zero A hr)
    simpa only [Pi.div_def, modeSumRatio, c, r, div_div_div_cancel_right₀ (pow_ne_zero _ hr), div_pow] using hh


/-- For a finite set of modes tied at a positive maximal modulus, each exterior
parity gives a signed sum. These sums may coincide. The leading denominator on the
chosen parity is assumed nonzero. -/
theorem modeSumRatio_tendsto_parity (W : PlaquetteWeight) (A p : ℕ) (u : ℝ) (k : ℤ)
    (S : Finset ℤ) (r : ℝ) (hr : 0 < r)
    (hon : ∀ j ∈ S, |modeCoeff W (u + (j : ℝ))| = r)
    (hoff : ∀ j : ℤ, j ∉ S → |modeCoeff W (u + j)| < r)
    (hden : (∑ j ∈ S, modeCoeff W (u + j) ^ A * (modeCoeff W (u + j) / r) ^ p) ≠ 0) :
    (∀ᶠ n : ℕ in atTop, (∑' j : ℤ, modeCoeff W (u + j) ^ (A + (2 * n + p))) ≠ 0) ∧
    Tendsto (fun n : ℕ => modeSumRatio W A (2 * n + p) u k) atTop
      (𝓝 ((∑ j ∈ S, modeCoeff W (u + j + k) ^ A * (modeCoeff W (u + j) / r) ^ p) /
        ∑ j ∈ S, modeCoeff W (u + j) ^ A * (modeCoeff W (u + j) / r) ^ p)) := by
  let c := fun j : ℤ => modeCoeff W (u + j)
  let v := fun n : ℕ => 2 * n + p
  have hv : Tendsto v atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    dsimp [v]; omega
  have hb (j : ℤ) : |c j| ≤ |r| := by
    rw [abs_of_pos hr]
    by_cases hj : j ∈ S
    · exact (hon j hj).le
    · exact (hoff j hj).le
  let L := fun j : ℤ => if j ∈ S then (c j / r) ^ p else 0
  have hp (j : ℤ) : Tendsto (fun n : ℕ => (c j / r) ^ v n) atTop (𝓝 (L j)) := by
    by_cases hj : j ∈ S
    · have hsq : (c j / r) ^ 2 = 1 := by
        rw [← sq_abs, abs_div, abs_of_pos hr, show |c j| = r from hon j hj, div_self hr.ne']
        norm_num
      simp only [v, L, hj, ↓reduceIte, pow_add, pow_mul, hsq, one_pow, one_mul]
      exact tendsto_const_nhds
    · have habs : |c j / r| < 1 := by
        rw [abs_div, abs_of_pos hr, div_lt_one hr]
        exact hoff j hj
      simpa [L, hj, Function.comp_def] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).comp hv
  have hs (f : ℤ → ℝ) (hf : ∀ j, |f j| ≤ modeCoeff W 0 ^ A) :
      Tendsto (fun n => (∑' j, f j * c j ^ v n) / r ^ v n) atTop
        (𝓝 (∑ j ∈ S, f j * (c j / r) ^ p)) := by
    have H := scaledModeSum_tendsto W u r hr.ne' hb f L _ hf v hv hp
    have heq : (∑' j : ℤ, f j * L j) = ∑ j ∈ S, f j * (c j / r) ^ p := by
      rw [tsum_eq_sum (s := S) (fun j hj => by simp [L, hj])]
      exact Finset.sum_congr rfl fun j hj => by simp [L, hj]
    rwa [heq] at H
  have hg (x : ℝ) : |modeCoeff W x ^ A| ≤ modeCoeff W 0 ^ A := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_modeCoeff_le_zero W _) _
  have hn := hs (fun j => modeCoeff W (u + j + k) ^ A) (fun j => hg _)
  have hd : Tendsto (fun n : ℕ => (∑' j : ℤ, c j ^ (A + v n)) / r ^ v n)
      atTop (𝓝 (∑ j ∈ S, c j ^ A * (c j / r) ^ p)) := by
    simpa only [pow_add] using hs (fun j => c j ^ A) (fun j => hg _)
  refine ⟨?_, ?_⟩
  · filter_upwards [hd.eventually_ne hden] with n h
    exact fun h0 => h (by simp [c, v, h0])
  · have hh := hn.div hd hden
    simpa only [Pi.div_def, modeSumRatio, c, v, div_div_div_cancel_right₀ (pow_ne_zero _ hr.ne')] using hh


/-- Every integer twist has the same exterior limit. Strict positivity of the
plaquette weight implies strict dominance of its zero-frequency coefficient. -/
theorem modeSumRatio_tendsto_integer (W : PlaquetteWeight) (A : ℕ) (u k : ℤ) :
    (∀ᶠ B : ℕ in atTop, (∑' j : ℤ, modeCoeff W ((u : ℝ) + j) ^ (A + B)) ≠ 0) ∧
    Tendsto (fun B => modeSumRatio W A B u k) atTop
      (𝓝 ((modeCoeff W k / modeCoeff W 0) ^ A)) := by
  have hc : (u : ℝ) + ((-u : ℤ) : ℝ) = 0 := by simp
  have hz : modeCoeff W ((u : ℝ) + ((-u : ℤ) : ℝ)) ≠ 0 := by
    rw [hc]; exact (modeCoeff_zero_pos W).ne'
  have H := modeSumRatio_tendsto_unique W A u k (-u) hz (fun j hj => by
    rw [hc, abs_of_pos (modeCoeff_zero_pos W)]
    apply abs_modeCoeff_lt_zero
    intro he
    have hij : (u + j : ℤ) = 0 := by exact_mod_cast he
    omega)
  simpa only [hc, zero_add] using H

/-! ## Fixed-cutoff exterior limit -/

section FixedCutoff
open Real Complex Filter Topology MeasureTheory FourierTransform

/-- Window charge density times the integer representation character at charge `t`. -/
def windowCharacterDensity (W : PlaquetteWeight) (A : ℕ) (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t * (k : ℝ) : ℝ) : ℂ) * Complex.I) * (rho W A t : ℂ)

/-- Fixed-total-charge convolution with the insertion confined to the window. -/
def sectorWindowInsertion (W : PlaquetteWeight) (A B : ℕ) (k q : ℤ) : ℂ :=
  ∫ t : ℝ, windowCharacterDensity W A k t * (rho W B ((q : ℝ) - t) : ℂ)

/-- Unnormalized finite-volume inserted integral with a symmetric total-charge cutoff. -/
def cutoffWindowIntegral (W : PlaquetteWeight) (A B K : ℕ) (u : ℝ) (k : ℤ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) * (q : ℂ)) *
    sectorWindowInsertion W A B k q

/-- Finite-volume quotient for the window character. It defines a normalized
expectation when the cutoff partition function is nonzero. -/
def cutoffWindowRatio (W : PlaquetteWeight) (A B K : ℕ) (u : ℝ) (k : ℤ) : ℂ :=
  cutoffWindowIntegral W A B K u k / cutoffWindowIntegral W A B K u 0

/-- Scalar factor from the local central limit theorem for the exterior charge density. -/
def exteriorDensityScale (W : PlaquetteWeight) (B : ℕ) : ℝ :=
  sigmaW W * Real.sqrt (B : ℝ) / (Real.sqrt (2 * Real.pi) * Z0 W ^ B)

theorem windowCharacter_norm (W : PlaquetteWeight) (A : ℕ) (k : ℤ) (t : ℝ) :
    ‖windowCharacterDensity W A k t‖ = rho W A t := by
  rw [windowCharacterDensity, norm_mul, Complex.norm_exp, Complex.mul_I_re]
  simp [Complex.norm_real, Real.norm_of_nonneg (rho_nonneg W A t)]

theorem windowCharacter_integral (W : PlaquetteWeight) (A : ℕ) (hA : 1 ≤ A) (k : ℤ) :
    (∫ t : ℝ, windowCharacterDensity W A k t) = (modeCoeff W k : ℂ) ^ A := by
  have H := fourier_rho W hA (-(k : ℝ))
  rw [Real.fourier_real_eq_integral_exp_smul, modeCoeff_even] at H
  simpa only [smul_eq_mul, mul_neg, neg_mul, neg_neg, windowCharacterDensity] using H

/-- For a nonempty window and fixed integer sector, the locally rescaled
insertion tends to the free window moment. -/
theorem tendsto_scaled_sectorWindowInsertion (W : PlaquetteWeight) (A : ℕ) (hA : 1 ≤ A) (k q : ℤ) :
    Tendsto (fun B => (exteriorDensityScale W B : ℂ) * sectorWindowInsertion W A B k q)
      atTop (𝓝 ((modeCoeff W k : ℂ) ^ A)) := by
  obtain ⟨C, hC, hbound⟩ := scaledRho_uniform_bound W
  let f := windowCharacterDensity W A k
  have hf : AEStronglyMeasurable f volume := by
    exact (by fun_prop : Continuous (fun t : ℝ =>
      Complex.exp (((2 * Real.pi * t * (k : ℝ) : ℝ) : ℂ) * Complex.I))).aestronglyMeasurable.mul
        (rho_integrable W A).ofReal.aestronglyMeasurable
  have H : Tendsto (fun B : ℕ => ∫ t : ℝ, f t * (scaledRho W B ((q : ℝ) - t) : ℂ))
      atTop (𝓝 (∫ t : ℝ, f t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => rho W A t * C)
    · filter_upwards [eventually_ge_atTop 2] with B hB
      have hc : Continuous (fun t : ℝ => (scaledRho W B ((q : ℝ) - t) : ℂ)) := by
        unfold scaledRho
        apply Complex.continuous_ofReal.comp
        exact continuous_const.mul ((rho_continuous W hB).comp (continuous_const.sub continuous_id))
      exact hf.mul hc.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 2] with B hB
      exact Eventually.of_forall fun t => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖f t‖ = rho W A t from
          windowCharacter_norm W A k t]
        exact mul_le_mul_of_nonneg_left (hbound B hB _) (rho_nonneg W A t)
    · exact (rho_integrable W A).mul_const C
    · exact Eventually.of_forall fun t => by
        simpa using (((Complex.continuous_ofReal.tendsto 1).comp
          (tendsto_scaledRho W ((q : ℝ) - t))).const_mul (f t))
  have heq (B : ℕ) : (∫ t : ℝ, f t * (scaledRho W B ((q : ℝ) - t) : ℂ)) =
      (exteriorDensityScale W B : ℂ) * sectorWindowInsertion W A B k q := by
    rw [sectorWindowInsertion, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      simp only [f, scaledRho, exteriorDensityScale, Complex.ofReal_mul]; ring
  simpa only [heq, f, windowCharacter_integral W A hA k] using H

/-- For a nonempty window and fixed cutoff, the Dirichlet kernel multiplies the
rescaled window moment. The leading term vanishes at its roots. -/
theorem tendsto_scaled_cutoffWindowIntegral (W : PlaquetteWeight) (A K : ℕ) (hA : 1 ≤ A)
    (u : ℝ) (k : ℤ) :
    Tendsto (fun B => (exteriorDensityScale W B : ℂ) * cutoffWindowIntegral W A B K u k) atTop
      (𝓝 (dirichletKernel K (2 * Real.pi * u) * (modeCoeff W k : ℂ) ^ A)) := by
  simp only [dirichletKernel, cutoffWindowIntegral, Finset.mul_sum, Finset.sum_mul]
  simp_rw [mul_left_comm (↑(exteriorDensityScale W _) : ℂ)]
  apply tendsto_finset_sum_gen
  intro q _
  exact (tendsto_scaled_sectorWindowInsertion W A hA k q).const_mul _

set_option maxHeartbeats 800000 in
/-- For a nonempty window and nonvanishing cutoff phase sum, the exterior limit
is the zero-twist area law. The finite-volume denominator is eventually nonzero. -/
theorem cutoffWindowRatio_tendsto (W : PlaquetteWeight) (A K : ℕ) (hA : 1 ≤ A)
    (u : ℝ) (k : ℤ) (hD : dirichletKernel K (2 * Real.pi * u) ≠ 0) :
    (∀ᶠ B : ℕ in atTop, cutoffWindowIntegral W A B K u 0 ≠ 0) ∧
    Tendsto (fun B => cutoffWindowRatio W A B K u k) atTop
      (𝓝 (((modeCoeff W k : ℂ) / (modeCoeff W 0 : ℂ)) ^ A)) := by
  have hn := tendsto_scaled_cutoffWindowIntegral W A K hA u k
  have hd := tendsto_scaled_cutoffWindowIntegral W A K hA u 0
  have hnz : (modeCoeff W (↑(0 : ℤ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (modeCoeff_zero_pos W).ne'
  have hend := hd.eventually_ne (mul_ne_zero hD (pow_ne_zero A hnz))
  refine ⟨hend.mono (fun B h => (mul_ne_zero_iff.mp h).2), ?_⟩
  have H := hn.div hd (mul_ne_zero hD (pow_ne_zero A hnz))
  rw [mul_div_mul_left _ _ hD] at H
  rw [div_pow]
  apply Tendsto.congr' _ H
  filter_upwards [hend] with B hB
  change (exteriorDensityScale W B : ℂ) * cutoffWindowIntegral W A B K u k /
    ((exteriorDensityScale W B : ℂ) * cutoffWindowIntegral W A B K u 0) = _
  exact mul_div_mul_left _ _ (mul_ne_zero_iff.mp hB).1

/-- For a nonempty window, cutoff removal after the exterior limit preserves the
zero-twist window moment if all sufficiently large Dirichlet sums are nonzero. -/
theorem cutoffWindowRatio_iterated (W : PlaquetteWeight) (A : ℕ) (hA : 1 ≤ A)
    (u : ℝ) (k : ℤ) (hD : ∀ᶠ K : ℕ in atTop, dirichletKernel K (2 * Real.pi * u) ≠ 0) :
    Tendsto (fun K : ℕ => limUnder atTop (fun B => cutoffWindowRatio W A B K u k)) atTop
      (𝓝 (((modeCoeff W k : ℂ) / (modeCoeff W 0 : ℂ)) ^ A)) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [hD] with K hK
  exact (cutoffWindowRatio_tendsto W A K hA u k hK).2.limUnder_eq.symm


/-- Polynomial multiplying the first inverse exterior-volume correction to the density. -/
def exteriorChargeCorrection (W : PlaquetteWeight) (y : ℝ) : ℝ :=
  kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * y ^ 2

/-- Integrated first-order coefficient at a given sector cutoff. -/
def cutoffWindowCorrection (W : PlaquetteWeight) (A K : ℕ) (u : ℝ) (k : ℤ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) * (q : ℂ)) *
    ∫ t : ℝ, windowCharacterDensity W A k t * (exteriorChargeCorrection W ((q : ℝ) - t) : ℂ)

lemma windowCharacter_continuous (W : PlaquetteWeight) (A : ℕ) (hA : 2 ≤ A) (k : ℤ) :
    Continuous (windowCharacterDensity W A k) := by
  unfold windowCharacterDensity
  apply Continuous.mul _ (Complex.continuous_ofReal.comp (rho_continuous W hA))
  fun_prop

lemma windowCharacter_compact (W : PlaquetteWeight) (A : ℕ) (hA : 1 ≤ A) (k : ℤ) :
    HasCompactSupport (windowCharacterDensity W A k) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -((A : ℝ) / 2)) (b := (A : ℝ) / 2))
  intro t ht
  change windowCharacterDensity W A k t ≠ 0 at ht
  apply abs_le.mp
  by_contra! h
  exact ht (by simp [windowCharacterDensity, rho_eq_zero_of_abs_gt W hA h])

/-- The window character is integrable even for a single face, whose chosen
half-open representative introduces a boundary jump. -/
theorem windowCharacter_integrable (W : PlaquetteWeight) (A : ℕ) (k : ℤ) :
    Integrable (windowCharacterDensity W A k) volume := by
  apply (rho_integrable W A).mono'
  · exact (by fun_prop : Continuous (fun t : ℝ =>
      Complex.exp (((2 * Real.pi * t * (k : ℝ) : ℝ) : ℂ) * Complex.I))).aestronglyMeasurable.mul
        (rho_integrable W A).ofReal.aestronglyMeasurable
  · exact Eventually.of_forall fun t => (windowCharacter_norm W A k t).le

lemma compact_integrable_mul_continuous {R : Type*} [NormedRing R]
    {f g : ℝ → R} (hf : Integrable f volume) (hs : HasCompactSupport f) (hg : Continuous g) :
    Integrable (fun t => f t * g t) volume := by
  have he : Function.support (fun t => f t * g t) ⊆ tsupport f := by
    intro x hx
    by_contra hn
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])
  exact (integrableOn_iff_integrable_of_support_subset he).mp
    (hf.integrableOn.mul_continuousOn hg.continuousOn hs)

/-- On a nonempty window every continuous multiplier of the compactly supported
window-character density is integrable. -/
theorem windowCharacter_mul_continuous_integrable (W : PlaquetteWeight) (A : ℕ) (hA : 1 ≤ A)
    (k : ℤ) {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable (fun t => windowCharacterDensity W A k t * g t) volume :=
  compact_integrable_mul_continuous (windowCharacter_integrable W A k)
    (windowCharacter_compact W A hA k) hg

theorem scaledRho_difference_bound (W : PlaquetteWeight) :
    ∃ C : ℝ, ∀ (B : ℕ), 2 ≤ B → ∀ y : ℝ, |(B : ℝ) * (scaledRho W B y - 1)| ≤
      |exteriorChargeCorrection W y| + C * (1 + y ^ 4) := by
  obtain ⟨C, hC, hbd⟩ := scaledRho_first_order_bound W
  refine ⟨C, fun B hB y => ?_⟩
  have hn : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hn' : 0 < (B : ℝ) := by linarith
  let e := exteriorChargeCorrection W y
  have he : |(B : ℝ) * (scaledRho W B y - 1) - e| ≤ C * (1 + y ^ 4) := by
    have hrew : (B : ℝ) * (scaledRho W B y - 1) - e =
        (B : ℝ) * (scaledRho W B y - (1 + e / B)) := by field_simp [hn'.ne']; ring
    rw [hrew, abs_mul, abs_of_pos hn']
    calc (B : ℝ) * |scaledRho W B y - (1 + e / B)| ≤
        (B : ℝ) * (C * (1 + y ^ 4) / (B : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hbd B hB y) hn'.le
      _ = C * (1 + y ^ 4) / (B : ℝ) := by field_simp [hn'.ne']
      _ ≤ C * (1 + y ^ 4) := div_le_self (by positivity) hn
  have ht := abs_add_le ((B : ℝ) * (scaledRho W B y - 1) - e) e
  rw [sub_add_cancel] at ht
  linarith

theorem sectorWindowInsertion_firstOrder (W : PlaquetteWeight) (A : ℕ) (hA : 1 ≤ A)
    (k q : ℤ) :
    Tendsto (fun B : ℕ => (B : ℂ) * ((exteriorDensityScale W B : ℂ) *
      sectorWindowInsertion W A B k q - (modeCoeff W k : ℂ) ^ A)) atTop
      (𝓝 (∫ t : ℝ, windowCharacterDensity W A k t * (exteriorChargeCorrection W ((q : ℝ) - t) : ℂ))) := by
  let f := windowCharacterDensity W A k
  have hf : Integrable f volume := windowCharacter_integrable W A k
  have hs : HasCompactSupport f := windowCharacter_compact W A hA k
  let z := fun t : ℝ => (q : ℝ) - t
  have hz : Continuous z := continuous_const.sub continuous_id
  have hc (B : ℕ) (hB : 2 ≤ B) : Continuous (fun t => scaledRho W B (z t)) :=
    continuous_const.mul ((rho_continuous W hB).comp hz)
  obtain ⟨C, hbd⟩ := scaledRho_difference_bound W
  let b := fun t => |exteriorChargeCorrection W (z t)| + C * (1 + z t ^ 4)
  have hb : Continuous b := by dsimp [b, exteriorChargeCorrection]; fun_prop
  have HI : Tendsto (fun B : ℕ => ∫ t : ℝ, f t * (((B : ℝ) * (scaledRho W B (z t) - 1) : ℝ) : ℂ))
      atTop (𝓝 (∫ t : ℝ, f t * (exteriorChargeCorrection W (z t) : ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖ * b t)
    · filter_upwards [eventually_ge_atTop 2] with B hB
      exact hf.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul ((hc B hB).sub continuous_const))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 2] with B hB
      exact Eventually.of_forall fun t => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbd B hB _) (norm_nonneg _)
    · exact compact_integrable_mul_continuous hf.norm hs.norm hb
    · exact Eventually.of_forall fun t =>
        ((Complex.continuous_ofReal.tendsto _).comp (tendsto_mul_scaledRho_sub_one W (z t))).const_mul (f t)
  apply Tendsto.congr' _ HI
  filter_upwards [eventually_ge_atTop 2] with B hB
  have hI₁ : Integrable (fun t => f t * (scaledRho W B (z t) : ℂ)) volume :=
    compact_integrable_mul_continuous hf hs (Complex.continuous_ofReal.comp (hc B hB))
  have hrew (t : ℝ) : f t * (((B : ℝ) * (scaledRho W B (z t) - 1) : ℝ) : ℂ) =
      (B : ℂ) * (f t * (scaledRho W B (z t) : ℂ) - f t) := by push_cast; ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_sub hI₁ hf, ← windowCharacter_integral W A (by omega) k]
  congr 2
  rw [sectorWindowInsertion, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by simp only [f, z, scaledRho, exteriorDensityScale, Complex.ofReal_mul]; ring

theorem cutoffWindowIntegral_firstOrder (W : PlaquetteWeight) (A K : ℕ) (hA : 1 ≤ A)
    (u : ℝ) (l : ℤ) (hD : dirichletKernel K (2 * Real.pi * u) = 0) :
    Tendsto (fun B : ℕ => ((B : ℂ) * (exteriorDensityScale W B : ℂ)) *
      cutoffWindowIntegral W A B K u l) atTop (𝓝 (cutoffWindowCorrection W A K u l)) := by
  let T := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let e := fun q : ℤ => Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) * (q : ℂ))
  have hsum : ∑ q ∈ T, e q = 0 := hD
  have ht : Tendsto (fun B : ℕ => ∑ q ∈ T, e q * ((B : ℂ) * ((exteriorDensityScale W B : ℂ) *
      sectorWindowInsertion W A B l q - (modeCoeff W l : ℂ) ^ A)))
      atTop (𝓝 (cutoffWindowCorrection W A K u l)) := by
    unfold cutoffWindowCorrection
    apply tendsto_finset_sum_gen
    intro q _
    exact (sectorWindowInsertion_firstOrder W A hA l q).const_mul (e q)
  apply Tendsto.congr' _ ht
  exact Eventually.of_forall fun B => by
    change (∑ q ∈ T, e q * ((B : ℂ) * ((exteriorDensityScale W B : ℂ) *
      sectorWindowInsertion W A B l q - (modeCoeff W l : ℂ) ^ A))) =
      ((B : ℂ) * (exteriorDensityScale W B : ℂ)) * ∑ q ∈ T, e q * sectorWindowInsertion W A B l q
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring

/-- For a nonempty window at a zero of the leading phase sum, the first-order
coefficients control the exterior limit if the first-order denominator is nonzero. -/
theorem cutoffWindowRatio_tendsto_at_root (W : PlaquetteWeight) (A K : ℕ) (hA : 1 ≤ A)
    (u : ℝ) (k : ℤ) (hD : dirichletKernel K (2 * Real.pi * u) = 0)
    (hden : cutoffWindowCorrection W A K u 0 ≠ 0) :
    (∀ᶠ B : ℕ in atTop, cutoffWindowIntegral W A B K u 0 ≠ 0) ∧
    Tendsto (fun B => cutoffWindowRatio W A B K u k) atTop
      (𝓝 (cutoffWindowCorrection W A K u k / cutoffWindowCorrection W A K u 0)) := by
  have H := cutoffWindowIntegral_firstOrder W A K hA u
  have hn := H k hD
  have hd := H 0 hD
  have hnz := hd.eventually_ne hden
  refine ⟨hnz.mono (fun B h => (mul_ne_zero_iff.mp h).2), ?_⟩
  apply Tendsto.congr' _ (hn.div hd hden)
  filter_upwards [hnz] with B hB
  change (((B : ℂ) * (exteriorDensityScale W B : ℂ)) * cutoffWindowIntegral W A B K u k) /
    (((B : ℂ) * (exteriorDensityScale W B : ℂ)) * cutoffWindowIntegral W A B K u 0) = _
  exact mul_div_mul_left _ _ (mul_ne_zero_iff.mp hB).1

end FixedCutoff

section
open Real Complex Filter Topology MeasureTheory FourierTransform

open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.LocalGlobalLimits

/-- First moment of the window charge with the inserted character. -/
def windowFirstMoment (W : PlaquetteWeight) (A : ℕ) (k : ℤ) : ℂ :=
  ∫ t : ℝ, (t : ℂ) * windowCharacterDensity W A k t

theorem windowFirstMoment_zero (W : PlaquetteWeight) {A : ℕ} (hA : 1 ≤ A) :
    windowFirstMoment W A 0 = 0 := by
  let f := fun t : ℝ => (t : ℂ) * windowCharacterDensity W A 0 t
  have hr : ∀ᵐ t : ℝ ∂volume, rho W A (-t) = rho W A t := by
    rcases eq_or_lt_of_le hA with h | h
    · subst A
      filter_upwards [(baseDensity_sub_neg_ae W 0).symm] with t ht
      simpa only [rho, zero_sub, neg_neg] using ht
    · exact Eventually.of_forall (rho_even W (by omega))
  have he : (fun t => f (-t)) =ᵐ[volume] fun t => -f t := by
    filter_upwards [hr] with t ht
    simp [f, windowCharacterDensity, ht]
  have h := MeasureTheory.integral_neg_eq_self f volume
  rw [integral_congr_ae he, integral_neg] at h
  change (∫ t, f t) = 0
  linear_combination - (1/2 : ℂ) * h

theorem dirichletKernel_eq_phaseWindowSum (K : ℕ) (θ : ℝ) :
    dirichletKernel K θ = phaseWindowSum θ K := by
  unfold dirichletKernel phaseWindowSum sectorWindow
  exact Finset.sum_congr rfl fun j _ => by congr 1; ring

theorem dirichlet_moments_root (K : ℕ) (θ : ℝ) (hD : dirichletKernel K θ = 0) :
    dirichletMom2 K θ ≠ 0 ∧ dirichletMom1 K θ =
      -(Complex.I) * (Real.tan (θ/2) : ℂ) * dirichletMom2 K θ := by
  rw [dirichletKernel_eq_phaseWindowSum] at hD
  have e (j : ℤ) : Complex.exp (Complex.I * (θ:ℂ) * (j:ℂ)) = phaseExp θ ^ j := by
    rw [phaseExp_zpow]; congr 1; ring
  have hm₂ := moment2_ne_zero_of_phaseWindowSum_eq_zero hD
  simpa only [dirichletMom1, dirichletMom2, moment1, moment2, sectorWindow, e] using
    And.intro hm₂ ((div_eq_iff hm₂).mp (moment1_div_moment2_eq_neg_I_tan hD))

set_option maxHeartbeats 1500000 in
/-- For a nonempty window at a Dirichlet zero, the regulator correction
factorizes into a second sector moment and a window factor. The angle `u` is in turns. -/
theorem cutoffWindowCorrection_root (W : PlaquetteWeight) {A : ℕ} (hA : 1 ≤ A) (K : ℕ)
    (u : ℝ) (k : ℤ) (hD : dirichletKernel K (2*Real.pi*u) = 0) :
    cutoffWindowCorrection W A K u k =
      -((2 * Real.pi ^ 2 / varW W : ℝ) : ℂ) * dirichletMom2 K (2*Real.pi*u) *
      ((modeCoeff W k : ℂ)^A + 2 * Complex.I * (Real.tan (Real.pi*u) : ℂ) * windowFirstMoment W A k) := by
  let f := windowCharacterDensity W A k
  let E (q : ℤ) := Complex.exp (Complex.I * ((2*Real.pi*u : ℝ) : ℂ) * (q:ℂ))
  let S := Finset.Icc (-(K:ℤ)) (K:ℤ)
  let a : ℂ := (kurtosisW W / 8 : ℝ)
  let b : ℂ := (2 * Real.pi ^ 2 / varW W : ℝ)
  have tint {v : ℝ → ℂ} (hv : Continuous v) : Integrable (fun t => v t * f t) :=
    by simpa only [f, mul_comm] using windowCharacter_mul_continuous_integrable W A hA k hv
  have h₀ : Integrable f := windowCharacter_integrable W A k
  have h₁ : Integrable (fun t : ℝ => (t:ℂ)*f t) := tint Complex.continuous_ofReal
  have h₂ : Integrable (fun t : ℝ => (t:ℂ)^2*f t) := tint (Complex.continuous_ofReal.pow 2)
  let M₀ := ∫ t, f t
  let M₁ := ∫ t : ℝ, (t:ℂ)*f t
  let M₂ := ∫ t : ℝ, (t:ℂ)^2*f t
  have hterm (q : ℤ) : (∫ t : ℝ, f t * (exteriorChargeCorrection W ((q:ℝ)-t) : ℂ)) =
      (a*M₀ - b*M₂) + (q:ℂ)*(2*b*M₁) + (q:ℂ)^2*(-b*M₀) := by
    have e (t : ℝ) : f t * (exteriorChargeCorrection W ((q:ℝ)-t) : ℂ) =
        (a - b*(q:ℂ)^2) * f t + (2*b*q) * ((t:ℂ)*f t) - b*((t:ℂ)^2*f t) := by
      dsimp [exteriorChargeCorrection,a,b]
      push_cast
      ring
    simp_rw [e]
    let g₀ := fun t => (a-b*(q:ℂ)^2)*f t
    let g₁ := fun t : ℝ => (2*b*(q:ℂ))*((t:ℂ)*f t)
    let g₂ := fun t : ℝ => b*((t:ℂ)^2*f t)
    have i₀ : Integrable g₀ := h₀.const_mul _
    have i₁ : Integrable g₁ := h₁.const_mul _
    have i₂ : Integrable g₂ := h₂.const_mul _
    change (∫ t, (g₀ + g₁) t - g₂ t) = _
    rw [integral_sub (i₀.add i₁) i₂]
    change (∫ t, g₀ t + g₁ t) - _ = _
    rw [integral_add i₀ i₁]
    dsimp only [g₀, g₁, g₂]
    simp only [integral_const_mul, M₀, M₁, M₂]
    ring
  change (∑ q ∈ S, E q * (∫ t : ℝ, f t * (exteriorChargeCorrection W ((q:ℝ)-t) : ℂ))) = _
  have sr := (dirichlet_moments_root K (2*Real.pi*u) hD).2
  rw [show 2*Real.pi*u/2 = Real.pi*u by ring] at sr
  have hS : ∑ q ∈ S, E q = 0 := hD
  have hS₁ : ∑ q ∈ S, E q * (q:ℂ) = dirichletMom1 K (2*Real.pi*u) :=
    Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hS₂ : ∑ q ∈ S, E q * (q:ℂ)^2 = dirichletMom2 K (2*Real.pi*u) :=
    Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hexp (q : ℤ) : E q * (∫ t : ℝ, f t * (exteriorChargeCorrection W ((q:ℝ)-t) : ℂ)) =
      E q * (a*M₀-b*M₂) + (E q*(q:ℂ))*(2*b*M₁) + (E q*(q:ℂ)^2)*(-b*M₀) := by
    rw [hterm]
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, hS, hS₁, hS₂, sr]
  have hm : M₀ = (modeCoeff W k : ℂ)^A := windowCharacter_integral W A hA k
  rw [hm]
  change _ = -b * _ * (_ + _ * M₁)
  ring

/-- The normalized candidate on the subsequence of exceptional charge cutoffs. -/
def cutoffWindowRootValue (W : PlaquetteWeight) (A : ℕ) (u : ℝ) (k : ℤ) : ℂ :=
  ((modeCoeff W k : ℂ)^A + 2 * Complex.I * (Real.tan (Real.pi*u) : ℂ) * windowFirstMoment W A k) /
    (modeCoeff W 0 : ℂ)^A

/-- For a nonempty window every cancelling sharp cutoff has the same normalized
exterior limit. At each such cutoff the original denominator is eventually nonzero. -/
theorem cutoffWindowRatio_root_value (W : PlaquetteWeight) (A K : ℕ) (hA : 1 ≤ A)
    (u : ℝ) (k : ℤ) (hD : dirichletKernel K (2*Real.pi*u) = 0) :
    (∀ᶠ B : ℕ in atTop, cutoffWindowIntegral W A B K u 0 ≠ 0) ∧
    Tendsto (fun B => cutoffWindowRatio W A B K u k) atTop (𝓝 (cutoffWindowRootValue W A u k)) := by
  let c : ℂ := -((2 * Real.pi ^ 2 / varW W : ℝ) : ℂ) * dirichletMom2 K (2*Real.pi*u)
  have hc : c ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr ?_) (dirichlet_moments_root K _ hD).1
    exact_mod_cast div_ne_zero (by positivity : 2 * Real.pi^2 ≠ 0) (varW_pos W).ne'
  have hbase : (modeCoeff W 0 : ℂ) ≠ 0 := by exact_mod_cast (modeCoeff_zero_pos W).ne'
  have hd : cutoffWindowCorrection W A K u 0 = c * (modeCoeff W 0 : ℂ)^A := by
    simp only [cutoffWindowCorrection_root W hA K u 0 hD, windowFirstMoment_zero W hA, mul_zero,
      add_zero, Int.cast_zero, c]
  have H := cutoffWindowRatio_tendsto_at_root W A K hA u k hD (hd ▸ mul_ne_zero hc (pow_ne_zero A hbase))
  refine ⟨H.1, ?_⟩
  have he : cutoffWindowCorrection W A K u k / cutoffWindowCorrection W A K u 0 =
      cutoffWindowRootValue W A u k := by
    rw [hd, cutoffWindowCorrection_root W hA K u k hD]
    exact mul_div_mul_left _ _ hc
  exact he ▸ H.2

theorem cutoffWindowRootValue_eq_regular_iff (W : PlaquetteWeight) (A : ℕ) (u : ℝ)
    (k : ℤ) {K : ℕ} (hD : dirichletKernel K (2*Real.pi*u) = 0) :
    cutoffWindowRootValue W A u k = ((modeCoeff W k : ℂ) / (modeCoeff W 0 : ℂ))^A ↔
      windowFirstMoment W A k = 0 := by
  have hm := moment1_ne_zero_of_phaseWindowSum_eq_zero ((dirichletKernel_eq_phaseWindowSum K _).symm ▸ hD)
  have htan : (Real.tan (Real.pi*u) : ℂ) ≠ 0 := by
    intro ht
    have H := moment1_div_moment2_eq_neg_I_tan ((dirichletKernel_eq_phaseWindowSum K _).symm ▸ hD)
    rw [show 2*Real.pi*u/2 = Real.pi*u by ring, ht, mul_zero, div_eq_zero_iff] at H
    exact H.elim hm (moment2_ne_zero_of_phaseWindowSum_eq_zero ((dirichletKernel_eq_phaseWindowSum K _).symm ▸ hD))
  have hz : (modeCoeff W 0 : ℂ)^A ≠ 0 := pow_ne_zero A (by exact_mod_cast (modeCoeff_zero_pos W).ne')
  rw [cutoffWindowRootValue, div_pow, div_left_inj₀ hz, add_eq_left, mul_eq_zero]
  exact or_iff_right (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) htan)

/-- In a Hausdorff space a two-valued family with a frequent first branch
converges precisely when both values agree or the second branch eventually disappears. -/
theorem tendsto_two_values_iff {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℕ → X} {P : ℕ → Prop} {a b L : X} (hP : ∃ᶠ n in atTop, P n)
    (ha : ∀ n, P n → f n = a) (hb : ∀ n, ¬ P n → f n = b) :
    Tendsto f atTop (𝓝 L) ↔ L = a ∧ (a = b ∨ ∀ᶠ n in atTop, P n) := by
  constructor
  · intro h
    have hL : L = a := tendsto_nhds_unique_of_frequently_eq h tendsto_const_nhds (hP.mono ha)
    refine ⟨hL, ?_⟩
    by_cases hE : ∀ᶠ n in atTop, P n
    · exact Or.inr hE
    · have hfreq : ∃ᶠ n in atTop, ¬ P n := not_eventually.mp hE
      have hLb : L = b := tendsto_nhds_unique_of_frequently_eq h tendsto_const_nhds (hfreq.mono hb)
      exact Or.inl (hL.symm.trans hLb)
  · rintro ⟨rfl, h | h⟩
    · apply Tendsto.congr' _ tendsto_const_nhds
      exact Eventually.of_forall fun n => by
        by_cases hp : P n
        · exact (ha n hp).symm
        · exact h.trans (hb n hp).symm
    · apply Tendsto.congr' _ tendsto_const_nhds
      exact h.mono fun n hn => (ha n hn).symm


/-- For a nonempty window the exterior-first sharp-cutoff limit exists exactly
when the first insertion moment vanishes or all sufficiently large cutoffs have nonzero
Dirichlet sum. When the limit exists it is the regular zero-twist value. -/
theorem cutoffWindowRatio_outer_iff (W : PlaquetteWeight) (A : ℕ) (hA : 1 ≤ A)
    (u : ℝ) (k : ℤ) (L : ℂ) :
    Tendsto (fun K : ℕ => limUnder atTop (fun B => cutoffWindowRatio W A B K u k)) atTop (𝓝 L) ↔
      L = ((modeCoeff W k : ℂ) / (modeCoeff W 0 : ℂ))^A ∧
      (windowFirstMoment W A k = 0 ∨ ∀ᶠ K : ℕ in atTop, dirichletKernel K (2*Real.pi*u) ≠ 0) := by
  let P := fun K : ℕ => dirichletKernel K (2*Real.pi*u) ≠ 0
  let f := fun K : ℕ => limUnder atTop (fun B => cutoffWindowRatio W A B K u k)
  have hP : ∃ᶠ K : ℕ in atTop, P K := by
    simpa only [P, dirichletKernel_eq_phaseWindowSum] using Filter.not_eventually.mp (not_eventually_zero (2*Real.pi*u))
  have ha (K : ℕ) (h : P K) : f K = ((modeCoeff W k : ℂ) / (modeCoeff W 0 : ℂ))^A :=
    (cutoffWindowRatio_tendsto W A K hA u k h).2.limUnder_eq
  have hb (K : ℕ) (h : ¬P K) : f K = cutoffWindowRootValue W A u k :=
    (cutoffWindowRatio_root_value W A K hA u k (not_ne_iff.mp h)).2.limUnder_eq
  rw [tendsto_two_values_iff hP ha hb]
  by_cases h : ∀ᶠ K : ℕ in atTop, P K
  · simp only [P] at h
    simp only [P, h, or_true]
  · have hf : ∃ᶠ K : ℕ in atTop, ¬ P K := Filter.not_eventually.mp h
    obtain ⟨K, hK⟩ := hf.exists
    have hc := cutoffWindowRootValue_eq_regular_iff W A u k (not_ne_iff.mp hK)
    change (_ ∧ (_ ∨ ∀ᶠ K : ℕ in atTop, P K)) ↔ (_ ∧ (_ ∨ ∀ᶠ K : ℕ in atTop, P K))
    simp only [h, or_false]
    exact and_congr_right fun _ => eq_comm.trans hc

/-- Every nonempty window has the regular exterior-first limit at irrational twist. -/
theorem cutoffWindowRatio_outer_irrational (W : PlaquetteWeight) (A : ℕ) (hA : 1 ≤ A)
    {u : ℝ} (hu : Irrational u) (k : ℤ) :
    Tendsto (fun K : ℕ => limUnder atTop (fun B => cutoffWindowRatio W A B K u k)) atTop
      (𝓝 (((modeCoeff W k : ℂ) / (modeCoeff W 0 : ℂ))^A)) := by
  apply cutoffWindowRatio_iterated W A hA u k
  exact Eventually.of_forall fun K => by rw [dirichletKernel_eq_phaseWindowSum]; exact phaseWindowSum_ne_zero_of_irrational_twist hu K

/-- For a nonempty window at reduced rational twist p/q with q positive, the
iterated limit exists precisely for q = 1, even q, or zero first insertion moment. -/
theorem cutoffWindowRatio_outer_rat_iff (W : PlaquetteWeight) (A : ℕ) (hA : 1 ≤ A)
    (p : ℤ) {q : ℕ} (hq : 0 < q) (hcop : Int.gcd p q = 1) (k : ℤ) (L : ℂ) :
    Tendsto (fun K : ℕ => limUnder atTop (fun B => cutoffWindowRatio W A B K ((p:ℝ)/q) k)) atTop
      (𝓝 L) ↔ L = ((modeCoeff W k : ℂ) / (modeCoeff W 0 : ℂ))^A ∧
      (windowFirstMoment W A k = 0 ∨ q = 1 ∨ Even q) := by
  rw [cutoffWindowRatio_outer_iff W A hA, ← eventually_ne_zero_rat_iff p hq hcop]
  simp only [dirichletKernel_eq_phaseWindowSum]


/-- For every admissible plaquette weight the first charge moment of a single
face and unit character has strictly positive imaginary part. -/
theorem windowFirstMoment_one_im_pos (W : PlaquetteWeight) :
    0 < (windowFirstMoment W 1 1).im := by
  let f := fun t : ℝ => (t:ℂ) * windowCharacterDensity W 1 1 t
  let g := fun t : ℝ => t * Real.sin (2*Real.pi*t) * W.w (2*Real.pi*t)
  let S := Set.Ioc (-1/2 : ℝ) (1/2)
  have hi : Integrable f := by
    simpa only [f, mul_comm] using windowCharacter_mul_continuous_integrable W 1 (by decide) 1 Complex.continuous_ofReal
  have he (t : ℝ) : (f t).im = S.indicator g t := by
    by_cases h : t ∈ S
    · simp only [Set.indicator_of_mem h]
      change -1/2 < t ∧ t ≤ 1/2 at h
      simp only [f, g, windowCharacterDensity, Int.cast_one, mul_one, rho, baseDensity, ite_eq_left_iff.mpr (fun hn => (hn h).elim),
        Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_mul, add_zero, zero_add,
        Complex.exp_ofReal_mul_I_im]
      ring
    · rw [Set.indicator_of_notMem h]
      change ¬ (-1/2 < t ∧ t ≤ 1/2) at h
      simp only [f, windowCharacterDensity, rho, baseDensity_eq_zero_of_not_mem W h,
        Complex.ofReal_zero, mul_zero, Complex.zero_im]
  change 0 < (∫ t, f t).im
  rw [← show (∫ t, (f t).im) = (∫ t, f t).im from integral_im hi]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc]
  change 0 < ∫ t in Set.Ioc (-1/2 : ℝ) (1/2), g t
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  have hc : Continuous g := (continuous_id.mul (Real.continuous_sin.comp
    (continuous_const.mul continuous_id))).mul (W.cont.comp (continuous_const.mul continuous_id))
  apply intervalIntegral.integral_pos (by norm_num) hc.continuousOn
  · intro t ht
    apply mul_nonneg _ (W.pos _).le
    rcases le_total 0 t with hp | hn
    · apply mul_nonneg hp (Real.sin_nonneg_of_mem_Icc ⟨by positivity, ?_⟩)
      calc 2*Real.pi*t ≤ 2*Real.pi*(1/2) := mul_le_mul_of_nonneg_left ht.2 (by positivity)
           _ = Real.pi := by ring
    · apply mul_nonneg_of_nonpos_of_nonpos hn (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos, mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hn]) ?_)
      calc -Real.pi = 2*Real.pi*(-1/2) := by ring
           _ ≤ 2*Real.pi*t := mul_le_mul_of_nonneg_left (le_of_lt ht.1) (by positivity)
  · refine ⟨1/4, ⟨by norm_num, by norm_num⟩, ?_⟩
    change 0 < 1/4 * Real.sin (2*Real.pi*(1/4)) * W.w _
    rw [show 2*Real.pi*(1/4) = Real.pi/2 by ring, Real.sin_pi_div_two]
    exact mul_pos (by norm_num) (W.pos _)

/-- At twist one third, no exterior-first sharp-cutoff limit exists for a
single-face unit-character insertion, for any allowed plaquette weight. -/
theorem cutoffWindowRatio_one_third_no_limit (W : PlaquetteWeight) (L : ℂ) :
    ¬ Tendsto (fun K : ℕ => limUnder atTop (fun B => cutoffWindowRatio W 1 B K (1/3) 1)) atTop (𝓝 L) := by
  intro H
  have hs := ((cutoffWindowRatio_outer_rat_iff W 1 (by decide) 1 (q := 3) (by decide) (by decide) 1 L).mp
    (by simpa only [Int.cast_one, Nat.cast_ofNat] using H)).2
  have h : windowFirstMoment W 1 1 ≠ 0 := fun h => (windowFirstMoment_one_im_pos W).ne' (by simp [h])
  simp [h, show ¬ Even (3:ℕ) by decide] at hs

section
open Real Complex MeasureTheory FourierTransform
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_184

/-- For a nonempty window the derivative of its Fourier factor equals the
inserted first charge moment multiplied by `2πi`. -/
theorem hasDerivAt_modeCoeff_pow_windowMoment (W : PlaquetteWeight) (A : ℕ) (hA : 1 ≤ A) (k : ℤ) :
    HasDerivAt (fun ξ : ℝ => (modeCoeff W ξ : ℂ)^A)
      ((2 * Real.pi * Complex.I) * ∫ t : ℝ, windowCharacterDensity W A k t * (t : ℂ)) (k : ℝ) := by
  let f := fun t : ℝ => (rho W A t : ℂ)
  have hf : Integrable f volume := (rho_integrable W A).ofReal
  have hm : Integrable (fun t : ℝ => t • f t) volume := by
    simpa [windowCharacterDensity, f, Complex.real_smul, mul_comm] using
      windowCharacter_mul_continuous_integrable W A hA 0 Complex.continuous_ofReal
  have H := (Real.hasDerivAt_fourier hf hm (-(k : ℝ))).scomp (k : ℝ) (hasDerivAt_neg (k : ℝ))
  have hg : (𝓕 f) ∘ (fun t : ℝ => -t) = fun ξ : ℝ => (modeCoeff W ξ : ℂ)^A := by
    funext ξ
    simp only [Function.comp_apply, f, fourier_rho W hA, modeCoeff_even]
  rw [hg] at H
  have he : 𝓕 (fun t : ℝ => ((-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) • f t)) (-(k : ℝ)) =
      -((2 * Real.pi * Complex.I) * ∫ t : ℝ, windowCharacterDensity W A k t * (t : ℂ)) := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      simp only [smul_eq_mul, windowCharacterDensity, f, mul_neg, neg_mul, neg_neg]
      ring
  simpa only [he, neg_one_smul, neg_neg] using H

/-- At integer frequency `k`, the first charge moment of a nonempty window is
`A c(k)^(A−1) c′(k)/(2πi)`. -/
theorem windowMoment_eq_modeCoeff_deriv (W : PlaquetteWeight) (A : ℕ) (hA : 1 ≤ A) (k : ℤ) :
    (∫ t : ℝ, windowCharacterDensity W A k t * (t : ℂ)) =
      (((A : ℝ) * (modeCoeff W k)^(A-1) * deriv (modeCoeff W) k : ℝ) : ℂ) /
        (2 * Real.pi * Complex.I) := by
  have h₁ : DifferentiableAt ℝ (fun x : ℝ => (modeCoeff W x : ℂ)) (k : ℝ) := by
    simpa only [pow_one] using (hasDerivAt_modeCoeff_pow_windowMoment W 1 le_rfl k).differentiableAt
  have hc : DifferentiableAt ℝ (modeCoeff W) (k : ℝ) := Complex.reCLM.differentiableAt.comp _ h₁
  have hd := (hc.hasDerivAt.pow A).ofReal_comp
  have hd' : HasDerivAt (fun ξ : ℝ => (modeCoeff W ξ : ℂ)^A)
      (((A : ℝ) * (modeCoeff W k)^(A-1) * deriv (modeCoeff W) k : ℝ) : ℂ) (k : ℝ) := by
    simpa only [Pi.pow_apply, Complex.ofReal_pow] using hd
  apply (eq_div_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)).mpr
  rw [mul_comm]
  exact (hasDerivAt_modeCoeff_pow_windowMoment W A hA k).unique hd'

/-- For a nonempty window the charge moment vanishes exactly when the derivative
of the window Fourier factor vanishes at the integer insertion frequency. -/
theorem windowFirstMoment_eq_zero_iff (W : PlaquetteWeight) (A : ℕ) (hA : 1 ≤ A) (k : ℤ) :
    windowFirstMoment W A k = 0 ↔ (A : ℝ) * (modeCoeff W k)^(A-1) * deriv (modeCoeff W) k = 0 := by
  have H := windowMoment_eq_modeCoeff_deriv W A hA k
  rw [show windowFirstMoment W A k = ∫ t : ℝ, windowCharacterDensity W A k t * (t : ℂ) from
    integral_congr_ae (Filter.Eventually.of_forall fun t => mul_comm _ _), H]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

end

/-- Character of the real charge variable, with frequency measured in units of `2π`. -/
def chargePhase (v t : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ) * t)

lemma norm_chargePhase (v t : ℝ) : ‖chargePhase v t‖ = 1 := by
  rw [chargePhase, Complex.norm_exp]
  simp [Complex.mul_re]

lemma chargePhase_measurable (v : ℝ) : Measurable (chargePhase v) := by
  unfold chargePhase; fun_prop

lemma chargePhase_add (v w t : ℝ) : chargePhase (v+w) t = chargePhase v t * chargePhase w t := by
  unfold chargePhase
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma chargePhase_sub_right (v t y : ℝ) :
    chargePhase v y * chargePhase v (t-y) = chargePhase v t := by
  unfold chargePhase; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma windowChar_eq (W : PlaquetteWeight) (A : ℕ) (k : ℤ) (t : ℝ) :
    windowCharacterDensity W A k t = chargePhase k t * (rho W A t : ℂ) := by
  unfold windowCharacterDensity chargePhase
  congr 2; push_cast; ring

lemma continuous_chargeMoment (W : PlaquetteWeight) {A : ℕ} (hA : 1 ≤ A) (v : ℝ) :
    (∫ t, chargePhase v t * (rho W A t : ℂ)) = (modeCoeff W v : ℂ)^A := by
  have H := fourier_rho W hA (-v)
  rw [Real.fourier_real_eq_integral_exp_smul, modeCoeff_even] at H
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)) H
  dsimp only
  simp only [smul_eq_mul, chargePhase]
  congr 2; push_cast; ring

lemma windowCharge_integrable (W : PlaquetteWeight) (A : ℕ) (v : ℝ) :
    Integrable (fun t => chargePhase v t * (rho W A t : ℂ)) := by
  refine (rho_integrable W A).mono'
    ((chargePhase_measurable v).aestronglyMeasurable.mul (rho_integrable W A).ofReal.aestronglyMeasurable) ?_
  exact .of_forall fun t => by simp [norm_chargePhase, Real.norm_of_nonneg (rho_nonneg W A t)]

/-- For `1 ≤ A`, `2 ≤ B` and `A+B ≤ K`, the sector cutoff gives the periodized
exterior integral. -/
theorem cutoffWindowIntegral_eq_periodization (W : PlaquetteWeight) {A B K : ℕ}
    (hA : 1 ≤ A) (hB : 2 ≤ B) (hK : A+B ≤ K) (u : ℝ) (k : ℤ) :
    cutoffWindowIntegral W A B K u k =
      ∫ t, (chargePhase (u+k) t * (rho W A t : ℂ)) *
        extFactor W B (2*Real.pi*u) (2*Real.pi*t) := by
  let S := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let f (q : ℤ) (t : ℝ) := chargePhase u q * (windowCharacterDensity W A k t * (rho W B (q-t) : ℂ))
  have hI (q : ℤ) : Integrable (f q) := by
    obtain ⟨b,C,hb,hbC,hC⟩ := exists_plaquetteWeight_bounds W
    have hc : Continuous (fun t : ℝ => (rho W B (q-t) : ℂ)) :=
      Complex.continuous_ofReal.comp ((rho_continuous W hB).comp (continuous_const.sub continuous_id))
    have hmeas : AEStronglyMeasurable (f q) volume := by
      unfold f; simp_rw [windowChar_eq]
      exact ((windowCharge_integrable W A k).aestronglyMeasurable.mul hc.aestronglyMeasurable).const_mul _
    refine ((rho_integrable W A).mul_const (C^B)).mono' hmeas (.of_forall fun t => ?_)
    dsimp only [f]
    rw [norm_mul, norm_chargePhase, one_mul, norm_mul, windowCharacter_norm,
      Complex.norm_real, Real.norm_of_nonneg (rho_nonneg W B _)]
    exact mul_le_mul_of_nonneg_left (rho_le_pow_bound W (hb.le.trans hbC) (fun x => (hC x).2) _ (by omega) _)
      (rho_nonneg W A t)
  have he (q : ℤ) : chargePhase u q * sectorWindowInsertion W A B k q = ∫ t, f q t := by
    unfold f sectorWindowInsertion
    rw [integral_const_mul]
  change ∑ q ∈ S, chargePhase u q * sectorWindowInsertion W A B k q = _
  simp_rw [he]
  rw [← integral_finsetSum S (fun q _ => hI q)]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  have hzero (q : ℤ) (hq : q ∉ S) : f q t = 0 := by
    by_cases h : (A:ℝ)/2 < |t|
    · simp [f, windowChar_eq, rho_eq_zero_of_abs_gt W hA h]
    · have hqabs : (K : ℤ) < |q| := by
        simp only [S, Finset.mem_Icc, not_and_or, not_le] at hq
        have h1 := le_abs_self q
        have h2 := neg_le_abs q
        omega
      have hh : (K:ℝ) < |(q:ℝ)| := by exact_mod_cast hqabs
      have hk : (A:ℝ) + B ≤ K := by exact_mod_cast hK
      have htri := abs_sub_le (q:ℝ) t 0
      rw [sub_zero, sub_zero] at htri
      have hout : (B:ℝ)/2 < |(q:ℝ)-t| := by push Not at h; linarith
      simp [f, rho_eq_zero_of_abs_gt W (by omega : 1 ≤ B) hout]
  dsimp only
  have hsum : (∑' q : ℤ, f q t) = ∑ q ∈ S, f q t := tsum_eq_sum hzero
  rw [← hsum, extFactor, ← tsum_mul_left]
  apply tsum_congr; intro q
  have hr : 2 * Real.pi * t / (2 * Real.pi) = t := by field_simp [Real.pi_ne_zero]
  rw [hr]
  change f q t = _ * (chargePhase u (q-t) * _)
  dsimp only [f]
  rw [windowChar_eq, chargePhase_add, ← chargePhase_sub_right u q t]
  ring

/-- For `1 ≤ A`, `2 ≤ B` and `A+B ≤ K`, the integral has the same mode expansion
as the periodic link integral. -/
theorem cutoffWindowIntegral_eq_modes (W : PlaquetteWeight) {A B K : ℕ}
    (hA : 1 ≤ A) (hB : 2 ≤ B) (hK : A+B ≤ K) (u : ℝ) (k : ℤ) :
    cutoffWindowIntegral W A B K u k =
      ((∑' j : ℤ, modeCoeff W (u+j+k)^A * modeCoeff W (u+j)^B : ℝ) : ℂ) := by
  let a (j : ℤ) : ℂ := (modeCoeff W ((j:ℝ)-u) : ℂ)^B
  let f (j : ℤ) (t : ℝ) := a j * (chargePhase (u+k-j) t * (rho W A t : ℂ))
  have hI (j : ℤ) : Integrable (f j) := (windowCharge_integrable W A _).const_mul _
  have hs : Summable (fun j => ∫ t, ‖f j t‖) := by
    have h (j : ℤ) : (∫ t, ‖f j t‖) = |modeCoeff W ((j:ℝ)-u)^B| * ∫ t, rho W A t := by
      simp only [f, a, norm_mul, norm_chargePhase, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (rho_nonneg _ _ _), norm_pow, Real.norm_eq_abs, abs_pow, integral_const_mul]
    simp_rw [h]
    exact (summable_modeCoeff_pow_shift W hB u).abs.mul_right _
  rw [cutoffWindowIntegral_eq_periodization W hA hB hK]
  have hF (t : ℝ) : (chargePhase (u+k) t * (rho W A t : ℂ)) * extFactor W B (2*Real.pi*u) (2*Real.pi*t) =
      ∑' j : ℤ, f j t := by
    rw [extFactor_eq_dual_tsum W hB, ← tsum_mul_left]
    have hu : 2 * Real.pi * u / (2*Real.pi) = u := by field_simp [Real.pi_ne_zero]
    rw [hu]
    apply tsum_congr
    intro j
    have hph : Complex.exp (-Complex.I * j * (((2*Real.pi*t : ℝ) : ℂ))) = chargePhase (-(j:ℝ)) t := by
      unfold chargePhase; congr 1; push_cast; ring
    simp only [f,a, sub_eq_add_neg, chargePhase_add, hph]
    ring
  simp_rw [hF]
  rw [← integral_tsum_of_summable_integral_norm hI hs, Complex.ofReal_tsum]
  rw [← Equiv.tsum_eq (Equiv.neg ℤ) (fun j : ℤ => ∫ t, f j t)]
  apply tsum_congr; intro j
  simp only [Equiv.neg_apply, f, integral_const_mul, continuous_chargeMoment W hA,
    a, Int.cast_neg, sub_neg_eq_add, Complex.ofReal_mul, Complex.ofReal_pow]
  have hmode : modeCoeff W (-(j:ℝ)-u) = modeCoeff W (u+j) := by
    rw [show -(j:ℝ)-u = -(u+j) by ring, modeCoeff_even]
  rw [hmode]
  ring_nf

end

/-- Signed multiplicity of a link on the boundary of a set of oriented plaquettes.
Equal occurrences with opposite orientations cancel. -/
def boundaryMultiplicity {P E : Type*} [DecidableEq E] (S : Finset P)
    (b r t l : P → E) (e : E) : ℤ :=
  ∑ p ∈ S, ((if e = b p then 1 else 0) + (if e = r p then 1 else 0) -
    (if e = t p then 1 else 0) - (if e = l p then 1 else 0))

/-- The oriented sum over the boundary links equals the sum of the enclosed curls. -/
theorem boundaryHolonomy_eq_sum_curl {P E : Type*} [Fintype E] [DecidableEq E] (S : Finset P)
    (b r t l : P → E) (a : E → Angle) :
    ∑ e, boundaryMultiplicity S b r t l e • a e =
      ∑ p ∈ S, (a (b p) + a (r p) - a (t p) - a (l p)) := by
  classical
  simp only [boundaryMultiplicity, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [sub_smul, add_smul, ite_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- On an open rectangle the link holonomy of a window is the sum of its curls. -/
theorem openBoundaryHolonomy {L M : ℕ} (S : Finset (Face L M)) (a : OpenEdge L M → Angle) :
    ∑ e, boundaryMultiplicity S (fun p => .inl (p.1, p.2.castSucc))
      (fun p => .inr (p.1.succ, p.2)) (fun p => .inl (p.1, p.2.succ))
      (fun p => .inr (p.1.castSucc, p.2)) e • a e = ∑ p ∈ S, openCurl L M a p :=
  boundaryHolonomy_eq_sum_curl _ _ _ _ _ _

/-- On a periodic rectangle the boundary multiplicity uses cyclic neighboring edges. -/
theorem torusBoundaryHolonomy {l m : ℕ} (S : Finset (TorusFace l m)) (a : TorusEdge l m → Angle) :
    ∑ e, boundaryMultiplicity S (fun p => .inl p)
      (fun p => .inr (p.1+1, p.2)) (fun p => .inl (p.1, p.2+1))
      (fun p => .inr p) e • a e = ∑ p ∈ S, torusCurl l m a p :=
  boundaryHolonomy_eq_sum_curl _ _ _ _ _ _

/-- The integer character of a sum of plaquette angles shifts the source on the window. -/
theorem insert_window_character {ι : Type*} [Fintype ι] [DecidableEq ι] (W : PlaquetteWeight)
    (u : ℝ) (k : ℤ) (S : Finset ι) (c : ι → Angle) :
    fourier k (∑ p ∈ S, c p) * ∏ p, faceMode W u (c p) =
      ∏ p, faceMode W (if p ∈ S then u + k else u) (c p) := by
  classical
  have hc : fourier k (∑ p ∈ S, c p) = ∏ p ∈ S, fourier k (c p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
      simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  rw [hc, ← Fintype.prod_ite_mem S (fun p => fourier k (c p)), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  split_ifs
  · exact faceMode_fourier_mul W u k _
  · simp

/-- For at least two periodic faces and nonzero spectral partition function,
the normalized link integral equals the spectral ratio. -/
theorem torusLoop_eq_modeSumRatio {l m : ℕ} [Nonempty (OtherFace l m)] (W : PlaquetteWeight)
    (u : ℝ) (k : ℤ) (S : Finset (TorusFace l m))
    (hZ : (∑' j : ℤ, modeCoeff W (u+j) ^ (S.card+Sᶜ.card)) ≠ 0) :
    torusLinkIntegral l m W (fun _ => u) ≠ 0 ∧
    torusLinkIntegral l m W (fun p => if p ∈ S then u+k else u) /
      torusLinkIntegral l m W (fun _ => u) = (modeSumRatio W S.card Sᶜ.card u k : ℂ) := by
  have hcard : S.card + Sᶜ.card = Fintype.card (TorusFace l m) := by
    rw [add_comm, Finset.card_compl_add_card]
  rw [torusPartition_eq_tsum, ← hcard, torusInserted_eq_tsum]
  exact ⟨Complex.ofReal_ne_zero.mpr hZ, (Complex.ofReal_div _ _).symm⟩

/-- For `1 ≤ A`, `2 ≤ B` and `A+B ≤ K`, the finite-volume sector quotient equals
the spectral quotient. Normalization requires a nonzero partition function. -/
theorem cutoffWindowRatio_eq_modeSumRatio (W : PlaquetteWeight) {A B K : ℕ}
    (hA : 1 ≤ A) (hB : 2 ≤ B) (hK : A+B ≤ K) (u : ℝ) (k : ℤ) :
    cutoffWindowRatio W A B K u k = (modeSumRatio W A B u k : ℂ) := by
  unfold cutoffWindowRatio modeSumRatio
  rw [cutoffWindowIntegral_eq_modes W hA hB hK u k, cutoffWindowIntegral_eq_modes W hA hB hK u 0,
    Complex.ofReal_div]
  simp [pow_add]

/-- For a nonempty window with a unique nonzero dominant mode, the sum-first
limit exists. For sufficiently large exteriors the cutoff denominator is eventually nonzero. -/
theorem cutoffWindowRatio_sum_first_unique (W : PlaquetteWeight) {A : ℕ} (hA : 1 ≤ A)
    (u : ℝ) (k j₀ : ℤ) (h₀ : modeCoeff W (u+j₀) ≠ 0)
    (hmax : ∀ j : ℤ, j ≠ j₀ → |modeCoeff W (u+j)| < |modeCoeff W (u+j₀)|) :
    (∀ᶠ B : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
      cutoffWindowIntegral W A B K u 0 ≠ 0 ∧
      cutoffWindowRatio W A B K u k = (modeSumRatio W A B u k : ℂ)) ∧
    Tendsto (fun B => (modeSumRatio W A B u k : ℂ)) atTop
      (𝓝 (((modeCoeff W (u+j₀+k) / modeCoeff W (u+j₀)) ^ A : ℝ) : ℂ)) := by
  obtain ⟨hd,h⟩ := modeSumRatio_tendsto_unique W A u k j₀ h₀ hmax
  refine ⟨?_, Complex.continuous_ofReal.continuousAt.tendsto.comp h⟩
  filter_upwards [hd, eventually_ge_atTop 2] with B hden hB
  filter_upwards [eventually_ge_atTop (A+B)] with K hK
  refine ⟨?_, cutoffWindowRatio_eq_modeSumRatio W hA hB hK u k⟩
  rw [cutoffWindowIntegral_eq_modes W hA hB hK]
  simpa [pow_add] using Complex.ofReal_ne_zero.mpr hden


/-- For a nonempty window with a unique nonzero dominant mode, summing sectors
first gives a nested limit. The inner limit in the cutoff is eventually constant. -/
theorem sumFirst_iterated_unique (W : PlaquetteWeight) {A : ℕ} (hA : 1 ≤ A)
    (u : ℝ) (k j₀ : ℤ) (h₀ : modeCoeff W (u+j₀) ≠ 0)
    (hmax : ∀ j : ℤ, j ≠ j₀ → |modeCoeff W (u+j)| < |modeCoeff W (u+j₀)|) :
    Tendsto (fun B => limUnder atTop (fun K => cutoffWindowRatio W A B K u k)) atTop
      (𝓝 (((modeCoeff W (u+j₀+k) / modeCoeff W (u+j₀)) ^ A : ℝ) : ℂ)) := by
  obtain ⟨he,h⟩ := cutoffWindowRatio_sum_first_unique W hA u k j₀ h₀ hmax
  refine h.congr' ?_
  filter_upwards [he] with B hB
  have ht : Tendsto (fun K => cutoffWindowRatio W A B K u k) atTop
      (𝓝 (modeSumRatio W A B u k : ℂ)) := tendsto_const_nhds.congr' (hB.mono fun K h => h.2.symm)
  exact ht.limUnder_eq.symm

lemma wilsonZero_modeCoeff {s : ℝ} (hs : s ≠ 0) :
    modeCoeff (wilsonWeight 0) s = Real.sin (s * Real.pi) / (s * Real.pi) := by
  unfold modeCoeff wilsonWeight
  simp only [zero_mul, Real.exp_zero, one_mul]
  rw [intervalIntegral.integral_comp_mul_left Real.cos hs, integral_cos, mul_neg,
    Real.sin_neg, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

/-- At zero Wilson coupling, angle `π/2` and a unit loop on one plaquette,
the sum-first and exterior-first limits are respectively `−1/5` and zero. -/
theorem wilsonZero_quarter_order_difference :
    Tendsto (fun B => limUnder atTop (fun K => cutoffWindowRatio (wilsonWeight 0) 1 B K (1/4) 1))
      atTop (𝓝 (-(1/5) : ℂ)) ∧
    Tendsto (fun K => limUnder atTop (fun B => cutoffWindowRatio (wilsonWeight 0) 1 B K (1/4) 1))
      atTop (𝓝 (0 : ℂ)) := by
  let W := wilsonWeight 0
  have hsin : 0 < Real.sin (Real.pi/4) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs : ∀ j : ℤ, (1/4 : ℝ) + j ≠ 0 := by
    intro j
    rcases le_or_gt 0 j with hj|hj
    · positivity
    · have h : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      linarith
  have c (j : ℤ) : modeCoeff W ((1/4:ℝ)+j) =
      (-1:ℝ)^j * Real.sin (Real.pi/4) / (((1/4:ℝ)+j)*Real.pi) := by
    rw [wilsonZero_modeCoeff (hs j), show ((1/4:ℝ)+j)*Real.pi = Real.pi/4+j*Real.pi by ring,
      Real.sin_add_int_mul_pi]
  have h0 := c 0
  simp only [Int.cast_zero, add_zero, zpow_zero, one_mul] at h0
  have hc : 0 < modeCoeff W (1/4) := by rw [h0]; positivity
  have hgap (j : ℤ) (hj : j ≠ 0) : |modeCoeff W (1/4+j)| < |modeCoeff W (1/4+((0:ℤ):ℝ))| := by
    rw [c, abs_div, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_pos hsin, abs_mul, abs_of_pos Real.pi_pos]
    simp only [Int.cast_zero, add_zero]
    rw [abs_of_pos hc, h0]
    apply div_lt_div_of_pos_left hsin (by positivity)
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    rcases lt_or_gt_of_ne hj with hj|hj
    · have h : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      rw [abs_of_neg (by linarith : 1/4+(j:ℝ)<0)]; linarith
    · have h : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      rw [abs_of_pos (by linarith : 0<1/4+(j:ℝ))]; linarith
  have h1 := sumFirst_iterated_unique W (A := 1) (by decide) (1/4) 1 0 (by simpa using hc.ne') hgap
  have he : modeCoeff W (1/4+(1:ℝ)) / modeCoeff W (1/4) = -(1/5) := by
    have h := c 1
    simp only [Int.cast_one, zpow_one, neg_one_mul] at h
    rw [h, h0]
    field_simp [hsin.ne', Real.pi_ne_zero]
    ring
  have hD (K : ℕ) : dirichletKernel K (2*Real.pi*(1/4)) ≠ 0 := by
    rw [show 2*Real.pi*(1/4) = Real.pi/2 by ring]
    exact (LeanHEP.Topics.StrongCP.Extensions.T001_165.window_order_of_limits_noncommute_pi_div_two
      (P1:=1) (β:=1) (by decide) (by norm_num)).1 K
  have hv := cutoffWindowRatio_iterated W 1 (by decide) (1/4) 1 (.of_forall hD)
  have hc1 : modeCoeff W 1 = 0 := by rw [wilsonZero_modeCoeff one_ne_zero]; simp
  constructor
  · simpa only [Int.cast_zero, Int.cast_one, add_zero, pow_one, he, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] using h1
  · simpa [hc1] using hv

section

open Real MeasureTheory Set
open LeanHEP.Topics.StrongCP.Extensions.T001_164

def cosinePrimitive (s x : ℝ) : ℝ := if s = 0 then x else Real.sin (s * x) / s

lemma cosinePrimitive_zero (s : ℝ) : cosinePrimitive s 0 = 0 := by
  simp [cosinePrimitive]

lemma cosinePrimitive_deriv (s x : ℝ) :
    HasDerivAt (cosinePrimitive s) (Real.cos (s * x)) x := by
  by_cases hs : s = 0
  · subst s
    rw [show cosinePrimitive 0 = id from funext (fun t => by simp [cosinePrimitive])]
    simpa using hasDerivAt_id x
  · have h := ((((hasDerivAt_id x).const_mul s).sin).div_const s)
    rw [show cosinePrimitive s = (fun t => Real.sin (s*t)/s) from funext (fun t => by simp [cosinePrimitive, hs])]
    simpa [hs] using h

lemma cosinePrimitive_continuous (s : ℝ) : Continuous (cosinePrimitive s) :=
  continuous_iff_continuousAt.mpr fun x => (cosinePrimitive_deriv s x).continuousAt

lemma integral_cos_eq_cosinePrimitive (s x : ℝ) :
    (∫ t in 0..x, Real.cos (s*t)) = cosinePrimitive s x := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun t _ => cosinePrimitive_deriv s t) ((by fun_prop : Continuous (fun t => Real.cos (s*t))).intervalIntegrable _ _)
  simpa only [cosinePrimitive_zero, sub_zero] using H

/-- On subintervals of positive radius `0 < x ≤ π`, for `0 ≤ s ≤ 1/2` and
`s < r`, the cosine primitive at `s` dominates the absolute primitive at `r`. -/
theorem abs_cosinePrimitive_lt {s r x : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hr : s < r) (hx : 0 < x) (hx' : x ≤ Real.pi) :
    |cosinePrimitive r x| < cosinePrimitive s x := by
  have hr' : 0 < r := hs.trans_lt hr
  by_cases h : r*x ≤ Real.pi
  · have hnon : 0 ≤ cosinePrimitive r x := by
      simp only [cosinePrimitive, hr'.ne', ↓reduceIte]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) h) hr'.le
    rw [abs_of_nonneg hnon, ← integral_cos_eq_cosinePrimitive, ← integral_cos_eq_cosinePrimitive]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx
      (by fun_prop) (by fun_prop)
    · intro t ht
      exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hs ht.1.le)
        ((mul_le_mul_of_nonneg_left ht.2 hr'.le).trans h)
        (mul_le_mul_of_nonneg_right hr.le ht.1.le)
    · exact ⟨x, ⟨hx.le, le_rfl⟩,
        Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hs hx.le) h (mul_lt_mul_of_pos_right hr hx)⟩
  · have hu : |cosinePrimitive r x| ≤ 1/r := by
      simp only [cosinePrimitive, hr'.ne', ↓reduceIte, abs_div, abs_of_pos hr']
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) hr'.le
    have hh : 1/r < 2/Real.pi*x := by
      rw [div_lt_iff₀ hr']
      field_simp [Real.pi_pos.ne']
      nlinarith [lt_of_not_ge h, Real.pi_pos]
    apply lt_of_le_of_lt hu
    apply lt_of_lt_of_le hh
    by_cases hz : s = 0
    · subst s
      simp only [cosinePrimitive, ↓reduceIte]
      exact mul_le_of_le_one_left hx.le ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
    · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hz)
      simp only [cosinePrimitive, hz, ↓reduceIte]
      rw [le_div_iff₀ hsp]
      have hspx : s*x ≤ Real.pi/2 := by
        calc s*x ≤ (1/2)*x := mul_le_mul_of_nonneg_right hs' hx.le
          _ ≤ Real.pi/2 := by linarith
      calc 2/Real.pi*x*s = 2/Real.pi*(s*x) := by ring
        _ ≤ Real.sin (s*x) := Real.mul_le_sin (by positivity) hspx

def wilsonSlopeWeight (β x : ℝ) := β * Real.sin x * (wilsonWeight β).w x

lemma wilsonSlopeWeight_continuous (β : ℝ) : Continuous (wilsonSlopeWeight β) := by
  unfold wilsonSlopeWeight
  exact (continuous_const.mul Real.continuous_sin).mul (wilsonWeight β).cont

lemma wilsonWeight_deriv (β x : ℝ) :
    HasDerivAt (wilsonWeight β).w (-wilsonSlopeWeight β x) x := by
  have h := (((Real.hasDerivAt_cos x).const_mul β).exp)
  convert h using 1 <;> dsimp [wilsonWeight, wilsonSlopeWeight]; ring

lemma wilson_modeCoeff_by_parts (β s : ℝ) :
    modeCoeff (wilsonWeight β) s = (1/Real.pi) *
      ((wilsonWeight β).w Real.pi * cosinePrimitive s Real.pi +
        ∫ x in 0..Real.pi, wilsonSlopeWeight β x * cosinePrimitive s x) := by
  let f := fun t => (wilsonWeight β).w t * Real.cos (s*t)
  have hc : Continuous f := (wilsonWeight β).cont.mul (by fun_prop)
  have hneg : (∫ x in -Real.pi..0, f x) = ∫ x in 0..Real.pi, f x := by
    have h := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := Real.pi)
    simpa [f, (wilsonWeight β).even] using h.symm
  have hfull : (∫ x in -Real.pi..Real.pi, f x) = 2 * ∫ x in 0..Real.pi, f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
      (hc.intervalIntegrable 0 _), hneg]
    ring
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := Real.pi)
    (fun x _ => wilsonWeight_deriv β x) (fun x _ => cosinePrimitive_deriv s x)
    ((wilsonSlopeWeight_continuous β).neg.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x => Real.cos (s*x))).intervalIntegrable _ _)
  simp only [cosinePrimitive_zero, mul_zero, sub_zero, neg_mul, intervalIntegral.integral_neg,
    sub_neg_eq_add] at hparts
  change (1 / (2 * Real.pi)) * (∫ x in -Real.pi..Real.pi, f x) = _
  rw [hfull, show (∫ x in 0..Real.pi, f x) = _ from hparts]
  ring

/-- For nonnegative Wilson coupling the mode at distance at most one half from zero
strictly dominates every more distant frequency in absolute value. -/
theorem wilson_modeCoeff_strict_dominance {β s r : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (hs' : s ≤ 1/2) (hr : s < r) :
    |modeCoeff (wilsonWeight β) r| < modeCoeff (wilsonWeight β) s := by
  let v := wilsonSlopeWeight β
  have hv : Continuous v := wilsonSlopeWeight_continuous β
  have hvpos (x : ℝ) (hx : x ∈ Icc 0 Real.pi) : 0 ≤ v x :=
    mul_nonneg (mul_nonneg hβ (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)) ((wilsonWeight β).pos x).le
  have hi : |∫ x in 0..Real.pi, v x * cosinePrimitive r x| ≤
      ∫ x in 0..Real.pi, v x * cosinePrimitive s x := by
    apply (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans
    apply intervalIntegral.integral_mono_on Real.pi_pos.le
      ((hv.mul (cosinePrimitive_continuous r)).abs.intervalIntegrable _ _)
      ((hv.mul (cosinePrimitive_continuous s)).intervalIntegrable _ _)
    intro x hx
    change |v x * cosinePrimitive r x| ≤ v x * cosinePrimitive s x
    rw [abs_mul, abs_of_nonneg (hvpos x hx)]
    apply mul_le_mul_of_nonneg_left _ (hvpos x hx)
    rcases hx.1.eq_or_lt with he | hp
    · subst x; simp [cosinePrimitive_zero]
    · exact (abs_cosinePrimitive_lt hs hs' hr hp hx.2).le
  have hbd := mul_lt_mul_of_pos_left (abs_cosinePrimitive_lt hs hs' hr Real.pi_pos le_rfl)
    ((wilsonWeight β).pos Real.pi)
  rw [wilson_modeCoeff_by_parts, wilson_modeCoeff_by_parts, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_of_pos ((wilsonWeight β).pos _)]
  exact add_lt_add_of_lt_of_le hbd hi


theorem modeCoeff_abs_argument (W : PlaquetteWeight) (s : ℝ) :
    modeCoeff W |s| = modeCoeff W s := by
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, modeCoeff_even]

/-- For nonnegative Wilson coupling the mode at every offset of absolute value
at most one half is positive. -/
theorem wilson_modeCoeff_nearest_pos {β s : ℝ} (hβ : 0 ≤ β) (hs : |s| ≤ 1/2) :
    0 < modeCoeff (wilsonWeight β) s := by
  rw [← modeCoeff_abs_argument (wilsonWeight β) s]
  exact (abs_nonneg _).trans_lt (wilson_modeCoeff_strict_dominance (r := 1) hβ (abs_nonneg _) hs (by linarith))

theorem wilson_modeCoeff_farther {β s r : ℝ} (hβ : 0 ≤ β) (hs : |s| ≤ 1/2)
    (hr : |s| < |r|) :
    |modeCoeff (wilsonWeight β) r| < modeCoeff (wilsonWeight β) s := by
  simpa only [modeCoeff_abs_argument] using wilson_modeCoeff_strict_dominance hβ (abs_nonneg _) hs hr

/-- For nonnegative Wilson coupling, all other integer translates are strictly
subdominant on the open centered branch. -/
theorem wilson_unique_shifted_mode {β u : ℝ} (hβ : 0 ≤ β) (n : ℤ)
    (hu : |u + n| < 1/2) :
    0 < modeCoeff (wilsonWeight β) (u + n) ∧
    ∀ j : ℤ, j ≠ n → |modeCoeff (wilsonWeight β) (u+j)| < modeCoeff (wilsonWeight β) (u+n) := by
  refine ⟨wilson_modeCoeff_nearest_pos hβ hu.le, fun j hj => wilson_modeCoeff_farther hβ hu.le ?_⟩
  have H := abs_lt.mp hu
  rcases lt_or_gt_of_ne hj with h | h
  · have h' : (j : ℝ) + 1 ≤ n := by exact_mod_cast (show j+1 ≤ n by omega)
    rw [abs_of_neg (by linarith : u + (j : ℝ) < 0)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have h' : (n : ℝ) + 1 ≤ j := by exact_mod_cast (show n+1 ≤ j by omega)
    rw [abs_of_pos (by linarith : 0 < u + (j : ℝ))]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- At nonnegative Wilson coupling and half-integer twist, the two nearest modes
have equal positive coefficients and dominate all other modes in absolute value. -/
theorem wilson_two_shifted_modes {β u : ℝ} (hβ : 0 ≤ β) (n : ℤ) (hu : u + n = 1/2) :
    0 < modeCoeff (wilsonWeight β) (u + n) ∧
    modeCoeff (wilsonWeight β) (u + ((n-1 : ℤ) : ℝ)) = modeCoeff (wilsonWeight β) (u + n) ∧
    ∀ j : ℤ, j ≠ n → j ≠ n-1 →
      |modeCoeff (wilsonWeight β) (u+j)| < modeCoeff (wilsonWeight β) (u+n) := by
  have hu' : |u + (n : ℝ)| ≤ 1/2 := by rw [hu]; norm_num
  refine ⟨wilson_modeCoeff_nearest_pos hβ hu', ?_, fun j h₁ h₂ => wilson_modeCoeff_farther hβ hu' ?_⟩
  · rw [show u + ((n-1 : ℤ) : ℝ) = -(u + (n : ℝ)) by push_cast; linarith, modeCoeff_even]
  · rw [hu, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    rcases lt_or_gt_of_ne h₁ with h | h
    · have h' : (j : ℝ) + 2 ≤ n := by exact_mod_cast (show j+2 ≤ n by omega)
      exact lt_of_lt_of_le (by linarith) (neg_le_abs (u + (j : ℝ)))
    · have h' : (n : ℝ) + 1 ≤ j := by exact_mod_cast (show n+1 ≤ j by omega)
      exact lt_of_lt_of_le (by linarith) (le_abs_self (u + (j : ℝ)))

/-- The integer label whose residual twist belongs to `(-1/2,1/2]`. -/
def centeredWilsonIndex (u : ℝ) : ℤ := ⌊1/2 - u⌋

theorem centeredWilsonIndex_branch (u : ℝ) :
    |u + (centeredWilsonIndex u : ℝ)| < 1/2 ∨ u + (centeredWilsonIndex u : ℝ) = 1/2 := by
  let n := centeredWilsonIndex u
  have hlo : (n : ℝ) ≤ 1/2 - u := Int.floor_le _
  have hhi : 1/2 - u < (n : ℝ) + 1 := Int.lt_floor_add_one _
  change |u + (n : ℝ)| < 1/2 ∨ u + (n : ℝ) = 1/2
  rcases lt_or_eq_of_le (show u + (n : ℝ) ≤ 1/2 by linarith) with h | h
  · exact Or.inl (abs_lt.mpr ⟨by linarith, h⟩)
  · exact Or.inr h


open Filter Topology

/-- At nonnegative Wilson coupling and strictly centered residual twist, the
sum-first mode ratio tends to the area power at its nearest mode. -/
theorem wilson_modeSumRatio_tendsto_unique (A : ℕ) {β u : ℝ} (hβ : 0 ≤ β) (n k : ℤ)
    (hu : |u + n| < 1/2) :
    (∀ᶠ B : ℕ in atTop, (∑' j : ℤ, modeCoeff (wilsonWeight β) (u+j) ^ (A+B)) ≠ 0) ∧
    Tendsto (fun B => modeSumRatio (wilsonWeight β) A B u k) atTop
      (𝓝 ((modeCoeff (wilsonWeight β) (u+n+k) / modeCoeff (wilsonWeight β) (u+n)) ^ A)) := by
  obtain ⟨hp, hmax⟩ := wilson_unique_shifted_mode hβ n hu
  exact modeSumRatio_tendsto_unique (wilsonWeight β) A u k n hp.ne'
    (fun j hj => by rw [abs_of_pos hp]; exact hmax j hj)

lemma eventually_of_both_parities {P : ℕ → Prop}
    (h₀ : ∀ᶠ n : ℕ in atTop, P (2*n+0)) (h₁ : ∀ᶠ n : ℕ in atTop, P (2*n+1)) :
    ∀ᶠ n : ℕ in atTop, P n := by
  obtain ⟨b₀,h₀⟩ := eventually_atTop.mp h₀
  obtain ⟨b₁,h₁⟩ := eventually_atTop.mp h₁
  refine eventually_atTop.mpr ⟨2*(b₀+b₁)+2, fun m hm => ?_⟩
  by_cases h : m%2 = 0
  · simpa only [show 2*(m/2)+0 = m by omega] using h₀ (m/2) (by omega)
  · simpa only [show 2*(m/2)+1 = m by omega] using h₁ (m/2) (by omega)

/-- At nonnegative Wilson coupling, the two equal positive half-integer leaders
give the same sum-first mode ratio on both parities with eventually nonzero denominator. -/
theorem wilson_modeSumRatio_tendsto_half (A : ℕ) {β u : ℝ} (hβ : 0 ≤ β) (n k : ℤ)
    (hu : u + n = 1/2) :
    (∀ᶠ B : ℕ in atTop, (∑' j : ℤ, modeCoeff (wilsonWeight β) (u+j) ^ (A+B)) ≠ 0) ∧
    Tendsto (fun B => modeSumRatio (wilsonWeight β) A B u k) atTop
      (𝓝 ((modeCoeff (wilsonWeight β) (1/2 + k) ^ A +
        modeCoeff (wilsonWeight β) (-(1/2) + k) ^ A) /
        (2 * modeCoeff (wilsonWeight β) (1/2) ^ A))) := by
  let c := modeCoeff (wilsonWeight β)
  let r := c (1/2)
  let S : Finset ℤ := {n, n-1}
  obtain ⟨hp₀, htwo, hsmall⟩ := wilson_two_shifted_modes hβ n hu
  have hr : 0 < r := by simpa only [hu] using hp₀
  have hc₀ : c (u+n) = r := by rw [hu]
  have hc₁ : c (u + ((n-1 : ℤ) : ℝ)) = r := htwo.trans hc₀
  have hn : n ∉ ({n-1} : Finset ℤ) := by simp only [Finset.mem_singleton]; omega
  have hsum (d : ℤ → ℝ) (p : ℕ) : (∑ j ∈ S, d j * (c (u+j)/r)^p) = d n + d (n-1) := by
    rw [Finset.sum_insert hn, Finset.sum_singleton, hc₀, hc₁, div_self hr.ne', one_pow, mul_one, mul_one]
  have hon (j : ℤ) (hj : j ∈ S) : |c (u+j)| = r := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [hc₀, abs_of_pos hr]
    · rw [hc₁, abs_of_pos hr]
  have hoff (j : ℤ) (hj : j ∉ S) : |c (u+j)| < r := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact (hsmall j hj.1 hj.2).trans_eq hc₀
  have hden (p : ℕ) : (∑ j ∈ S, c (u+j)^A * (c (u+j)/r)^p) = 2*r^A := by
    rw [hsum (fun j => c (u+j)^A), hc₀, hc₁, two_mul]
  have hnum (p : ℕ) : (∑ j ∈ S, c (u+j+k)^A * (c (u+j)/r)^p) =
      c (1/2+k)^A + c (-(1/2)+k)^A := by
    rw [hsum (fun j => c (u+j+k)^A), hu,
      show u + ((n-1 : ℤ) : ℝ) = -(1/2) by push_cast; linarith]
  have H (p : ℕ) := modeSumRatio_tendsto_parity (wilsonWeight β) A p u k S r hr hon hoff
    (by change (∑ j ∈ S, c (u+j)^A * (c (u+j)/r)^p) ≠ 0; rw [hden]; positivity)
  have ht (p : ℕ) : Tendsto (fun n : ℕ => modeSumRatio (wilsonWeight β) A (2*n+p) u k) atTop
      (𝓝 ((c (1/2+k)^A + c (-(1/2)+k)^A) / (2*r^A))) := by
    rw [← hnum p, ← hden p]
    exact (H p).2
  refine ⟨eventually_of_both_parities (H 0).1 (H 1).1, ?_⟩
  intro U hU
  apply eventually_of_both_parities (P := fun B => modeSumRatio (wilsonWeight β) A B u k ∈ U)
  · exact (ht 0) hU
  · exact (ht 1) hU

end

/-! ## Gaussian convolution -/

/-- Ratio of the integer convolution to the joined shifted-Gaussian sector weight. -/
def gaussianRatio (P Q : ℕ) (β : ℝ) (k : ℤ) : ℝ :=
  (∑' j : ℤ, gVillainPer P β j * gVillainPer Q β (k - j)) / gVillainPer (P + Q) β k

/-- At positive coupling and positive areas the Gaussian convolution is summable
and both the joined weight and ratio are strictly positive at every integer charge. -/
theorem gaussianRatio_well_defined {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {β : ℝ} (hβ : 0 < β)
    (k : ℤ) :
    Summable (fun j : ℤ => gVillainPer P β j * gVillainPer Q β (k-j)) ∧
    0 < gVillainPer (P+Q) β k ∧ 0 < gaussianRatio P Q β k := by
  have hn := gVillainPer_pos (by omega : 1 ≤ P+Q) hβ k
  have hs : Summable (fun j : ℤ => gVillainPer P β j * gVillainPer Q β (k-j)) := by
    refine Summable.of_nonneg_of_le (fun j => (mul_pos (gVillainPer_pos hP hβ j)
      (gVillainPer_pos hQ hβ (k-j))).le) (fun j => ?_)
      ((summable_gVillainPer hP hβ).mul_right (gVillainPer Q β 0))
    apply mul_le_mul_of_nonneg_left _ (gVillainPer_pos hP hβ j).le
    apply (div_le_one (gVillainPer_pos hQ hβ 0)).mp
    rw [gVillainPer_ratio_eq_gaussian hQ hβ]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  exact ⟨hs,hn,div_pos (hs.tsum_pos (fun j => (mul_pos (gVillainPer_pos hP hβ j)
    (gVillainPer_pos hQ hβ (k-j))).le) 0 (mul_pos (gVillainPer_pos hP hβ 0)
    (gVillainPer_pos hQ hβ (k-0)))) hn⟩

/-- Periodic Gaussian sum with precision `π d`. For `d > 0` the real-line
Gaussian in this definition has unit mass. -/
def thetaDensity (d x : ℝ) : ℝ :=
  Real.sqrt d * ∑' j : ℤ, Real.exp (-Real.pi * d * ((j : ℝ) - x) ^ 2)

section
set_option maxHeartbeats 1500000

def fourierTerm (d x : ℝ) (j : ℤ) : ℝ :=
  Real.exp (-(Real.pi/d) * (j : ℝ)^2) * Real.cos (2 * Real.pi * x * j)

lemma fourierTerm_bound (d x : ℝ) (j : ℤ) :
    ‖fourierTerm d x j‖ ≤ Real.exp (-(Real.pi/d) * (j : ℝ)^2) := by
  rw [fourierTerm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

lemma fourierTerm_summable {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Summable (fourierTerm d x) :=
  Summable.of_norm_bounded (summable_exp_neg_mul_int_sq (div_pos Real.pi_pos hd))
    (fourierTerm_bound d x)

/-- At positive width, Poisson summation gives the Fourier expansion with real cosine phases. -/
theorem thetaDensity_fourier {d : ℝ} (hd : 0 < d) (x : ℝ) :
    thetaDensity d x = ∑' j : ℤ,
      Real.exp (-(Real.pi/d) * (j : ℝ)^2) * Real.cos (2 * Real.pi * x * j) := by
  let a := d⁻¹
  have ha : 0 < a := inv_pos.mpr hd
  have hp := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha)
    (Complex.I * (x : ℂ))
  let z (j : ℤ) : ℂ := Complex.exp (((-(Real.pi/d) * (j : ℝ)^2 : ℝ) : ℂ) +
    ((2 * Real.pi * x * j : ℝ) : ℂ) * Complex.I)
  have hleft (j : ℤ) :
      Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (j : ℂ)^2 +
        2 * (Real.pi : ℂ) * (Complex.I * (x : ℂ)) * (j : ℂ)) = z j := by
    unfold z a
    congr 1
    push_cast
    ring
  have hright (j : ℤ) :
      Complex.exp (-(Real.pi : ℂ) / (a : ℂ) *
        ((j : ℂ) + Complex.I * (Complex.I * (x : ℂ)))^2) =
        ((Real.exp (-Real.pi*d*((j : ℝ)-x)^2) : ℝ) : ℂ) := by
    rw [← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul, Complex.ofReal_exp]
    congr 1
    dsimp only [a]
    push_cast
    simp [div_eq_mul_inv, sub_eq_add_neg]
  have hscale : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt d : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow ha.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
    simp
  simp_rw [hleft, hright] at hp
  rw [hscale, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at hp
  have hsz : Summable z := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq (div_pos Real.pi_pos hd)) ?_
    intro j
    change ‖Complex.exp _‖ ≤ _
    rw [Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
  have hreal := congrArg Complex.re hp.symm
  rw [Complex.re_tsum hsz] at hreal
  simpa only [thetaDensity, z, Complex.exp_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
    neg_zero, add_zero, zero_add] using hreal

/-- At positive width the nonzero Fourier modes obey a geometric bound uniformly in the shift. -/
theorem thetaDensity_bound {d : ℝ} (hd : 0 < d) (x : ℝ) :
    |thetaDensity d x - 1| ≤ 2 * Real.exp (-Real.pi/d) / (1 - Real.exp (-Real.pi/d)) := by
  let r := Real.exp (-(Real.pi/d))
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos Real.pi_pos hd))
  let t (n : ℕ) := fourierTerm d x ((n+1 : ℕ) : ℤ)
  have heven (n : ℕ) : fourierTerm d x (-((n+1 : ℕ) : ℤ)) = t n := by
    simp only [fourierTerm, t, Int.cast_neg, neg_sq, mul_neg, Real.cos_neg]
  have hsplit := tsum_int_split (fourierTerm_summable hd x)
  simp_rw [heven] at hsplit
  have hfour : thetaDensity d x = 1 + (∑' n : ℕ, t n) + ∑' n : ℕ, t n := by
    rw [thetaDensity_fourier hd]
    change (∑' j : ℤ, fourierTerm d x j) = _
    have hz : fourierTerm d x 0 = 1 := by simp [fourierTerm]
    rw [hz] at hsplit
    exact hsplit
  have hgeom := (summable_geometric_of_lt_one hr.le hr1).mul_left r
  have hbound (n : ℕ) : ‖t n‖ ≤ r * r^n := by
    refine (fourierTerm_bound _ _ _).trans ?_
    change Real.exp (-(Real.pi/d) * (((n+1 : ℕ) : ℤ) : ℝ)^2) ≤ r * r^n
    rw [← pow_succ']
    change _ ≤ (Real.exp (-(Real.pi/d)))^(n+1)
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1)^2 := by nlinarith [sq_nonneg (n : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left hsq (div_pos Real.pi_pos hd).le]
  have hs := Summable.of_norm_bounded hgeom hbound
  have htail : |∑' n : ℕ, t n| ≤ r / (1-r) := by
    calc |∑' n : ℕ, t n| ≤ ∑' n : ℕ, ‖t n‖ := norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' n : ℕ, r*r^n := hs.norm.tsum_le_tsum hbound hgeom
      _ = r/(1-r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr.le hr1, div_eq_mul_inv]
  rw [hfour, show 1 + (∑' n : ℕ, t n) + (∑' n : ℕ, t n) - 1 =
    2 * (∑' n : ℕ, t n) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), neg_div]
  change 2 * |∑' n : ℕ, t n| ≤ 2*r/(1-r)
  linarith [show 2*r/(1-r)=2*(r/(1-r)) by ring]

/-- At positive width the theta sum at zero shift strictly exceeds one. -/
theorem one_lt_thetaDensity_zero {d : ℝ} (hd : 0 < d) : 1 < thetaDensity d 0 := by
  rw [thetaDensity_fourier hd]
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
  have h := (summable_exp_neg_mul_int_sq (div_pos Real.pi_pos hd)).sum_le_tsum
    ({0, 1} : Finset ℤ) (fun n _ => (Real.exp_pos _).le)
  simp only [Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, Int.cast_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    mul_zero, Real.exp_zero, Int.cast_one, one_pow, mul_one] at h
  linarith [Real.exp_pos (-(Real.pi/d))]

/-- At positive width an integer shift relabels the Gaussian terms. -/
theorem thetaDensity_int {d : ℝ} (_hd : 0 < d) (j : ℤ) :
    thetaDensity d (j : ℝ) = thetaDensity d 0 := by
  unfold thetaDensity
  simp only [sub_zero]
  apply congrArg (Real.sqrt d * ·)
  have he := (Equiv.subRight j).tsum_eq (fun n : ℤ => Real.exp (-Real.pi*d*(n : ℝ)^2))
  simpa only [Equiv.subRight_apply, Int.cast_sub] using he

/-- Joint continuity in the width and shift at every positive width. -/
theorem continuousAt_thetaDensity {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => thetaDensity p.1 p.2) (d,x) := by
  let s : Set (ℝ × ℝ) := Prod.fst ⁻¹' Set.Ioo 0 (d+1)
  have hopen : IsOpen s := isOpen_Ioo.preimage continuous_fst
  have hmem : (d,x) ∈ s := ⟨hd, by linarith⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => ∑' j : ℤ, fourierTerm p.1 p.2 j) s := by
    refine continuousOn_tsum (fun j => ?_)
      (summable_exp_neg_mul_int_sq (div_pos Real.pi_pos (by linarith : 0 < d+1))) ?_
    · intro p hp
      have hp0 : 0 < p.1 := hp.1
      unfold fourierTerm
      fun_prop (disch := positivity)
    · intro j p hp
      have hpos : 0 < p.1 := hp.1
      have hle : p.1 ≤ d+1 := hp.2.le
      refine (fourierTerm_bound _ _ _).trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg (div_le_div_of_nonneg_left Real.pi_pos.le hpos hle)) (sq_nonneg _)
  have htheta : ContinuousOn (fun p : ℝ × ℝ => thetaDensity p.1 p.2) s :=
    hcont.congr (fun p hp => thetaDensity_fourier hp.1 _)
  exact (htheta (d,x) hmem).continuousAt (hopen.mem_nhds hmem)

end

/-- The precision of the Gaussian remaining after fixing the joined charge. -/
def precision (P Q : ℕ) (β : ℝ) : ℝ :=
  2 * Real.pi * β * (1 / (P : ℝ) + 1 / (Q : ℝ))

theorem precision_pos {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {β : ℝ} (hβ : 0 < β) :
    0 < precision P Q β := by
  unfold precision
  positivity

theorem prefactor_ratio {s t b : ℝ} (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) :
    (b ^ (-((s - 1) / 2)) / Real.sqrt s) * (b ^ (-((t - 1) / 2)) / Real.sqrt t) /
      (b ^ (-((s + t - 1) / 2)) / Real.sqrt (s + t)) =
      Real.sqrt (b * (1 / s + 1 / t)) := by
  have hpow : b ^ (-((s - 1) / 2)) * b ^ (-((t - 1) / 2)) /
      b ^ (-((s + t - 1) / 2)) = Real.sqrt b := by
    rw [← Real.rpow_add hb, ← Real.rpow_sub hb, Real.sqrt_eq_rpow]
    congr 1
    ring
  have heq : b * (1 / s + 1 / t) = b * (s + t) / (s * t) := by
    field_simp
    ring
  rw [heq, Real.sqrt_div (by positivity), Real.sqrt_mul hb.le, Real.sqrt_mul hs.le, ← hpow]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- For positive areas and coupling, completing the square gives the fractional
offset `P k/(P+Q)`, which can be nonintegral. -/
theorem gaussianRatio_eq_theta {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {β : ℝ} (hβ : 0 < β)
    (k : ℤ) : gaussianRatio P Q β k =
      thetaDensity (precision P Q β) ((P : ℝ) * k / ((P : ℝ) + Q)) := by
  let s : ℝ := P
  let t : ℝ := Q
  let b := 2 * Real.pi * β
  have hs : 0 < s := by dsimp [s]; exact_mod_cast hP
  have ht : 0 < t := by dsimp [t]; exact_mod_cast hQ
  have hb : 0 < b := by dsimp [b]; positivity
  have hp := prefactor_ratio hs ht hb
  unfold gaussianRatio thetaDensity
  rw [← tsum_div_const, ← tsum_mul_left]
  apply tsum_congr
  intro j
  unfold gVillainPer precision
  push_cast
  let A (v : ℝ) := b ^ (-((v - 1) / 2)) / Real.sqrt v
  change (A s * _ * (A t * _) / (A (s + t) * _)) = _
  rw [show ∀ (u v w : ℝ), A s * u * (A t * v) / (A (s+t) * w) =
        (A s * A t / A (s+t)) * (u * v / w) by intros; ring]
  change A s * A t / A (s+t) = _ at hp
  rw [hp, ← Real.exp_add, ← Real.exp_sub]
  congr 2
  change -(2 * Real.pi ^ 2 * β / s) * (j : ℝ) ^ 2 +
      -(2 * Real.pi ^ 2 * β / t) * ((k : ℝ) - j) ^ 2 -
      -(2 * Real.pi ^ 2 * β / (s+t)) * (k : ℝ)^2 =
      -Real.pi * (2 * Real.pi * β * (1 / s + 1 / t)) * ((j : ℝ) - s*k/(s+t))^2
  field_simp [hs.ne', ht.ne', (add_pos hs ht).ne']
  ring

/-- Exchanging the two regions simply relabels the summed charge. -/
theorem gaussianRatio_comm (P Q : ℕ) (β : ℝ) (k : ℤ) :
    gaussianRatio P Q β k = gaussianRatio Q P β k := by
  unfold gaussianRatio
  rw [Nat.add_comm P Q]
  apply congrArg (fun v : ℝ => v / gVillainPer (Q + P) β k)
  rw [← Equiv.tsum_eq (Equiv.subLeft k) (fun j : ℤ => gVillainPer Q β j * gVillainPer P β (k-j))]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  exact tsum_congr fun j => mul_comm _ _

/-- For positive areas and coupling the exponential error bound is uniform in
charge, including charge varying with the two volumes. -/
theorem gaussianRatio_error_bound {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {β : ℝ} (hβ : 0 < β)
    (k : ℤ) : |gaussianRatio P Q β k - 1| ≤
      2 * Real.exp (-Real.pi / precision P Q β) / (1 - Real.exp (-Real.pi / precision P Q β)) := by
  rw [gaussianRatio_eq_theta hP hQ hβ]
  exact thetaDensity_bound (precision_pos hP hQ hβ) _

/-- At positive coupling, two growing volumes give ratio one in the limit, even
for moving charge. -/
theorem gaussianRatio_tendsto_one {P Q : ℕ → ℕ} (hP : Tendsto P atTop atTop)
    (hQ : Tendsto Q atTop atTop) {β : ℝ} (hβ : 0 < β) (k : ℕ → ℤ) :
    Tendsto (fun n => gaussianRatio (P n) (Q n) β (k n)) atTop (𝓝 1) := by
  let d := fun n => precision (P n) (Q n) β
  have hP' : ∀ᶠ n in atTop, 0 < P n := hP (eventually_gt_atTop 0)
  have hQ' : ∀ᶠ n in atTop, 0 < Q n := hQ (eventually_gt_atTop 0)
  have hi : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d, precision] using ((hi.comp hP).add (hi.comp hQ)).const_mul (2 * Real.pi * β)
  have hdr : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hd, by
    filter_upwards [hP', hQ'] with n hp hq using precision_pos hp hq hβ⟩
  have he : Tendsto (fun n => Real.exp (-Real.pi / d n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_def] using!
      Real.tendsto_exp_atBot.comp ((tendsto_inv_nhdsGT_zero.comp hdr).const_mul_atTop_of_neg
        (neg_lt_zero.mpr Real.pi_pos))
  have hbound : Tendsto (fun n => 2 * Real.exp (-Real.pi / d n) / (1 - Real.exp (-Real.pi / d n)))
      atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_div, mul_zero] using! (he.const_mul 2).div (tendsto_const_nhds.sub he) (by norm_num : (1:ℝ)-0 ≠ 0)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hbound
  filter_upwards [hP', hQ'] with n hp hq
  simpa [Real.dist_eq, d] using gaussianRatio_error_bound hp hq hβ (k n)

/-- At positive coupling, fixed charge and fixed positive first volume, the limit
as the second volume grows is a periodized Gaussian at zero shift and exceeds one. -/
theorem gaussianRatio_fixed_left {P : ℕ} (hP : 0 < P) {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    Tendsto (fun Q => gaussianRatio P Q β k) atTop (𝓝 (thetaDensity (2 * Real.pi * β / P) 0)) ∧
      1 < thetaDensity (2 * Real.pi * β / P) 0 := by
  have hlim : 0 < 2 * Real.pi * β / (P : ℝ) := by positivity
  refine ⟨?_, one_lt_thetaDensity_zero hlim⟩
  have hi : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun Q => precision P Q β) atTop (𝓝 (2 * Real.pi * β / P)) := by
    simpa [precision, div_eq_mul_inv] using
      (hi.const_add (1 / (P : ℝ))).const_mul (2 * Real.pi * β)
  have hx : Tendsto (fun Q : ℕ => (P : ℝ) * k / (P + (Q : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop (P : ℝ) tendsto_natCast_atTop_atTop)
  have h := (continuousAt_thetaDensity hlim 0).tendsto.comp (hd.prodMk_nhds hx)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with Q hQ
  exact (gaussianRatio_eq_theta hP hQ hβ k).symm

/-- At positive coupling and fixed charge, keeping the second area positive and
fixed gives the same correction with the areas exchanged. -/
theorem gaussianRatio_fixed_right {Q : ℕ} (hQ : 0 < Q) {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    Tendsto (fun P => gaussianRatio P Q β k) atTop (𝓝 (thetaDensity (2 * Real.pi * β / Q) 0)) ∧
      1 < thetaDensity (2 * Real.pi * β / Q) 0 := by
  simpa only [gaussianRatio_comm _ Q] using gaussianRatio_fixed_left hQ hβ k

/-! ## Convolution of principal-angle sectors -/

/-- Ratio of the integer-sector convolution to the joined sector integral.
A normalized comparison requires a positive joined weight. -/
def sectorConvolutionRatio (W : PlaquetteWeight) (P₁ P₂ : ℕ) (q : ℤ) : ℝ :=
  (∑' j : ℤ, sectorIntegral W P₁ j * sectorIntegral W P₂ (q - j)) /
    sectorIntegral W (P₁ + P₂) q

/-- For positive even sizes the last positive charge of the joined region is
inaccessible as a sum of two charges in the separate regions. -/
theorem even_edge_convolution (W : PlaquetteWeight) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    let q : ℤ := (m : ℤ) + n - 1
    (∑' j : ℤ, sectorIntegral W (2*m) j * sectorIntegral W (2*n) (q-j)) = 0 ∧
    0 < sectorIntegral W (2*m+2*n) q ∧ sectorConvolutionRatio W (2*m) (2*n) q = 0 := by
  dsimp only
  have term (j : ℤ) : sectorIntegral W (2*m) j *
      sectorIntegral W (2*n) ((m : ℤ) + n - 1 - j) = 0 := by
    by_cases hj : (m : ℤ) ≤ j
    · have h := le_abs_self j
      rw [sectorIntegral_eq_zero_of_two_mul_abs_ge W (by omega) (by push_cast; omega), zero_mul]
    · have h := le_abs_self ((m : ℤ) + n - 1 - j)
      rw [sectorIntegral_eq_zero_of_two_mul_abs_ge W (P := 2*n) (by omega) (by push_cast; omega),
        mul_zero]
  have hsum : (∑' j : ℤ, sectorIntegral W (2*m) j *
      sectorIntegral W (2*n) ((m : ℤ) + n - 1 - j)) = 0 := by simp [term]
  have hpos : 0 < sectorIntegral W (2*m+2*n) ((m : ℤ) + n - 1) := by
    apply sectorIntegral_pos_of_two_mul_abs_lt W (by omega)
    rw [abs_of_nonneg (by omega)]
    push_cast
    omega
  exact ⟨hsum, hpos, by simp only [sectorConvolutionRatio, hsum, zero_div]⟩

open LeanHEP.Topics.StrongCP.Extensions.T001_184

def sizeFactor (m n : ℕ) : ℝ := Real.sqrt (1 + (m : ℝ) / n)

lemma sizeFactor_limit (m : ℕ) :
    Tendsto (sizeFactor m) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (m : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold sizeFactor
  simpa only [add_zero, Real.sqrt_one] using (h.const_add 1).sqrt

lemma sizeFactor_rate (m : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (sizeFactor m n - 1)) atTop (𝓝 ((m : ℝ) / 2)) := by
  have h := (sizeFactor_limit m).add_const 1
  have ht : Tendsto (fun n : ℕ => (m : ℝ) / (sizeFactor m n + 1)) atTop (𝓝 (m / (1 + 1 : ℝ))) :=
    tendsto_const_nhds.div h (by norm_num)
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + (m : ℝ) / n by positivity)
  have hc : 0 < sizeFactor m n + 1 := by unfold sizeFactor; positivity
  apply (div_eq_iff hc.ne').mpr
  change _ = _ * (Real.sqrt _ - 1) * (Real.sqrt _ + 1)
  linear_combination - (n : ℝ) * hsq + (div_mul_cancel₀ (m : ℝ) hnR.ne').symm

def localCorrection (W : PlaquetteWeight) (q : ℤ) : ℝ :=
  kurtosisW W / 8 - 2 * Real.pi ^ 2 / varW W * (q : ℝ) ^ 2

lemma scaled_shift_limits (W : PlaquetteWeight) (m : ℕ) (q : ℤ) :
    Tendsto (fun n : ℕ => scaledRho W (m+n) q) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (scaledRho W (m+n) q - 1)) atTop
      (𝓝 (localCorrection W q)) := by
  have hs : Tendsto (fun n : ℕ => m+n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat m
  have hsmall : Tendsto (fun n : ℕ => (m : ℝ) / (m+n : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (m+n : ℕ)) atTop (𝓝 1) := by
    have H := hsmall.const_sub 1
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Nat.cast_add]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    ring
  refine ⟨(tendsto_scaledRho W q).comp hs, ?_⟩
  have H := hratio.mul ((tendsto_mul_scaledRho_sub_one W q).comp hs)
  rw [one_mul] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n : ℝ) / (m+n : ℕ) * ((m+n : ℕ) * _) = _
  rw [← mul_assoc, div_mul_cancel₀]
  exact_mod_cast (show m+n ≠ 0 by omega)

lemma sector_quotient_scaled (W : PlaquetteWeight) (m n : ℕ) (hn : 0 < n) (k q : ℤ) :
    sectorIntegral W n k / sectorIntegral W (m+n) q =
      (sizeFactor m n * scaledRho W n k / scaledRho W (m+n) q) / (Z0 W)^m := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn : (0 : ℝ) < ((m+n : ℕ) : ℝ) := by exact_mod_cast (show 0 < m+n by omega)
  have hs : sizeFactor m n = Real.sqrt ((m+n : ℕ) : ℝ) / Real.sqrt n := by
    unfold sizeFactor
    rw [← Real.sqrt_div hmn.le]
    congr 1
    push_cast
    field_simp
    ring
  rw [hs, scaledRho, scaledRho, rho_int_eq_sectorIntegral W hn,
    rho_int_eq_sectorIntegral W (by omega), pow_add]
  have hZ := (Z0_pos W).ne'
  have hσ := (sigmaW_pos W).ne'
  have hr := (Real.sqrt_pos.mpr hnR).ne'
  have hr' := (Real.sqrt_pos.mpr hmn).ne'
  have hπ : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  by_cases hd : sectorIntegral W (m+n) q = 0
  · simp [hd]
  · field_simp

theorem sector_quotient_limits (W : PlaquetteWeight) (m : ℕ) (k q : ℤ) :
    Tendsto (fun n : ℕ => sectorIntegral W n k / sectorIntegral W (m+n) q) atTop
      (𝓝 (1 / (Z0 W)^m)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (sectorIntegral W n k / sectorIntegral W (m+n) q -
      1 / (Z0 W)^m)) atTop (𝓝 (((m : ℝ)/2 + localCorrection W k - localCorrection W q) /
        (Z0 W)^m)) := by
  obtain ⟨hd,hdr⟩ := scaled_shift_limits W m q
  have hN := tendsto_scaledRho W k
  have hNr := tendsto_mul_scaledRho_sub_one W k
  have hp := (sizeFactor_limit m).mul hN
  simp only [one_mul] at hp
  have hpr := ((sizeFactor_rate m).mul hN).add hNr
  simp only [mul_one] at hpr
  have hv := (hp.div hd one_ne_zero).div_const ((Z0 W)^m)
  simp only [div_one] at hv
  constructor
  · apply hv.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sector_quotient_scaled W m n hn k q).symm
  · have H := ((hpr.sub hdr).div hd one_ne_zero).div_const ((Z0 W)^m)
    simp only [div_one] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0, hd.eventually_ne one_ne_zero] with n hn hden
    rw [sector_quotient_scaled W m n hn k q]
    change (((n : ℝ) * (sizeFactor m n - 1) * scaledRho W n k + n * (scaledRho W n k - 1)
      - n * (scaledRho W (m+n) q - 1)) / scaledRho W (m+n) q) / _ = _
    field_simp [hden, (Z0_pos W).ne']
    ring

/-- The sum of the fixed region's sector weights in units of its open partition factor. -/
def fixedRegionFactor (W : PlaquetteWeight) (m : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc (-(m : ℤ)) m, sectorIntegral W m j) / (Z0 W)^m

/-- At fixed charge q and positive fixed size m, as n grows the convolution-to-joined ratio
tends to the fixed-region factor. The second limit gives its first-order correction. -/
theorem sectorConvolutionRatio_fixed_size (W : PlaquetteWeight) {m : ℕ} (hm : 1 ≤ m) (q : ℤ) :
    Tendsto (fun n => sectorConvolutionRatio W m n q) atTop (𝓝 (fixedRegionFactor W m)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (sectorConvolutionRatio W m n q - fixedRegionFactor W m))
      atTop (𝓝 ((∑ j ∈ Finset.Icc (-(m : ℤ)) m, sectorIntegral W m j *
        ((m : ℝ)/2 + 2 * Real.pi ^ 2 / varW W * (2 * q * (j : ℝ) - (j : ℝ)^2))) /
          (Z0 W)^m)) := by
  let S := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let v (n : ℕ) (j : ℤ) := sectorIntegral W n (q-j) / sectorIntegral W (m+n) q
  have heq (n : ℕ) : sectorConvolutionRatio W m n q =
      ∑ j ∈ S, sectorIntegral W m j * v n j := by
    unfold sectorConvolutionRatio
    rw [tsum_eq_sum (s := S), Finset.sum_div]
    · simp only [v, mul_div_assoc]
    · intro j hj
      have hh : (m : ℤ) ≤ 2 * |j| := by
        simp only [S, Finset.mem_Icc, not_and_or, not_le] at hj
        have h₁ := le_abs_self j
        have h₂ := neg_le_abs j
        omega
      simp only [sectorIntegral_eq_zero_of_two_mul_abs_ge W hm hh, zero_mul]
  have hL : fixedRegionFactor W m = ∑ j ∈ S, sectorIntegral W m j * (1 / (Z0 W)^m) := by
    simp only [fixedRegionFactor, S, Finset.sum_div, mul_one_div]
  constructor
  · rw [hL]
    simp only [heq]
    exact tendsto_finsetSum S fun j _ =>
      ((sector_quotient_limits W m (q-j) q).1).const_mul (sectorIntegral W m j)
  · have H := tendsto_finsetSum S (fun j _ =>
        ((sector_quotient_limits W m (q-j) q).2).const_mul (sectorIntegral W m j))
    convert H using 1
    · funext n
      simp only [heq, hL, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [v]
      ring
    · congr 1
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [localCorrection, Int.cast_sub]
      ring

/-- For fixed m,q the joined weight is eventually positive. -/
theorem joined_sector_eventually_pos (W : PlaquetteWeight) (m : ℕ) (q : ℤ) :
    ∀ᶠ n : ℕ in atTop, 0 < sectorIntegral W (m+n) q := by
  filter_upwards [eventually_gt_atTop (2 * q.natAbs)] with n hn
  apply sectorIntegral_pos_of_two_mul_abs_lt W (by omega)
  simp only [← Int.natCast_natAbs]
  omega

/-- At fixed positive m and fixed q the error is bounded by C/n for all sufficiently large n. -/
theorem sectorConvolutionRatio_fixed_size_bound (W : PlaquetteWeight) {m : ℕ}
    (hm : 1 ≤ m) (q : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |sectorConvolutionRatio W m n q - fixedRegionFactor W m| ≤ C / n := by
  obtain ⟨C, hC⟩ := ((sectorConvolutionRatio_fixed_size W hm q).2.abs).isBoundedUnder_le
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with n hn hnpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  change |(n : ℝ) * (sectorConvolutionRatio W m n q - fixedRegionFactor W m)| ≤ C at hn
  apply (le_div_iff₀ hnR).mpr
  rw [mul_comm]
  exact (by simpa only [abs_mul, abs_of_pos hnR] using hn : _ ≤ C).trans (le_max_left _ _)

/-- For a fixed region of one plaquette the leading factor is its weight at zero
divided by its angular mean. -/
theorem fixedRegionFactor_one (W : PlaquetteWeight) : fixedRegionFactor W 1 = W.w 0 / Z0 W := by
  simp [fixedRegionFactor, sectorIntegral]

/-- At positive Wilson coupling, the limiting one-plaquette factor strictly exceeds one,
at every fixed joined charge. -/
theorem wilson_one_fixed_region {β : ℝ} (hβ : 0 < β) (q : ℤ) :
    1 < Real.exp β / Z0 (wilsonWeight β) ∧
    Tendsto (fun n => sectorConvolutionRatio (wilsonWeight β) 1 n q) atTop
      (𝓝 (Real.exp β / Z0 (wilsonWeight β))) := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := -Real.pi) (b := Real.pi) (f := (wilsonWeight β).w) (g := fun _ => Real.exp β)
    (by linarith [Real.pi_pos]) (wilsonWeight β).cont.continuousOn continuousOn_const
    (fun x _ => Real.exp_le_exp.mpr (mul_le_of_le_one_right hβ.le (Real.cos_le_one x)))
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by
      simpa only [wilsonWeight, Real.cos_pi_div_two, mul_zero] using Real.exp_lt_exp.mpr hβ⟩
  have hm : Z0 (wilsonWeight β) < Real.exp β := by
    unfold Z0 modeCoeff
    simp only [zero_mul, Real.cos_zero, mul_one]
    rw [one_div, ← div_eq_inv_mul, div_lt_iff₀ (by positivity)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  refine ⟨(one_lt_div (Z0_pos _)).mpr hm, ?_⟩
  simpa only [fixedRegionFactor_one, wilsonWeight, Real.cos_zero, mul_one] using
    (sectorConvolutionRatio_fixed_size (wilsonWeight β) (m := 1) le_rfl q).1

section
open MeasureTheory Filter Set

def probSector (W : PlaquetteWeight) (m : ℕ) (j : ℤ) := sectorIntegral W m j / Z0 W ^ m
def aliases (W : PlaquetteWeight) (m : ℕ) (s : ℝ) :=
  ∑' j : ℤ, phiW W (j+s) ^ m
def osc (s : ℝ) (q : ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi * s * (q : ℝ) : ℝ) * Complex.I)
lemma osc_re (s : ℝ) (q : ℤ) : (osc s q).re = Real.cos (2*Real.pi*s*q) :=
  Complex.exp_ofReal_mul_I_re _
lemma osc_sub (s : ℝ) (q j : ℤ) : osc s (q-j) = osc s q * osc (-s) j := by
  unfold osc
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma sector_off_box (W : PlaquetteWeight) {m : ℕ} (hm : 1 ≤ m) {j : ℤ}
    (hj : j ∉ Finset.Icc (-(m : ℤ)) m) : sectorIntegral W m j = 0 := by
  apply sectorIntegral_eq_zero_of_two_mul_abs_ge W hm
  simp only [Finset.mem_Icc, not_and_or, not_le] at hj
  have := le_abs_self j
  have := neg_le_abs j
  omega

lemma probSector_fourier (W : PlaquetteWeight) {m : ℕ} (hm : 2 ≤ m) (q : ℤ) :
    probSector W m q = ∫ s : ℝ, phiW W s ^ m * Real.cos (2*Real.pi*s*q) := by
  unfold probSector
  rw [← rho_int_eq_sectorIntegral W (by omega), rho_eq_fourier_integral W hm, ← integral_div]
  apply integral_congr_ae
  filter_upwards with s
  simp only [phiW, div_pow]
  ring

lemma sector_char_sum (W : PlaquetteWeight) {m : ℕ} (hm : 2 ≤ m) (s : ℝ) :
    (∑ j ∈ Finset.Icc (-(m : ℤ)) m, osc (-s) j * (probSector W m j : ℂ)) =
      (aliases W m s : ℂ) := by
  let S := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have he := extFactor_eq_dual_tsum W hm (-(2*Real.pi*s)) 0
  have harg : -(2*Real.pi*s) / (2*Real.pi) = -s := by field_simp
  simp only [extFactor, zero_div, sub_zero, harg, sub_neg_eq_add, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one, rho_int_eq_sectorIntegral W (show 1 ≤ m by omega)] at he
  have hsum : (∑ j ∈ S, osc (-s) j * (sectorIntegral W m j : ℂ)) =
      ∑' j : ℤ, ((modeCoeff W (j+s) : ℂ))^m := by
    rw [← he, tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      unfold osc
      congr 1
      push_cast
      ring
    · intro j hj
      simp only [sector_off_box W (show 1 ≤ m by omega) hj, Complex.ofReal_zero, mul_zero]
  have hnorm : (∑ j ∈ S, osc (-s) j * (probSector W m j : ℂ)) =
      (∑ j ∈ S, osc (-s) j * (sectorIntegral W m j : ℂ)) / (Z0 W : ℂ)^m := by
    simp only [probSector, Complex.ofReal_div, Complex.ofReal_pow, Finset.sum_div, mul_div_assoc]
  rw [hnorm, hsum, ← tsum_div_const]
  unfold aliases phiW
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  push_cast
  rw [div_pow]

lemma cos_sum (W : PlaquetteWeight) {m : ℕ} (hm : 2 ≤ m) (q : ℤ) (s : ℝ) :
    (∑ j ∈ Finset.Icc (-(m : ℤ)) m, probSector W m j * Real.cos (2*Real.pi*s*(q-j : ℤ))) =
      Real.cos (2*Real.pi*s*q) * aliases W m s := by
  have h := congrArg Complex.re (congrArg (fun z : ℂ => osc s q * z) (sector_char_sum W hm s))
  simp only [Finset.mul_sum, ← mul_assoc, ← osc_sub, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, osc_re] at h
  simpa only [mul_comm] using h

lemma integrable_cos_term (W : PlaquetteWeight) {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    Integrable (fun s : ℝ => phiW W s ^ n * Real.cos (2*Real.pi*s*k)) := by
  have hp : Integrable (fun s : ℝ => phiW W s ^ n) := by
    simpa only [phiW, div_pow] using (integrable_modeCoeff_pow W hn).div_const (Z0 W ^ n)
  apply hp.norm.mono' (by exact ((phiW_continuous W).pow n |>.mul (by fun_prop)).aestronglyMeasurable)
  filter_upwards with s
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- For `m,n ≥ 2` the normalized integer convolution is a Fourier integral with
a periodized multiplier. -/
theorem convolution_alias_integral (W : PlaquetteWeight) {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (q : ℤ) :
    (∑' j : ℤ, probSector W m j * probSector W n (q-j)) =
      ∫ s : ℝ, phiW W s ^ n * Real.cos (2*Real.pi*s*q) * aliases W m s := by
  let S := Finset.Icc (-(m : ℤ)) (m : ℤ)
  rw [tsum_eq_sum (s := S)]
  · simp_rw [probSector_fourier W hn (q-_), ← integral_const_mul]
    rw [← integral_finsetSum S (fun j _ => (integrable_cos_term W hn (q-j)).const_mul _)]
    apply integral_congr_ae
    filter_upwards with s
    rw [mul_assoc (phiW W s ^ n) (Real.cos (2*Real.pi*s*q)) (aliases W m s), ← cos_sum W hm q s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro j hj
    simp [probSector, sector_off_box W (show 1 ≤ m by omega) hj]

lemma alias_gap (W : PlaquetteWeight) :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧ η < 1 ∧ (∀ s : ℝ, 1/2 ≤ |s| → |phiW W s| ≤ η) ∧
      ∀ (m : ℕ) (s : ℝ), 2 ≤ m →
        |aliases W m s - phiW W s ^ m| ≤ C ∧
        (|s| ≤ 1/2 → |aliases W m s - phiW W s ^ m| ≤ C * η^(m-2)) := by
  obtain ⟨η,hη,hη1,haway⟩ := exists_phiW_outer_bound W (δ := 1/2) (by norm_num)
  let A := ((1/(2*Real.pi)) * ∫ x in (-Real.pi)..Real.pi, W.w x ^ 2) / Z0 W ^ 2
  have hsquares (s : ℝ) : HasSum (fun j : ℤ => (phiW W (j+s))^2) A := by
    simpa only [A, phiW, div_pow, sub_neg_eq_add] using (hasSum_modeCoeff_sq_shift W (-s)).div_const (Z0 W ^ 2)
  have hA : 0 ≤ A := (hsquares 0).nonneg (fun _ => sq_nonneg _)
  refine ⟨A+1,η,by linarith,hη,hη1,haway,?_⟩
  intro m s hm
  let v (j : ℤ) := (phiW W (j+s))^m
  have hsv : Summable v := by
    simpa only [v, phiW, div_pow, sub_neg_eq_add] using
      (summable_modeCoeff_pow_shift W hm (-s)).div_const (Z0 W ^m)
  have split : aliases W m s - phiW W s ^m = ∑' j : ℤ, if j=0 then 0 else v j := by
    have H := (hasSum_ite_sub_hasSum hsv.hasSum (0 : ℤ))
    simpa [aliases, v, eq_comm] using H.tsum_eq.symm
  have aux {r : ℝ} (hr : 0 ≤ r) (h : ∀ j : ℤ, j ≠ 0 → |phiW W (j+s)| ≤ r) :
      |aliases W m s - phiW W s^m| ≤ A * r^(m-2) := by
    rw [split, ← Real.norm_eq_abs]
    have major := (hsquares s).mul_right (r^(m-2))
    have hb (j : ℤ) : ‖if j=0 then (0 : ℝ) else v j‖ ≤ (phiW W (j+s))^2 * r^(m-2) := by
      split_ifs with hj
      · simpa only [norm_zero] using mul_nonneg (sq_nonneg (phiW W ((j:ℝ)+s))) (pow_nonneg hr (m-2))
      · simp only [v, Real.norm_eq_abs, abs_pow]
        rw [show |phiW W (j+s)| ^ m = |phiW W (j+s)|^2 * |phiW W (j+s)|^(m-2) by
          rw [← pow_add]; congr 1; omega, sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h j hj) _) (sq_nonneg _)
    exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb major.summable)).trans
      ((Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb major.summable)
        major.summable).trans_eq major.tsum_eq)
  constructor
  · have H := aux zero_le_one fun j _ => abs_phiW_le_one W (j+s)
    simp only [one_pow, mul_one] at H
    linarith
  · intro hs
    have H := aux hη (fun j hj => haway (j+s) (by
      rcases lt_or_gt_of_ne hj with hj | hj
      · have hjR : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        linarith [neg_le_abs ((j:ℝ)+s), (abs_le.mp hs).2]
      · have hjR : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        linarith [le_abs_self ((j:ℝ)+s), (abs_le.mp hs).1]))
    exact H.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hη _))

lemma integrable_abs_phi_pow (W : PlaquetteWeight) {n : ℕ} (hn : 2 ≤ n) :
    Integrable (fun s : ℝ => |phiW W s| ^ n) := by
  have hp : Integrable (fun s : ℝ => phiW W s ^ n) := by
    simpa only [phiW, div_pow] using (integrable_modeCoeff_pow W hn).div_const (Z0 W^n)
  simpa only [Real.norm_eq_abs, abs_pow] using hp.norm

lemma l1_phi_pow (W : PlaquetteWeight) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 4 ≤ n →
      (∫ s : ℝ, |phiW W s| ^ n) ≤ B / Real.sqrt (n : ℝ) := by
  obtain ⟨C,hC,hbd⟩ := scaledRho_uniform_bound W
  let c := Real.sqrt (2*Real.pi) / sigmaW W
  have hc : 0 < c := div_pos (by positivity) (sigmaW_pos W)
  refine ⟨2 * c * C, by positivity, ?_⟩
  intro n hn
  let k := 2 * (n / 2)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkn : k ≤ n := by dsimp [k]; omega
  have hs : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    have H : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (show n ≤ 4*k by dsimp [k]; omega)
    calc
      _ ≤ Real.sqrt (4 * (k : ℝ)) := Real.sqrt_le_sqrt H
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have heq : (∫ s : ℝ, |phiW W s| ^ k) = probSector W k 0 := by
    rw [probSector_fourier W hk]
    apply integral_congr_ae
    filter_upwards with s
    simp only [Int.cast_zero, mul_zero, Real.cos_zero, mul_one]
    dsimp [k]
    rw [pow_mul, pow_mul, sq_abs]
  have hlim := hbd k hk 0
  have hsr := (sigmaW_pos W).ne'
  have hroot : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < k by omega))
  have hrootn : 0 < Real.sqrt (n : ℝ) := by positivity
  have hZ := (Z0_pos W).ne'
  have hp : Real.sqrt (k : ℝ) * probSector W k 0 ≤ c * C := by
    have H := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlim) hc.le
    convert H using 1
    unfold c probSector scaledRho
    rw [← rho_int_eq_sectorIntegral W (by omega)]
    simp only [Int.cast_zero]
    field_simp
  have hmono : (∫ s : ℝ, |phiW W s| ^ n) ≤ ∫ s : ℝ, |phiW W s| ^ k :=
    integral_mono (integrable_abs_phi_pow W (by omega)) (integrable_abs_phi_pow W hk)
      (fun s => pow_le_pow_of_le_one (abs_nonneg _) (abs_phiW_le_one W s) hkn)
  apply (le_div_iff₀ hrootn).mpr
  rw [← heq] at hp
  have hnn : 0 ≤ ∫ s : ℝ, |phiW W s| ^ k := integral_nonneg fun s => pow_nonneg (abs_nonneg _) _
  calc
    _ ≤ (∫ s : ℝ, |phiW W s| ^ k) * Real.sqrt n := mul_le_mul_of_nonneg_right hmono hrootn.le
    _ ≤ _ * (2 * Real.sqrt k) := mul_le_mul_of_nonneg_left hs hnn
    _ ≤ 2 * c * C := by linarith


lemma alias_integrable (W : PlaquetteWeight) {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (q : ℤ) :
    Integrable (fun s : ℝ => phiW W s ^ n * Real.cos (2*Real.pi*s*q) * aliases W m s) := by
  have H := integrable_finsetSum (Finset.Icc (-(m : ℤ)) m) fun j _ =>
    (integrable_cos_term W hn (q-j)).const_mul (probSector W m j)
  apply H.congr (Filter.Eventually.of_forall fun s => ?_)
  rw [mul_assoc (phiW W s ^ n) (Real.cos (2*Real.pi*s*q)) (aliases W m s), ← cos_sum W hm q s, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma alias_product_bound (W : PlaquetteWeight) {C η : ℝ} (hC : 0 < C) (hη : 0 ≤ η)
    (haway : ∀ s : ℝ, 1/2 ≤ |s| → |phiW W s| ≤ η) (m n : ℕ) (hn : 2 ≤ n) (q : ℤ)
    (s : ℝ) (ha₁ : |aliases W m s - phiW W s ^ m| ≤ C)
    (ha₂ : |s| ≤ 1/2 → |aliases W m s - phiW W s ^ m| ≤ C*η^(m-2)) :
    |phiW W s ^ n * Real.cos (2*Real.pi*s*q) * (aliases W m s - phiW W s ^ m)| ≤
      C * η^(m-2) * |phiW W s|^n + C * η^(n-2) * |phiW W s|^2 := by
  rw [abs_mul, abs_mul, abs_pow]
  have h := mul_le_of_le_one_right (pow_nonneg (abs_nonneg (phiW W s)) n)
    (Real.abs_cos_le_one (2*Real.pi*s*q))
  apply (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
  by_cases hs : |s| ≤ 1/2
  · have hsmall := mul_le_mul_of_nonneg_left (ha₂ hs) (pow_nonneg (abs_nonneg (phiW W s)) n)
    linarith only [hsmall, mul_nonneg (mul_nonneg hC.le (pow_nonneg hη (n-2))) (sq_nonneg |phiW W s|)]
  · have hpow : |phiW W s|^n ≤ η^(n-2) * |phiW W s|^2 := by
      rw [show |phiW W s|^n = |phiW W s|^(n-2) * |phiW W s|^2 by
        rw [← pow_add]; congr 1; omega]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (haway s (le_of_not_ge hs)) _) (sq_nonneg _)
    have hout := mul_le_mul hpow ha₁ (abs_nonneg _) (by positivity)
    linarith only [hout, mul_nonneg (mul_nonneg hC.le (pow_nonneg hη (m-2)))
      (pow_nonneg (abs_nonneg (phiW W s)) n)]

/-- For `m ≥ 2` and `n ≥ 4` the error bound is uniform in integer charge after
division by the product of the one-plaquette mass factors. -/
theorem convolution_alias_bound (W : PlaquetteWeight) :
    ∃ B η : ℝ, 0 < B ∧ 0 ≤ η ∧ η < 1 ∧ ∀ (m n : ℕ), 2 ≤ m → 4 ≤ n → ∀ q : ℤ,
      |(∑' j : ℤ, probSector W m j * probSector W n (q-j)) - probSector W (m+n) q| ≤
        B * (η^(m-2) / Real.sqrt (n : ℝ) + η^(n-2)) := by
  obtain ⟨C,η,hC,hη,hη1,haway,hA⟩ := alias_gap W
  obtain ⟨D,hD,hL⟩ := l1_phi_pow W
  let I := ∫ s : ℝ, |phiW W s| ^ 2
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  let B := max (C * D) (C * I)
  refine ⟨B,η,lt_of_lt_of_le (mul_pos hC hD) (le_max_left _ _),hη,hη1,?_⟩
  intro m n hm hn q
  have hn₂ : 2 ≤ n := by omega
  have hmn : 2 ≤ m+n := by omega
  rw [convolution_alias_integral W hm hn₂, probSector_fourier W hmn,
    ← integral_sub (alias_integrable W hm hn₂ q) (integrable_cos_term W hmn q)]
  let F (s : ℝ) := phiW W s ^ n * Real.cos (2*Real.pi*s*q) * aliases W m s -
    phiW W s ^ (m+n) * Real.cos (2*Real.pi*s*q)
  let G (s : ℝ) := C * η^(m-2) * |phiW W s|^n + C * η^(n-2) * |phiW W s|^2
  have hG : Integrable G := ((integrable_abs_phi_pow W hn₂).const_mul (C * η^(m-2))).add
    ((integrable_abs_phi_pow W (n := 2) le_rfl).const_mul (C * η^(n-2)))
  have hF : Integrable F := (alias_integrable W hm hn₂ q).sub (integrable_cos_term W hmn q)
  have hpt (s : ℝ) : |F s| ≤ G s := by
    have e : F s = phiW W s ^ n * Real.cos (2*Real.pi*s*q) * (aliases W m s - phiW W s ^ m) := by
      unfold F
      rw [pow_add]
      ring
    rw [e]
    exact alias_product_bound W hC hη haway m n hn₂ q s (hA m s hm).1 (hA m s hm).2
  have heval : (∫ s : ℝ, G s) = C * η^(m-2) * (∫ s : ℝ, |phiW W s|^n) + C * η^(n-2) * I := by
    unfold G I
    rw [integral_add ((integrable_abs_phi_pow W hn₂).const_mul (C * η^(m-2)))
        ((integrable_abs_phi_pow W (n := 2) le_rfl).const_mul (C * η^(n-2)))]
    simp only [integral_const_mul]
  change |∫ s : ℝ, F s| ≤ _
  calc
    _ ≤ ∫ s : ℝ, |F s| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume) F
    _ ≤ ∫ s : ℝ, G s := integral_mono hF.norm hG hpt
    _ ≤ C * η^(m-2) * (D / Real.sqrt n) + C * η^(n-2) * I := by
      rw [heval]
      exact add_le_add (mul_le_mul_of_nonneg_left (hL n hn) (mul_nonneg hC.le (pow_nonneg hη (m-2)))) le_rfl
    _ = (C*D) * (η^(m-2) / Real.sqrt n) + (C*I) * η^(n-2) := by ring
    _ ≤ B * (η^(m-2) / Real.sqrt n + η^(n-2)) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))


theorem probSector_lower (W : PlaquetteWeight) (q : ℤ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N,
      0 < probSector W n q ∧ 1 ≤ K * Real.sqrt n * probSector W n q := by
  let K := 2 * sigmaW W / Real.sqrt (2*Real.pi)
  have hK : 0 < K := div_pos (mul_pos (by norm_num) (sigmaW_pos W)) (by positivity)
  have h := (tendsto_scaledRho W q).eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (1:ℕ)))
  refine ⟨K,hK,N,fun n hn => ?_⟩
  obtain ⟨H,hn1⟩ := hN n hn
  change 1/2 < scaledRho W n q at H
  have he : K * Real.sqrt n * probSector W n q = 2 * scaledRho W n q := by
    unfold K probSector scaledRho
    rw [rho_int_eq_sectorIntegral W hn1]
    ring
  have H' : 1 ≤ K * Real.sqrt n * probSector W n q := by rw [he]; linarith
  refine ⟨?_, H'⟩
  by_contra! hnon
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK.le (Real.sqrt_nonneg (n:ℝ))) hnon]

lemma sector_ratio_normalized (W : PlaquetteWeight) (m n : ℕ) (q : ℤ) :
    sectorConvolutionRatio W m n q =
      (∑' j : ℤ, probSector W m j * probSector W n (q-j)) / probSector W (m+n) q := by
  simp only [probSector, div_mul_div_comm, tsum_div_const, pow_add, sectorConvolutionRatio]
  rw [div_div_div_cancel_right₀ (mul_ne_zero (pow_ne_zero _ (Z0_pos W).ne') (pow_ne_zero _ (Z0_pos W).ne'))]

lemma sqrt_decay_comparison {η : ℝ} (hη : 0 ≤ η) (hη1 : η < 1) :
    ∃ D ρ : ℝ, 0 < D ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ m n : ℕ, 4 ≤ m → m ≤ n →
      η ^ (m-2) + Real.sqrt n * η ^ (n-2) ≤ D * ρ ^ (m-2) := by
  let ρ := Real.sqrt η
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hs : ρ ^ 2 = η := Real.sq_sqrt hη
  have hρ1 : ρ < 1 := by nlinarith
  obtain ⟨D,hD,H⟩ := exists_sqrt_mul_pow_le_div_sq hρ hρ1
  refine ⟨1+D,ρ,by positivity,hρ,hρ1,?_⟩
  intro m n hm hmn
  have hηρ : η ≤ ρ := by nlinarith [mul_nonneg hρ (sub_nonneg.mpr hρ1.le)]
  have he : η^(n-2) = ρ^(n-2) * ρ^(n-2) := by rw [← hs, ← mul_pow, ← sq]
  have hDn : Real.sqrt n * ρ^(n-2) ≤ D := (H n (by omega)).trans
    (div_le_self hD.le (by
      have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith))
  rw [he, ← mul_assoc, add_mul, one_mul]
  apply add_le_add (pow_le_pow_left₀ hη hηρ _)
  exact mul_le_mul hDn (pow_le_pow_of_le_one hρ hρ1.le (by omega)) (pow_nonneg hρ _) hD.le

/-- At fixed charge q the convolution approaches the joined weight when both regions
grow. Here m is the smaller size. From a threshold depending on W and q, the error is bounded
by a geometric term in m, uniformly over larger n. -/
theorem sectorConvolutionRatio_two_size_bound (W : PlaquetteWeight) (q : ℤ) :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧ η < 1 ∧ ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
      0 < sectorIntegral W (m+n) q ∧
      |sectorConvolutionRatio W m n q - 1| ≤ C * η^(m-2) := by
  obtain ⟨B,η,hB,hη,hη1,H⟩ := convolution_alias_bound W
  obtain ⟨D,ρ,hD,hρ,hρ1,hdecay⟩ := sqrt_decay_comparison hη hη1
  obtain ⟨K,hK,N,hN⟩ := probSector_lower W q
  let C := (2*K*B) * D
  refine ⟨C,ρ,mul_pos (by positivity) hD,hρ,hρ1,max N 4,?_⟩
  intro m n hm hmn
  have hm4 : 4 ≤ m := le_trans (le_max_right _ _) hm
  have hn4 : 4 ≤ n := by omega
  have hroot : 0 < Real.sqrt (n : ℝ) := by positivity
  have hs : Real.sqrt ((m+n : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have H' : ((m+n : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast (show m+n ≤ 4*n by omega)
    calc
      _ ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt H'
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  obtain ⟨hd,hlo⟩ := hN (m+n) (by omega)
  have hden : 0 < sectorIntegral W (m+n) q :=
    (div_pos_iff_of_pos_right (pow_pos (Z0_pos W) _)).mp hd
  refine ⟨hden, ?_⟩
  let d := probSector W (m+n) q
  have hd0 : d ≠ 0 := hd.ne'
  let a := ∑' j : ℤ, probSector W m j * probSector W n (q-j)
  have hb : |a - d| ≤ B * (η^(m-2)/Real.sqrt n + η^(n-2)) := H m n (by omega) hn4 q
  have h1 : 1 ≤ (2*K*Real.sqrt n)*d := by
    apply hlo.trans
    dsimp only [d]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK.le) hd.le]
  have hinv : 1 / d ≤ 2*K*Real.sqrt n := (div_le_iff₀ hd).mpr h1
  rw [sector_ratio_normalized]
  change |a / d - 1| ≤ _
  rw [show a / d - 1 = (a-d)/d by rw [sub_div, div_self hd0], abs_div, abs_of_pos hd]
  calc
    _ = |a-d| * (1/d) := by ring
    _ ≤ (B * (η^(m-2)/Real.sqrt n + η^(n-2))) * (2*K*Real.sqrt n) :=
      mul_le_mul hb hinv (by positivity) (by positivity)
    _ = (2*K*B) * (η^(m-2) + Real.sqrt n * η^(n-2)) := by field_simp [hroot.ne']
    _ ≤ (2*K*B) * (D * ρ^(m-2)) :=
      mul_le_mul_of_nonneg_left (hdecay m n hm4 hmn) (by positivity)
    _ = _ := by dsimp [C]; ring

/-- Exchanging the sizes leaves the integer-sector convolution ratio unchanged. -/
theorem sectorConvolutionRatio_comm (W : PlaquetteWeight) (m n : ℕ) (q : ℤ) :
    sectorConvolutionRatio W m n q = sectorConvolutionRatio W n m q := by
  unfold sectorConvolutionRatio
  rw [Nat.add_comm m n]
  congr 1
  rw [← (Equiv.subLeft q).tsum_eq (fun j : ℤ => sectorIntegral W n j * sectorIntegral W m (q-j))]
  apply tsum_congr
  intro j
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  exact mul_comm _ _

/-- Both region sizes may increase at arbitrary relative rates. The total charge stays fixed. -/
theorem sectorConvolutionRatio_two_size_limit (W : PlaquetteWeight) (q : ℤ) (m n : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop) :
    (∀ᶠ i in atTop, 0 < sectorIntegral W (m i + n i) q) ∧
    Tendsto (fun i => sectorConvolutionRatio W (m i) (n i) q) atTop (𝓝 1) := by
  obtain ⟨C,η,hC,hη,hη1,N,H⟩ := sectorConvolutionRatio_two_size_bound W q
  have hmin : Tendsto (fun i => min (m i) (n i)) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    exact ((tendsto_atTop.mp hm k).and (tendsto_atTop.mp hn k)).mono fun i h => le_min h.1 h.2
  have hsub : Tendsto (fun i => min (m i) (n i) - 2) atTop atTop := by
    exact tendsto_atTop.mpr fun k => (tendsto_atTop.mp hmin (k+2)).mono fun i hi => by omega
  have hbound : ∀ᶠ i in atTop, 0 < sectorIntegral W (m i+n i) q ∧
      |sectorConvolutionRatio W (m i) (n i) q - 1| ≤ C * η^(min (m i) (n i)-2) := by
    filter_upwards [tendsto_atTop.mp hmin N] with i hi
    rcases le_total (m i) (n i) with h | h
    · simpa only [min_eq_left h] using H (m i) (n i) (hi.trans (min_le_left _ _)) h
    · rw [sectorConvolutionRatio_comm, Nat.add_comm, min_eq_right h]
      exact H (n i) (m i) (hi.trans (min_le_right _ _)) h
  refine ⟨hbound.mono (fun _ h => h.1), ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hz := ((tendsto_pow_atTop_nhds_zero_of_lt_one hη hη1).comp hsub).const_mul C
  rw [mul_zero] at hz
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs, Function.comp_apply] using hbound.mono fun _ h => h.2) hz


end

/-- Source of the convolution identity tested by the lattice calculation. -/
def conv2020ptmProvenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_190.gaussianRatio_eq_theta"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1763
    lineEnd := 1769
    latexLabel := some "eq:clusterZ"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-05"]
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

/-- Source of the convolution identity tested by the lattice calculation. -/
def conv2024cnpProvenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-14"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_190.sectorConvolutionRatio_fixed_size"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 644
    lineEnd := 646
    latexLabel := some "eq:Zidentities"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-03", "Ai:2024cnp#ASSUMP-04"]
  validityLimits := ["Ai:2024cnp#LIMIT-04"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }


/-- Source prescription for the order of the exterior-volume limit and charge sum. -/
def window2020ptmProvenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-14"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_190.cutoffWindowRatio_outer_rat_iff"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1944
    lineEnd := 1955
    latexLabel := some "exp:val:local"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-03", "Ai:2020ptm#ASSUMP-05", "Ai:2020ptm#ASSUMP-06"]
  validityLimits := ["Ai:2020ptm#LIMIT-02", "Ai:2020ptm#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

/-- Source prescription for the order of the exterior-volume limit and charge sum. -/
def window2024cnpProvenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_190.wilsonZero_quarter_order_difference"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 173
    lineEnd := 182
    latexLabel := some "partition:function:wrong:limits"
  }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_190
