import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_102
import Mathlib

/-!
# Product integration before summing over counts

Ai:2020ptm, CPlimits.tex L1125–1162. Work entrywise with scalar
insertions on finite measure spaces. Independence, the one-body weight and the product measure
are inputs. In particular we need integrability of each weighted insertion.

@philip-soerensen-physics | GPT-6.3-Astra | Ultra
-/

open Filter MeasureTheory LeanHEP
open LeanHEP.Topics.StrongCP.Extensions.T001_102

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_111

section Independent

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {w h v g : X → ℂ}

def listWeight (w : X → ℂ) {n : ℕ} (x : Fin n → X) := ∏ i, w (x i)

def listMarked (w h : X → ℂ) {n : ℕ} (x : Fin n → X) :=
  listWeight w x * ∑ i, h (x i)

theorem integrable_listWeight (hw : Integrable w μ) (n : ℕ) :
    Integrable (listWeight w) (Measure.pi (fun _ : Fin n => μ)) :=
  Integrable.fintype_prod (f := fun _ => w) (fun _ => hw)

theorem integral_listWeight (w : X → ℂ) (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) :
    ∫ x, listWeight w x ∂Measure.pi (fun _ : Fin n => μ) = (∫ y, w y ∂μ)^n := by
  simpa only [listWeight, Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) w)

/-- Only the marked coordinate carries the one-body insertion. -/
def siteFactor (w h : X → ℂ) {n : ℕ} (j i : Fin n) (y : X) :=
  if i = j then w y * h y else w y

omit [MeasurableSpace X] in
theorem siteFactor_prod (w h : X → ℂ) {n : ℕ} (j : Fin n) (x : Fin n → X) :
    ∏ i, siteFactor w h j i (x i) = listWeight w x * h (x j) := by
  have he : ∏ i ∈ Finset.univ.erase j, siteFactor w h j i (x i) =
      ∏ i ∈ Finset.univ.erase j, w (x i) :=
    Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
  unfold listWeight
  rw [← Finset.mul_prod_erase _ (fun i => siteFactor w h j i (x i)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => w (x i)) (Finset.mem_univ j), he,
    siteFactor, ite_eq_left rfl, mul_right_comm]

theorem integrable_siteFactor (hw : Integrable w μ)
    (hwh : Integrable (fun y => w y * h y) μ) {n : ℕ} (j : Fin n) :
    Integrable (fun x => listWeight w x * h (x j)) (Measure.pi (fun _ : Fin n => μ)) := by
  simp_rw [← siteFactor_prod]
  refine Integrable.fintype_prod (f := siteFactor w h j) fun i => ?_
  unfold siteFactor
  by_cases hij : i = j
  · simpa [hij] using hwh
  · simpa [hij] using hw

theorem integral_siteFactor (w h : X → ℂ) (μ : Measure X) [IsFiniteMeasure μ]
    {n : ℕ} (j : Fin n) :
    ∫ x, listWeight w x * h (x j) ∂Measure.pi (fun _ : Fin n => μ) =
      (∫ y, w y * h y ∂μ) * (∫ y, w y ∂μ)^(n-1) := by
  simp_rw [← siteFactor_prod]
  rw [integral_fintype_prod_eq_prod (E := fun _ => X) (siteFactor w h j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have he : ∏ i ∈ Finset.univ.erase j, ∫ y, siteFactor w h j i y ∂μ =
      ∏ _i ∈ Finset.univ.erase j, ∫ y, w y ∂μ := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [siteFactor, ite_eq_right (Finset.mem_erase.mp hi).1]
  rw [he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
  simp [siteFactor]

theorem integrable_listMarked (hw : Integrable w μ)
    (hwh : Integrable (fun y => w y * h y) μ) (n : ℕ) :
    Integrable (listMarked w h) (Measure.pi (fun _ : Fin n => μ)) := by
  unfold listMarked
  simp_rw [Finset.mul_sum]
  exact integrable_finsetSum _ (fun j _ => integrable_siteFactor hw hwh j)

theorem integral_listMarked (hw : Integrable w μ)
    (hwh : Integrable (fun y => w y * h y) μ) (n : ℕ) :
    ∫ x, listMarked w h x ∂Measure.pi (fun _ : Fin n => μ) =
      n * (∫ y, w y * h y ∂μ) * (∫ y, w y ∂μ)^(n-1) := by
  simp_rw [listMarked, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => integrable_siteFactor hw hwh j)]
  simp only [integral_siteFactor, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

theorem integral_pairWeight (w v : X → ℂ) (μ : Measure X) [IsFiniteMeasure μ] (n k : ℕ) :
    ∫ p, listWeight w p.1 * listWeight v p.2
      ∂(Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin k => μ)) =
      (∫ y, w y ∂μ)^n * (∫ y, v y ∂μ)^k := by
  rw [integral_prod_mul, integral_listWeight, integral_listWeight]

/-- The first list carries h and the second list carries g. -/
def pairMarked (w h v g : X → ℂ) (c : ℂ) {n k : ℕ} (p : (Fin n → X) × (Fin k → X)) :=
  (listWeight w p.1 * listWeight v p.2) *
    (c + (∑ i, h (p.1 i)) + ∑ j, g (p.2 j))

omit [MeasurableSpace X] in
theorem pairMarked_split (w h v g : X → ℂ) (c : ℂ) {n k : ℕ} (p : (Fin n → X) × (Fin k → X)) :
    pairMarked w h v g c p =
      c * (listWeight w p.1 * listWeight v p.2) + listMarked w h p.1 * listWeight v p.2 +
      listWeight w p.1 * listMarked v g p.2 := by
  unfold pairMarked listMarked
  ring

theorem integrable_pairMarked (hw : Integrable w μ)
    (hwh : Integrable (fun y => w y * h y) μ) (hv : Integrable v μ)
    (hvg : Integrable (fun y => v y * g y) μ) (c : ℂ) (n k : ℕ) :
    Integrable (pairMarked w h v g c)
      ((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin k => μ))) := by
  have ha := integrable_listWeight hw n
  have hb := integrable_listWeight hv k
  have h0 := (ha.mul_prod hb).const_mul c
  have h1 := (integrable_listMarked hw hwh n).mul_prod hb
  have h2 := ha.mul_prod (integrable_listMarked hv hvg k)
  exact ((h0.add h1).add h2).congr (Filter.Eventually.of_forall fun p =>
    (pairMarked_split w h v g c p).symm)

theorem integral_pairMarked (hw : Integrable w μ)
    (hwh : Integrable (fun y => w y * h y) μ) (hv : Integrable v μ)
    (hvg : Integrable (fun y => v y * g y) μ) (c : ℂ) (n k : ℕ) :
    ∫ p, pairMarked w h v g c p
      ∂(Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin k => μ)) =
      c * (∫ y, w y ∂μ)^n * (∫ y, v y ∂μ)^k +
      n * (∫ y, w y * h y ∂μ) * (∫ y, w y ∂μ)^(n-1) * (∫ y, v y ∂μ)^k +
      k * (∫ y, v y * g y ∂μ) * (∫ y, w y ∂μ)^n * (∫ y, v y ∂μ)^(k-1) := by
  have ha := integrable_listWeight hw n
  have hb := integrable_listWeight hv k
  have h0 := (ha.mul_prod hb).const_mul c
  have h1 := (integrable_listMarked hw hwh n).mul_prod hb
  have h2 := ha.mul_prod (integrable_listMarked hv hvg k)
  have h01 : Integrable
      (fun p => c * (listWeight w p.1 * listWeight v p.2) + listMarked w h p.1 * listWeight v p.2)
      ((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin k => μ))) := h0.add h1
  simp_rw [pairMarked_split]
  rw [integral_add h01 h2, integral_add h0 h1, integral_const_mul, integral_pairWeight,
    integral_prod_mul, integral_prod_mul, integral_listWeight, integral_listWeight,
    integral_listMarked hw hwh, integral_listMarked hv hvg]
  ring

end Independent

def term (a : ℂ) (n : ℕ) := a ^ n / (n.factorial : ℂ)
def marked (a : ℂ) (n : ℕ) := (n : ℂ) * a ^ (n-1) / (n.factorial : ℂ)

theorem marked_succ (a : ℂ) (n : ℕ) : marked a (n+1) = term a n := by
  unfold marked term
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  exact mul_div_mul_left _ _ (by exact_mod_cast n.succ_ne_zero)

theorem marked_sum (a : ℂ) : HasSum (marked a) (Complex.exp a) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [marked_succ, show marked a 0 = 0 by simp [marked]] using
    (show HasSum (term a) (Complex.exp a) from hasSum_exp_series a)

def pair (a b : ℂ) (p : ℕ × ℕ) := term a p.1 * term b p.2

def insertTerm (a b P Q c : ℂ) (p : ℕ × ℕ) :=
  c * pair a b p + P * (marked a p.1 * term b p.2) + Q * (term a p.1 * marked b p.2)

theorem pair_sum (a b : ℂ) : HasSum (pair a b) (Complex.exp (a+b)) := by
  rw [Complex.exp_add]
  exact hasSum_prod_mul (hasSum_exp_series a) (hasSum_exp_series b)

theorem insert_sum (a b P Q c : ℂ) :
    HasSum (insertTerm a b P Q c) ((c + P + Q) * Complex.exp (a+b)) := by
  have h := (((pair_sum a b).mul_left c).add
    ((hasSum_prod_mul (marked_sum a) (hasSum_exp_series b)).mul_left P)).add
    ((hasSum_prod_mul (hasSum_exp_series a) (marked_sum b)).mul_left Q)
  rw [Complex.exp_add] at h
  rw [add_mul, add_mul, Complex.exp_add]
  exact h

def restrictD (d : ℤ) (g : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :=
  if (p.1 : ℤ) - p.2 = d then g p else 0

def sector (a b : ℂ) (d : ℤ) := ∑' p, restrictD d (pair a b) p

theorem restrict_summable {g : ℕ × ℕ → ℂ} (hg : Summable g) (d : ℤ) :
    Summable (restrictD d g) := by
  refine (hg.indicator {p : ℕ × ℕ | (p.1 : ℤ) - p.2 = d}).congr fun p => ?_
  by_cases h : (p.1 : ℤ) - p.2 = d <;> simp [Set.indicator, restrictD, h]

theorem sector_sum (a b : ℂ) (d : ℤ) : HasSum (restrictD d (pair a b)) (sector a b d) :=
  (restrict_summable (pair_sum a b).summable d).hasSum

theorem mark_first (a b : ℂ) (d : ℤ) :
    HasSum (restrictD d (fun p => marked a p.1 * term b p.2)) (sector a b (d-1)) := by
  have h := restrict_summable (hasSum_prod_mul (marked_sum a)
    (show HasSum (term b) _ from hasSum_exp_series b)).summable d
  convert h.hasSum using 1
  rw [sector, h.tsum_prod, (sector_sum a b (d-1)).summable.tsum_prod, h.prod.tsum_eq_zero_add]
  simp only [restrictD, pair, show marked a 0 = 0 by simp [marked], zero_mul,
    ite_self, tsum_zero, zero_add, marked_succ]
  refine tsum_congr fun n => tsum_congr fun k => ?_
  exact if_congr (by omega) rfl rfl

theorem mark_second (a b : ℂ) (d : ℤ) :
    HasSum (restrictD d (fun p => term a p.1 * marked b p.2)) (sector a b (d+1)) := by
  have h := restrict_summable (hasSum_prod_mul
    (show HasSum (term a) _ from hasSum_exp_series a) (marked_sum b)).summable d
  convert h.hasSum using 1
  rw [sector, h.tsum_prod, (sector_sum a b (d+1)).summable.tsum_prod]
  refine tsum_congr fun n => ?_
  rw [(h.prod_factor n).tsum_eq_zero_add]
  simp only [restrictD, pair, show marked b 0 = 0 by simp [marked], mul_zero,
    ite_self, zero_add, marked_succ]
  refine tsum_congr fun k => ?_
  exact if_congr (by omega) rfl rfl

theorem sector_insert (a b P Q c : ℂ) (d : ℤ) :
    HasSum (restrictD d (insertTerm a b P Q c))
      (c * sector a b d + P * sector a b (d-1) + Q * sector a b (d+1)) := by
  refine ((((sector_sum a b d).mul_left c).add ((mark_first a b d).mul_left P)).add
    ((mark_second a b d).mul_left Q)).congr_fun fun p => ?_
  by_cases h : (p.1 : ℤ) - p.2 = d <;> simp [restrictD, h, insertTerm]


section Averages
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (w h : X → ℂ)

theorem constant_exact (m : ℂ) (hw : Integrable w μ)
    (hp : Integrable (fun x => w x * h x) μ) :
    (∫ x, w x * h x ∂μ) = (∫ x, w x * m ∂μ) ↔
      (∫ x, w x * (h x - m) ∂μ) = 0 := by
  simp only [mul_sub]
  rw [integral_sub hp (hw.mul_const m), sub_eq_zero]

theorem weighted_average (hw : (∫ x, w x ∂μ) ≠ 0) (m : ℂ) :
    (∫ x, w x * h x ∂μ) = (∫ x, w x * m ∂μ) ↔
      m = (∫ x, w x * h x ∂μ) / (∫ x, w x ∂μ) := by
  rw [integral_mul_const, eq_div_iff hw, mul_comm m, eq_comm]

theorem unweighted_fails :
    let w : Fin 2 → ℂ := fun i => i.val
    let μ : Measure (Fin 2) := Measure.count
    (∫ x, w x * w x ∂μ) ≠ (∫ x, w x * ((∫ t, w t ∂μ) / 2) ∂μ) := by
  dsimp only
  norm_num [integral_count, Fin.sum_univ_two]

end Averages

theorem marked_mul (a : ℂ) (n : ℕ) : a * marked a n = n * term a n := by
  cases n with
  | zero => simp [marked]
  | succ k => rw [marked_succ, term, term, Nat.factorial_succ, Nat.cast_mul, pow_succ]
              have h : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
              field_simp

theorem mean_insert (a b H K c : ℂ) (p : ℕ × ℕ) :
    insertTerm a b (a*H) (b*K) c p = pair a b p * (c + p.1*H + p.2*K) := by
  unfold insertTerm pair
  linear_combination H * term b p.2 * marked_mul a p.1 + K * term a p.1 * marked_mul b p.2

theorem paired_zTerm (y V : ℂ) (α θ : ℝ) (p : ℕ × ℕ) :
    pair (y * V * twist α θ) (y * V * (twist α θ)⁻¹) p = zTerm y V α θ p := by
  unfold pair term zTerm
  linear_combination -(1 / ((p.2.factorial : ℂ) * (p.1.factorial : ℂ))) *
    double_phase y V α θ p.1 p.2

def projections {R : Type*} [Ring R] [Algebra ℂ R] (g5 : R) (a b H K S : ℂ) (p : ℕ × ℕ) :=
  chi g5 (insertTerm a b 0 (b*K) S p) (insertTerm a b (a*H) 0 S p)

theorem projections_eq {R : Type*} [Ring R] [Algebra ℂ R]
    (g5 : R) (a b H K S : ℂ) (p : ℕ × ℕ) :
    projections g5 a b H K S p = pair a b p • (chi g5 (p.2*K) (p.1*H) + S • (1 : R)) := by
  have h₁ := mean_insert a b 0 K S p
  have h₂ := mean_insert a b H 0 S p
  simp only [mul_zero, add_zero] at h₁ h₂
  rw [projections, h₁, h₂, chi, chi, ← projL_add_projR g5]
  simp only [smul_add, smul_smul, mul_add, add_smul]
  abel

theorem projections_corrTerm {R : Type*} [Ring R] [Algebra ℂ R] (g5 : R)
    (h S y : ℂ) {V : ℂ} (hV : V ≠ 0) (m α θ : ℝ) (p : ℕ × ℕ) :
    projections g5 (y * V * twist α θ) (y * V * (twist α θ)⁻¹)
      (h / V / (m * Complex.exp (Complex.I * α)))
      (h / V / (m * Complex.exp (-(Complex.I * α)))) S p = corrTerm g5 h S y V m α θ p := by
  rw [projections_eq, paired_zTerm]
  have hw (s t : ℂ) : s * (h / V / t) = h / V * (s / t) := by ring
  rw [hw, hw, chi, ← smul_smul, ← smul_smul, ← smul_add]
  by_cases ht : p.1 + p.2 = 0
  · obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp ht
    simp [zTerm, corrTerm, chi, h₁, h₂]
  have hpow : V^(p.1+p.2) / V = V^(p.1+p.2-1) := by
    rw [div_eq_iff hV, ← pow_succ, Nat.sub_add_cancel (by omega)]
  simp only [zTerm, corrTerm, chi, smul_add, smul_smul]
  rw [← hpow]
  ring_nf

open LeanHEP.Topics.StrongCP.Extensions.T001_92

theorem pair_bessel (y V : ℂ) (α θ : ℝ) (d : ℤ) :
    HasSum (fun k => pair (y * V * twist α θ) (y * V * (twist α θ)⁻¹) (instantonPair d k))
      (sectorZ y V α θ d) := by
  simp_rw [paired_zTerm]
  exact hasSum_sectorZ y V α θ d

theorem marked_bessel {R : Type*} [Ring R] [Algebra ℂ R] [TopologicalSpace R]
    [ContinuousAdd R] [ContinuousSMul ℂ R] (g5 : R)
    (h S y : ℂ) {V : ℂ} (hV : V ≠ 0) {m : ℝ} (hm : m ≠ 0) (α θ : ℝ) (d : ℤ) :
    HasSum (fun k => projections g5 (y * V * twist α θ) (y * V * (twist α θ)⁻¹)
      (h / V / (m * Complex.exp (Complex.I * α)))
      (h / V / (m * Complex.exp (-(Complex.I * α)))) S (instantonPair d k))
      (sectorCorr g5 h S y V m α θ d) := by
  simp_rw [projections_corrTerm g5 h S y hV m α θ]
  exact hasSum_sectorCorr g5 h S y hV hm α θ d

theorem factorial_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {w h v g : X → ℂ} (hw : Integrable w μ)
    (hwh : Integrable (fun y => w y * h y) μ) (hv : Integrable v μ)
    (hvg : Integrable (fun y => v y * g y) μ) (c : ℂ) (n k : ℕ) :
    (∫ p, pairMarked w h v g c p
      ∂(Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin k => μ))) /
      ((n.factorial : ℂ) * k.factorial) =
      insertTerm (∫ y, w y ∂μ) (∫ y, v y ∂μ) (∫ y, w y * h y ∂μ) (∫ y, v y * g y ∂μ) c (n,k) := by
  rw [integral_pairMarked hw hwh hv hvg]
  simp only [insertTerm, pair, term, marked, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

open MeasureTheory Set Filter

section Coincidences

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    [Fintype ι] (μ : Measure X) [IsFiniteMeasure μ] {c : X → Y}


theorem ae_split_centres (hc : Measurable c) (hμ : ∀ y, ∀ᵐ u ∂μ, c u ≠ y)
    (p : ι → Prop) [DecidablePred p] (I : {k // ¬p k}) (J : {k // p k}) :
    ∀ᵐ x ∂Measure.pi (fun _ : ι => μ), c (x I.val) ≠ c (x J.val) := by
  have h : ∀ᵐ z ∂(Measure.pi (fun _ : {k // p k} => μ)).prod
      (Measure.pi (fun _ : {k // ¬p k} => μ)), c (z.2 I) ≠ c (z.1 J) := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hc.comp ((measurable_pi_apply I).comp measurable_snd))
      (hc.comp ((measurable_pi_apply J).comp measurable_fst))).compl).mpr ?_
    exact Eventually.of_forall fun x =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : {k // ¬p k} => μ) (i := I)).eventually
        (hμ (c (x J)))
  have hh := (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p).quasiMeasurePreserving.ae
    (p := fun z => c (z.2 I) ≠ c (z.1 J)) h
  exact hh

/-- Only the centre coordinate has to have null fibres. -/
theorem ae_distinct_centres (hc : Measurable c) (hμ : ∀ y, ∀ᵐ u ∂μ, c u ≠ y) :
    ∀ᵐ x ∂Measure.pi (fun _ : ι => μ), Function.Injective (c ∘ x) := by
  classical
  have pair (i j : ι) (hne : i ≠ j) :
      ∀ᵐ x ∂Measure.pi (fun _ : ι => μ), c (x i) ≠ c (x j) := by
    exact ae_split_centres μ hc hμ (fun k => k = j) ⟨i, hne⟩ ⟨j, rfl⟩
  have h : ∀ᵐ x ∂Measure.pi (fun _ : ι => μ), ∀ i j, i ≠ j → c (x i) ≠ c (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (pair i j h).mono fun _ h' _ => h'
  exact h.mono fun _ hx i j h' => Classical.byContradiction fun hn => hx i j hn h'

/-- The excluded set includes coincidences within and across the two lists. -/
theorem integral_distinct_centres (hc : Measurable c) (hμ : ∀ y, ∀ᵐ u ∂μ, c u ≠ y)
    (n k : ℕ) (F : (Fin n → X) × (Fin k → X) → ℂ) :
    (∫ x in {x | Function.Injective (c ∘ Sum.elim x.1 x.2)}, F x
      ∂(Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin k => μ))) =
    ∫ x, F x ∂(Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin k => μ)) := by
  have h := (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin k => μ)).quasiMeasurePreserving.ae
    (ae_distinct_centres μ hc hμ)
  rw [Measure.restrict_eq_self_of_ae_mem]
  exact h

end Coincidences

def unitCentres : Measure ℝ := volume.restrict (Icc 0 1)

theorem upper_triangle {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫ _z in {z : ℝ × ℝ | z.1 + r ≤ z.2}, (1 : ℝ) ∂unitCentres.prod unitCentres) =
      (1-r)^2/2 := by
  let T := {z : ℝ × ℝ | z.1 + r ≤ z.2}
  have ht : MeasurableSet T :=
    measurableSet_le (measurable_fst.add_const r) measurable_snd
  have : IsFiniteMeasure unitCentres := by unfold unitCentres; infer_instance
  rw [← integral_indicator ht, integral_prod _ ((integrable_const _).indicator ht)]
  calc
    _ = ∫ x, (Icc 0 (1-r)).indicator (fun u => (1-r)-u) x ∂unitCentres := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := 0) (b := 1))]
        with x hx
      change ∫ y, (Ici (x+r)).indicator (fun _ => (1 : ℝ)) y ∂unitCentres = _
      rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
        unitCentres, measureReal_restrict_apply measurableSet_Ici]
      have hset : Ici (x+r) ∩ Icc (0 : ℝ) 1 = Icc (x+r) 1 := by
        ext u
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, le_trans (add_nonneg hx.1 hr) h.1, h.2⟩⟩
      rw [hset, Real.volume_real_Icc]
      by_cases h : x ≤ 1-r
      · rw [indicator_of_mem (show x ∈ Icc 0 (1-r) from ⟨hx.1, h⟩),
          max_eq_left (by linarith)]
        ring
      rw [indicator_of_notMem (show x ∉ Icc 0 (1-r) from fun he => h he.2),
        max_eq_right (by linarith)]
    _ = _ := by
      rw [integral_indicator measurableSet_Icc, unitCentres,
        Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr
          (Icc_subset_Icc le_rfl (sub_le_self 1 hr)), integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hr'),
        intervalIntegral.integral_sub (f := fun _ => 1-r) (g := fun x => x)
          intervalIntegrable_const (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id,
        smul_eq_mul]
      ring

/-- For unit weights on [0,1] and 0 < r ≤ 1, excluding pairs at distance less than r
changes the ordered pair integral by −2r + r². -/
theorem separated_pair {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (∫ _z in {z : ℝ × ℝ | r ≤ dist z.1 z.2}, (1 : ℝ) ∂unitCentres.prod unitCentres) =
      1 - 2*r + r^2 := by
  let T := {z : ℝ × ℝ | z.1 + r ≤ z.2}
  have ht : MeasurableSet T :=
    measurableSet_le (measurable_fst.add_const r) measurable_snd
  have : IsFiniteMeasure unitCentres := by unfold unitCentres; infer_instance
  have hd : Disjoint T (Prod.swap ⁻¹' T) := by
    refine Set.disjoint_left.mpr fun z h h' => ?_
    change z.1 + r ≤ z.2 at h
    change z.2 + r ≤ z.1 at h'
    linarith
  have hu : {z : ℝ × ℝ | r ≤ dist z.1 z.2} = T ∪ (Prod.swap ⁻¹' T) := by
    ext z
    change r ≤ dist z.1 z.2 ↔ z.1 + r ≤ z.2 ∨ z.2 + r ≤ z.1
    rw [Real.dist_eq, le_abs']
    constructor <;> rintro (h|h)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  have hswap := (Measure.measurePreserving_swap (μ := unitCentres) (ν := unitCentres)).setIntegral_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding (fun _ => (1 : ℝ)) T
  rw [hu, setIntegral_union hd (measurable_swap ht) (integrable_const _).integrableOn
    (integrable_const _).integrableOn, hswap, upper_triangle hr.le hr']
  ring

/-- For 0 < r ≤ 1 and an unordered identical pair include the factor 1/2! in the correction. -/
theorem excluded_pair_correction {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ((∫ _z in {z : ℝ × ℝ | r ≤ dist z.1 z.2}, (1 : ℝ) ∂unitCentres.prod unitCentres) -
      (∫ _z, (1 : ℝ) ∂unitCentres.prod unitCentres)) / 2 = -r + r^2/2 := by
  have : IsFiniteMeasure unitCentres := by unfold unitCentres; infer_instance
  rw [separated_pair hr hr', integral_const, smul_eq_mul, mul_one, Measure.real,
      ← univ_prod_univ, Measure.prod_prod]
  simp [unitCentres, Real.volume_Icc]
  ring

def constant_exact_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.constant_exact"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def weighted_average_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.weighted_average"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def unweighted_fails_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.unweighted_fails"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def integral_distinct_centres_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.integral_distinct_centres"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def excluded_pair_correction_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.excluded_pair_correction"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def integral_pairMarked_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.integral_pairMarked"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def factorial_integral_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.factorial_integral"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def insert_sum_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.insert_sum"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def sector_insert_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.sector_insert"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def marked_bessel_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.marked_bessel"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def integral_pairWeight_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.integral_pairWeight"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1159
    lineEnd := 1162
    latexLabel := some "Z:Delta:n"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def pair_sum_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.pair_sum"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1159
    lineEnd := 1162
    latexLabel := some "Z:Delta:n"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def pair_bessel_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_111.pair_bessel"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1159
    lineEnd := 1162
    latexLabel := some "Z:Delta:n"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩
end LeanHEP.Topics.StrongCP.Extensions.T001_111
