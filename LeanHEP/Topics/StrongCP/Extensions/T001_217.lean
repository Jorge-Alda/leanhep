import LeanHEP.Topics.StrongCP.Extensions.T001_164
import LeanHEP.Topics.StrongCP.Extensions.T001_166
import LeanHEP.Topics.StrongCP.Extensions.T001_189
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt

/-!
# Normalized integrals over integer cells

Ai:2024cnp, cpconservation.tex L227, L246, L251 and L253, discusses the order of the volume
limit and a sector sum. Here the configuration space is the real line with unit
cells. The denominator of the normalized integral is the sum of the cell weights
with their phases. Its limiting value enters the convergence criterion.
For weights that are positive multiples of exp(−q²/(2V)) at positive integer volumes and a
fixed bounded real observable with a symmetric Cesàro mean, the two orders give that mean at angles in 2πℤ. At π, an observable
supported on three cells gives zero at each fixed cutoff K ≥ 1 as V grows, while
the real part of its whole-line ratio tends to positive infinity.

Signed by @arossia94, model gpt-6.2-astra, effort ultra.
-/

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_217
open Filter MeasureTheory Set
open scoped Topology BigOperators

/-- Symmetric cutoff in the integer cell label. -/
def cut (K : ℕ) (f : ℤ → ℂ) : ℂ := ∑ q ∈ Finset.Icc (-(K : ℤ)) K, f q

/-- Both orders of a normalized complex sum, with explicit nonzero denominators
in the limits and eventually at the evaluation points. -/
def SameOrders (a d : ℕ → ℤ → ℂ) (A D : ℤ → ℂ) : Prop :=
  let L := (∑' q, A q) / (∑' q, D q)
  ((∑' q, D q) ≠ 0) ∧ (∀ᶠ n in atTop, (∑' q, d n q) ≠ 0) ∧
  Tendsto (fun n => (∑' q, a n q) / (∑' q, d n q)) atTop (𝓝 L) ∧
  (∀ᶠ K in atTop, cut K D ≠ 0 ∧ (∀ᶠ n in atTop, cut K (d n) ≠ 0) ∧
    Tendsto (fun n => cut K (a n) / cut K (d n)) atTop (𝓝 (cut K A / cut K D))) ∧
  Tendsto (fun K => cut K A / cut K D) atTop (𝓝 L) ∧
  (∀ n, (∑' q, d n q) ≠ 0 → (∀ᶠ K in atTop, cut K (d n) ≠ 0) ∧
    Tendsto (fun K => cut K (a n) / cut K (d n)) atTop
      (𝓝 ((∑' q, a n q) / (∑' q, d n q))))

/-- Pointwise limits and summable bounds for the numerator and denominator arrays
give both orders of the normalized limit when the limiting denominator is nonzero. -/
theorem dominated_orders (a d : ℕ → ℤ → ℂ) (A D : ℤ → ℂ) (u w : ℤ → ℝ)
    (hu : Summable u) (hw : Summable w)
    (ha : ∀ q, Tendsto (fun n => a n q) atTop (𝓝 (A q)))
    (hd : ∀ q, Tendsto (fun n => d n q) atTop (𝓝 (D q)))
    (hA : ∀ n q, ‖a n q‖ ≤ u q) (hD : ∀ n q, ‖d n q‖ ≤ w q)
    (hne : (∑' q, D q) ≠ 0) : SameOrders a d A D := by
  have tA := tendsto_tsum_of_dominated_convergence hu ha (.of_forall hA)
  have tD := tendsto_tsum_of_dominated_convergence hw hd (.of_forall hD)
  have sA : Summable A := hu.of_norm_bounded fun q =>
    le_of_tendsto (ha q).norm (.of_forall fun n => hA n q)
  have sD : Summable D := hw.of_norm_bounded fun q =>
    le_of_tendsto (hd q).norm (.of_forall fun n => hD n q)
  have cA := T001_164.tendsto_sum_Icc_of_summable sA
  have cD := T001_164.tendsto_sum_Icc_of_summable sD
  have fixed (n : ℕ) (hn : (∑' q, d n q) ≠ 0) :
      (∀ᶠ K in atTop, cut K (d n) ≠ 0) ∧ Tendsto (fun K => cut K (a n) / cut K (d n)) atTop
        (𝓝 ((∑' q, a n q) / (∑' q, d n q))) := by
    have dn := T001_164.tendsto_sum_Icc_of_summable (hw.of_norm_bounded (hD n))
    have an := T001_164.tendsto_sum_Icc_of_summable (hu.of_norm_bounded (hA n))
    exact ⟨dn.eventually_ne hn, an.div dn hn⟩
  refine ⟨hne, tD.eventually_ne hne, tA.div tD hne, ?_, cA.div cD hne, fixed⟩
  filter_upwards [cD.eventually_ne hne] with K hK
  have hK' : cut K D ≠ 0 := hK
  have cD' : Tendsto (fun n => cut K (d n)) atTop (𝓝 (cut K D)) :=
    T001_164.tendsto_finset_sum_complex _ fun q _ => hd q
  exact ⟨hK', cD'.eventually_ne hK',
    (T001_164.tendsto_finset_sum_complex _ (fun q _ => ha q)).div cD' hK'⟩

/-- The factor carried by a cell of integer label q at fixed real angle t. -/
def phase (t : ℝ) (q : ℤ) := Complex.exp (Complex.I * (t : ℂ) * (q : ℂ))

theorem norm_phase (t : ℝ) (q : ℤ) : ‖phase t q‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

/-- At fixed angle a common summable majorant for the nonnegative cell weights
and a uniform bound on the cell observables suffice, provided both have pointwise
limits and the limiting phased sum of weights is nonzero. -/
theorem weights_orders (t : ℝ) (w : ℕ → ℤ → ℝ) (W : ℤ → ℝ)
    (b : ℕ → ℤ → ℂ) (O : ℤ → ℂ) (g : ℤ → ℝ) (M : ℝ) (hg : Summable g)
    (hw : ∀ n q, 0 ≤ w n q ∧ w n q ≤ g q) (hb : ∀ n q, ‖b n q‖ ≤ M)
    (tw : ∀ q, Tendsto (fun n => w n q) atTop (𝓝 (W q)))
    (tb : ∀ q, Tendsto (fun n => b n q) atTop (𝓝 (O q)))
    (hne : (∑' q, (W q : ℂ) * phase t q) ≠ 0) :
    SameOrders (fun n q => b n q * ((w n q : ℂ) * phase t q))
      (fun n q => (w n q : ℂ) * phase t q)
      (fun q => O q * ((W q : ℂ) * phase t q)) (fun q => (W q : ℂ) * phase t q) := by
  have td (q : ℤ) : Tendsto (fun n => (w n q : ℂ) * phase t q) atTop (𝓝 ((W q : ℂ) * phase t q)) := ((Complex.continuous_ofReal.tendsto _).comp (tw q)).mul_const (phase t q)
  have hn (n : ℕ) (q : ℤ) : ‖(w n q : ℂ) * phase t q‖ = w n q := by
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw n q).1]
  apply dominated_orders _ _ _ _ (fun q => M * g q) g (hg.mul_left M) hg
    (fun q => (tb q).mul (td q)) td _ _ hne
  · intro n q
    rw [norm_mul, hn]
    exact mul_le_mul (hb n q) (hw n q).2 (hw n q).1 ((norm_nonneg _).trans (hb n q))
  · intro n q
    rw [hn]
    exact (hw n q).2

/-- A complex step profile with absolutely summable cell masses is integrable
on the real line. Its integral is the sum of those masses. -/
theorem step_integral (f : ℤ → ℂ) (hs : Summable fun q => ‖f q‖) :
    Integrable (fun x : ℝ => f ⌊x⌋) ∧ (∫ x : ℝ, f ⌊x⌋) = ∑' q, f q := by
  let c (q : ℤ) := Ico (q : ℝ) ((q : ℝ) + 1)
  have he (q : ℤ) : (fun x : ℝ => f ⌊x⌋) =ᵐ[volume.restrict (c q)] fun _ => f q :=
    (ae_restrict_iff' measurableSet_Ico).2 (.of_forall fun x hx => congrArg f (Int.floor_eq_iff.mpr hx))
  have hi (q : ℤ) : IntegrableOn (fun x : ℝ => f ⌊x⌋) (c q) := by
    exact (integrableOn_const (C := f q) (by simp [c, Real.volume_Ico])).congr (he q).symm
  have hn (q : ℤ) : (∫ x in c q, ‖f ⌊x⌋‖) = ‖f q‖ := by
    have eqnorm : (fun x : ℝ => ‖f ⌊x⌋‖) =ᵐ[volume.restrict (c q)] fun _ => ‖f q‖ :=
      (he q).fun_comp norm
    rw [integral_congr_ae eqnorm, setIntegral_const]
    simp [c, Real.volume_real_Ico]
  have hall := integrableOn_iUnion_of_summable_integral_norm hi (by simpa only [hn] using hs)
  rw [show (⋃ q, c q) = univ from T001_189.real_cells_partition.1, integrableOn_univ] at hall
  have hv (q : ℤ) : (∫ x in c q, f ⌊x⌋) = f q := by
    rw [integral_congr_ae (he q), setIntegral_const]
    simp [c, Real.volume_real_Ico]
  refine ⟨hall, ?_⟩
  have sums := T001_189.real_line_cell_sum hall
  change HasSum (fun q => ∫ x in c q, f ⌊x⌋) _ at sums
  simpa only [hv] using sums.tsum_eq.symm

/-- On open cells the Boltzmann density is the prescribed positive weight.
At every integer boundary the action has the assigned height H. -/
noncomputable def cellAction (H : ℝ) (w : ℤ → ℝ) (x : ℝ) : ℝ :=
  if x = (⌊x⌋ : ℝ) then H else -Real.log (w ⌊x⌋)

theorem boundary_height (H : ℕ → ℝ) (w : ℕ → ℤ → ℝ) (h : Tendsto H atTop atTop) (q : ℤ) :
    Tendsto (fun n => cellAction (H n) (w n) q) atTop atTop := by simpa [cellAction] using h

/-- For strictly positive cell weights in this piecewise measurable realization,
modifying the action at the integer boundaries gives precisely the prescribed weighted integral for each fixed height.
The observable is constant on each unit cell, and its weighted masses are summable. -/
theorem cellAction_integral (H t : ℝ) (w : ℤ → ℝ) (hw : ∀ q, 0 < w q)
    (b : ℤ → ℂ) (hs : Summable fun q => ‖b q * ((w q : ℂ) * phase t q)‖) :
    (∫ x : ℝ, b ⌊x⌋ * ((Real.exp (-cellAction H w x) : ℂ) * phase t ⌊x⌋)) =
      ∑' q, b q * ((w q : ℂ) * phase t q) := by
  have he : (∫ x : ℝ, b ⌊x⌋ * ((Real.exp (-cellAction H w x) : ℂ) * phase t ⌊x⌋)) =
      ∫ x : ℝ, b ⌊x⌋ * ((w ⌊x⌋ : ℂ) * phase t ⌊x⌋) := by
    apply T001_189.null_separator_integral volume (B := range (fun q : ℤ => (q : ℝ)))
      (Set.countable_range _ |>.measure_zero _)
    intro x hx
    have hne : x ≠ (⌊x⌋ : ℝ) := fun h => hx ⟨⌊x⌋, h.symm⟩
    simp [cellAction, hne, Real.exp_log (hw _)]
  exact he.trans (step_integral _ hs).2

/-- For strictly positive cell weights and the explicit action on the connected
line, each symmetric cell window has exactly its prescribed weighted integral. The boundary height may be chosen
independently at each volume. -/
theorem cellAction_cut (H t : ℝ) (w : ℤ → ℝ) (hw : ∀ q, 0 < w q)
    (b : ℤ → ℂ) (K : ℕ) :
    (∫ x in ⋃ q ∈ Finset.Icc (-(K : ℤ)) K, Ico (q : ℝ) ((q : ℝ)+1),
      b ⌊x⌋ * ((Real.exp (-cellAction H w x) : ℂ) * phase t ⌊x⌋)) =
      cut K (fun q => b q * ((w q : ℂ) * phase t q)) := by
  let c (q : ℤ) := Ico (q : ℝ) ((q : ℝ)+1)
  let m (q : ℤ) := b q * ((w q : ℂ) * phase t q)
  let f (x : ℝ) := b ⌊x⌋ * ((Real.exp (-cellAction H w x) : ℂ) * phase t ⌊x⌋)
  have he (q : ℤ) : f =ᵐ[volume.restrict (c q)] fun _ => m q := by
    have hz : volume (range (fun q : ℤ => (q : ℝ))) = 0 := (Set.countable_range _).measure_zero _
    have avoid (B : Set ℝ) (hB : volume B = 0) : ∀ᵐ x : ℝ, x ∉ B := by simpa [ae_iff] using hB
    have hn := avoid _ hz
    have hi : ∀ᵐ x ∂volume.restrict (c q), x ∈ c q := ae_restrict_mem measurableSet_Ico
    filter_upwards [ae_restrict_of_ae hn, hi] with x hx hcell
    have hf := Int.floor_eq_iff.mpr hcell
    have hboundary : x ≠ (q : ℝ) := fun h => hx ⟨q, h.symm⟩
    have hg : Real.exp (-cellAction H w x) = w q := by
      rw [cellAction, hf, if_neg hboundary, neg_neg, Real.exp_log (hw q)]
    change b ⌊x⌋ * ((Real.exp (-cellAction H w x) : ℂ) * phase t ⌊x⌋) = b q * ((w q : ℂ) * phase t q)
    rw [hg, hf]
  have hi (q : ℤ) : IntegrableOn f (c q) := by
    exact (integrableOn_const (C := m q) (by simp [c, Real.volume_Ico])).congr (he q).symm
  have hm (q : ℤ) : (∫ x in c q, f x) = m q := by
    rw [integral_congr_ae (he q), setIntegral_const]
    simp [c, Real.volume_real_Ico]
  change (∫ x in ⋃ q ∈ Finset.Icc (-(K : ℤ)) K, c q, f x) = cut K m
  rw [integral_biUnion_finset _ (fun _ _ => measurableSet_Ico)
    (fun i _ j _ hij => T001_189.real_cells_partition.2 hij) (fun q _ => hi q)]
  exact Finset.sum_congr rfl fun q _ => hm q

/-- An integrable density may vary within each cell. Its integral on a symmetric finite
union of cells and on the line are exactly the corresponding sums of cell masses. -/
theorem density_cell_sums (f : ℝ → ℂ) (hf : Integrable f) (mass : ℤ → ℂ)
    (hm : ∀ q : ℤ, (∫ x in Ico (q : ℝ) ((q : ℝ) + 1), f x) = mass q) (K : ℕ) :
    (∫ x, f x) = ∑' q, mass q ∧
    (∫ x in ⋃ q ∈ Finset.Icc (-(K : ℤ)) K, Ico (q : ℝ) ((q : ℝ) + 1), f x) = cut K mass := by
  constructor
  · simpa only [hm] using (T001_189.real_line_cell_sum hf).tsum_eq.symm
  · rw [integral_biUnion_finset _ (fun _ _ => measurableSet_Ico)
      (fun i _ j _ hij => T001_189.real_cells_partition.2 hij) (fun _ _ => hf.integrableOn)]
    simp only [hm, cut]

/-- At each volume, integrating numerator and denominator densities that are
integrable on the whole line and have prescribed cell moments gives the corresponding normalized sums on both domains. -/
theorem normalized_integrals (f d : ℝ → ℂ) (hf : Integrable f) (hd : Integrable d)
    (a w : ℤ → ℂ) (ha : ∀ q : ℤ, (∫ x in Ico (q : ℝ) ((q : ℝ)+1), f x) = a q)
    (hw : ∀ q : ℤ, (∫ x in Ico (q : ℝ) ((q : ℝ)+1), d x) = w q) (K : ℕ) :
    (∫ x, f x) / (∫ x, d x) = (∑' q, a q) / (∑' q, w q) ∧
    let U := ⋃ q ∈ Finset.Icc (-(K : ℤ)) K, Ico (q : ℝ) ((q : ℝ)+1)
    (∫ x in U, f x) / (∫ x in U, d x) = cut K a / cut K w := by
  obtain ⟨af, ac⟩ := density_cell_sums f hf a ha K
  obtain ⟨df, dc⟩ := density_cell_sums d hd w hw K
  exact ⟨congrArg₂ (· / ·) af df, congrArg₂ (· / ·) ac dc⟩

/-- A common nonzero factor, possibly different at every volume, cancels
from both the full and symmetrically truncated normalized sums. -/
theorem rescale_ratios (c : ℂ) (hc : c ≠ 0) (a d : ℤ → ℂ) (K : ℕ) :
    (∑' q, c * a q) / (∑' q, c * d q) = (∑' q, a q) / (∑' q, d q) ∧
    cut K (fun q => c * a q) / cut K (fun q => c * d q) = cut K a / cut K d := by
  constructor
  · simpa only [tsum_mul_left] using mul_div_mul_left (∑' q, a q) (∑' q, d q) hc
  · simpa only [cut, ← Finset.mul_sum] using mul_div_mul_left (cut K a) (cut K d) hc

end LeanHEP.Topics.StrongCP.Extensions.T001_217

open Filter Set
open scoped Topology BigOperators
namespace LeanHEP.Topics.StrongCP.Extensions.T001_217

def window (k : ℕ) := Finset.Icc (-(k : ℤ)) (k : ℤ)

theorem window_succ (k : ℕ) :
    window (k+1) = insert (-(k+1 : ℤ)) (insert (k+1 : ℤ) (window k)) := by
  ext q
  simp only [window, Nat.cast_add, Nat.cast_one, Finset.mem_Icc, Finset.mem_insert]
  omega

theorem sum_window_succ (f : ℤ → ℝ) (k : ℕ) :
    ∑ q ∈ window (k+1), f q = f (-(k+1 : ℤ)) + f (k+1 : ℤ) + ∑ q ∈ window k, f q := by
  rw [window_succ, Finset.sum_insert, Finset.sum_insert, add_assoc]
  · simp [window]
  · simp [window]; omega

theorem sum_window_tendsto {a : ℤ → ℝ} (ha : Summable a) :
    Tendsto (fun k : ℕ => ∑ q ∈ window k, a q) atTop (𝓝 (∑' q, a q)) := by
  apply ha.hasSum.comp
  change Tendsto window atTop atTop
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup Int.natAbs, fun k hk q hq => ?_⟩
  have h := (Finset.le_sup (f := Int.natAbs) hq).trans hk
  simp only [window, Finset.mem_Icc]
  omega

/-- For an antitone radial weight and nonpositive symmetric partial sums,
the weighted partial sum is at most the last weight times the unweighted sum. -/
theorem radial_prefix_le {a : ℤ → ℝ} {w : ℕ → ℝ} (hw : Antitone w)
    (ha : ∀ k, ∑ q ∈ window k, a q ≤ 0) (k : ℕ) :
    ∑ q ∈ window k, w q.natAbs * a q ≤ w k * ∑ q ∈ window k, a q := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    rw [sum_window_succ, sum_window_succ]
    have hm := mul_le_mul_of_nonpos_right (hw (Nat.le_succ k)) (ha k)
    simp only [Int.natAbs_neg, show ((k : ℤ)+1).natAbs = k+1 by omega]
    linarith

/-- If the large symmetric means are at most c, the symmetric partial sums
of b − c have a finite common upper bound. -/
theorem prefix_upper {b : ℤ → ℝ} {c : ℝ} (hc : ∀ᶠ k : ℕ in atTop,
    (∑ q ∈ window k, b q) / ((window k).card : ℝ) ≤ c) :
    ∃ C : ℝ, ∀ k, ∑ q ∈ window k, (b q - c) ≤ C := by
  have hb : ∀ᶠ k in atTop, ∑ q ∈ window k, (b q - c) ≤ 0 := by
    filter_upwards [hc] with k hk
    have hp : (0 : ℝ) < (window k).card := by
      exact_mod_cast Finset.card_pos.mpr (show (window k).Nonempty from ⟨0, by simp [window]⟩)
    have h := (div_le_iff₀ hp).mp hk
    simpa [Finset.sum_sub_distrib, nsmul_eq_mul, mul_comm, sub_nonpos] using h
  obtain ⟨C,hC⟩ := (show IsBoundedUnder (· ≤ ·) atTop (fun k => ∑ q ∈ window k, (b q-c)) from ⟨0,hb⟩).bddAbove_range
  exact ⟨C, fun k => hC (mem_range_self k)⟩

theorem radial_weighted_upper {b : ℤ → ℝ} {w : ℕ → ℝ} {c C : ℝ}
    (hw : Antitone w) (hpos : ∀ k, 0 ≤ w k) (hzero : w 0 = 1)
    (hs : Summable fun q : ℤ => w q.natAbs) (hb : Summable fun q : ℤ => w q.natAbs * b q)
    (hC : ∀ k, ∑ q ∈ window k, (b q - c) ≤ C) :
    (∑' q : ℤ, w q.natAbs * b q) ≤ c * (∑' q : ℤ, w q.natAbs) + C := by
  let a (q : ℤ) := b q - c - if q = 0 then C else 0
  have hpre (k : ℕ) : ∑ q ∈ window k, a q ≤ 0 := by
    simpa [a, Finset.sum_sub_distrib, window, sub_nonpos] using hC k
  have hneg (k : ℕ) := (radial_prefix_le hw hpre k).trans (mul_nonpos_of_nonneg_of_nonpos (hpos k) (hpre k))
  have hform (q : ℤ) : w q.natAbs * a q = w q.natAbs * b q - c * w q.natAbs -
      (if q = 0 then C else 0) := by
    by_cases h : q = 0
    · simp [a, h, hzero]
    · simp [a, h]; ring
  have hz : Summable (fun q : ℤ => if q = 0 then C else 0) := by
    apply summable_of_ne_finset_zero (s := ({0} : Finset ℤ))
    intro q hq
    have h : q ≠ 0 := by simpa only [Finset.mem_singleton] using hq
    simp [h]
  have hall := (hb.sub (hs.mul_left c)).sub hz
  have ht := sum_window_tendsto hall
  have hsum : (∑' q : ℤ, (w q.natAbs * b q - c * w q.natAbs - (if q=0 then C else 0))) ≤ 0 :=
    le_of_tendsto ht (.of_forall fun k => by simpa only [hform] using hneg k)
  rw [(hb.sub (hs.mul_left c)).tsum_sub hz, hb.tsum_sub (hs.mul_left c), tsum_mul_left] at hsum
  simp only [tsum_ite_eq, sub_nonpos] at hsum
  linarith

/-- For nonnegative decreasing radial weights of height one, symmetric Cesàro
convergence implies convergence of the normalized weighted means if the mass diverges.
Summability of the weights and of the weighted observable is required eventually. -/
theorem radial_mean_of_symmetric_mean (b : ℤ → ℝ) (w : ℕ → ℕ → ℝ) (L : ℝ)
    (hmean : Tendsto (fun k : ℕ => (∑ q ∈ window k, b q) / ((window k).card : ℝ)) atTop (𝓝 L))
    (hreg : ∀ᶠ n in atTop, Antitone (w n) ∧ (∀ k, 0 ≤ w n k) ∧ w n 0 = 1 ∧
      Summable (fun q : ℤ => w n q.natAbs) ∧ Summable (fun q : ℤ => w n q.natAbs * b q))
    (hmass : Tendsto (fun n => ∑' q : ℤ, w n q.natAbs) atTop atTop) :
    Tendsto (fun n => (∑' q : ℤ, w n q.natAbs * b q) / (∑' q : ℤ, w n q.natAbs)) atTop (𝓝 L) := by
  let Z (n : ℕ) := ∑' q : ℤ, w n q.natAbs
  have upper (f : ℤ → ℝ) (l a : ℝ) (hla : l < a)
      (hm : Tendsto (fun k : ℕ => (∑ q ∈ window k, f q) / ((window k).card : ℝ)) atTop (𝓝 l))
      (hs : ∀ᶠ n in atTop, Summable (fun q : ℤ => w n q.natAbs * f q)) :
      ∀ᶠ n in atTop, (∑' q : ℤ, w n q.natAbs * f q) / Z n < a := by
    obtain ⟨c,hlc,hca⟩ := exists_between hla
    obtain ⟨C,hC⟩ := prefix_upper ((hm.eventually (Iio_mem_nhds hlc)).mono fun _ h => le_of_lt h)
    have hsmall : Tendsto (fun n => C / Z n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hmass
    filter_upwards [hreg, hs, hmass.eventually_gt_atTop 0,
      hsmall.eventually (Iio_mem_nhds (sub_pos.mpr hca))] with n hn hsf hz he
    have hu := radial_weighted_upper hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hsf hC
    change 0 < Z n at hz
    change (∑' q : ℤ, w n q.natAbs * f q) ≤ c * Z n + C at hu
    apply (div_lt_iff₀ hz).2
    have herr := (div_lt_iff₀ hz).mp he
    linarith
  apply tendsto_order.2
  constructor
  · intro a ha
    have hm : Tendsto (fun k : ℕ => (∑ q ∈ window k, -b q) / ((window k).card : ℝ)) atTop (𝓝 (-L)) := by
      simpa only [Finset.sum_neg_distrib, neg_div] using hmean.neg
    have h := upper (fun q => -b q) (-L) (-a) (neg_lt_neg ha) hm
      (hreg.mono fun n hn => by simpa only [mul_neg] using hn.2.2.2.2.neg)
    simpa only [mul_neg, tsum_neg, neg_div, neg_lt_neg_iff, Z] using h
  · intro a ha
    exact upper b L a ha hmean (hreg.mono fun _ hn => hn.2.2.2.2)

end LeanHEP.Topics.StrongCP.Extensions.T001_217

namespace LeanHEP.Topics.StrongCP.Extensions.T001_217

noncomputable section

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_166

/-- Gaussian charge weight at positive integer volume. -/
def gaussianWeight (V : ℕ) (q : ℤ) : ℝ :=
  Real.exp (-(q : ℝ)^2 / (2 * V))

/-- The Fourier-weighted charge sector. -/
def gaussianSector (V : ℕ) (t : ℝ) (q : ℤ) : ℂ :=
  gaussianWeight V q * Complex.exp (Complex.I * (t : ℂ) * (q : ℂ))

/-- Gaussian observable sum in the symmetric charge window. -/
def gaussianCutoff (V K : ℕ) (t : ℝ) (b : ℤ → ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (b q : ℂ) * gaussianSector V t q

/-- Full Gaussian observable sum. -/
def gaussianFull (V : ℕ) (t : ℝ) (b : ℤ → ℝ) : ℂ :=
  ∑' q : ℤ, (b q : ℂ) * gaussianSector V t q

theorem gaussianSector_summable {V : ℕ} (hV : 1 ≤ V) (t : ℝ) :
    Summable (gaussianSector V t) := by
  have hp : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  apply Summable.of_norm
  refine (summable_exp_neg_mul_int_sq (by positivity : 0 < 1 / (2 * (V : ℝ)))).congr fun q => ?_
  unfold gaussianSector gaussianWeight
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    show Complex.I * (t : ℂ) * (q : ℂ) = ((t * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  congr 1
  ring

theorem gaussianCutoff_tendsto_full {V : ℕ} (hV : 1 ≤ V) (t : ℝ)
    (b : ℤ → ℝ) {M : ℝ} (hb : ∀ q, |b q| ≤ M) :
    Tendsto (fun K => gaussianCutoff V K t b) atTop (𝓝 (gaussianFull V t b)) := by
  apply tendsto_sum_Icc_of_summable
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((gaussianSector_summable hV t).norm.mul_left M)
  · intro q
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb q) (norm_nonneg _)

theorem gaussianWeight_tendsto_one (q : ℤ) :
    Tendsto (fun V => gaussianWeight V q) atTop (𝓝 1) := by
  have h : Tendsto (fun V : ℕ => (-(q : ℝ)^2 / 2) / V) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := Real.continuous_exp.continuousAt.tendsto.comp h
  simpa [gaussianWeight, Function.comp_def, div_div, mul_comm] using he

theorem gaussianCutoff_tendsto_fourier (K : ℕ) (t : ℝ) (b : ℤ → ℝ) :
    Tendsto (fun V => gaussianCutoff V K t b) atTop
      (𝓝 (∑ q ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (b q : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (q : ℂ)))) := by
  apply tendsto_finset_sum_complex
  intro q _
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (gaussianWeight_tendsto_one q)
  simpa [gaussianSector, Function.comp_def] using
    (h.mul_const (Complex.exp (Complex.I * (t : ℂ) * (q : ℂ)))).const_mul (b q : ℂ)

def gaussianBeta : ℝ := 1 / (4 * Real.pi ^ 2)
theorem gaussianBeta_pos : 0 < gaussianBeta := by unfold gaussianBeta; positivity

theorem gaussianWeight_eq_rotor {V : ℕ} (hV : 1 ≤ V) (q : ℤ) :
    gaussianWeight V q = rotorWeight gaussianBeta V q / rotorWeight gaussianBeta V 0 := by
  rw [rotorWeight_ratio gaussianBeta_pos hV]
  unfold gaussianWeight gaussianBeta
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

/-- At positive integer volumes, Poisson summation expresses the full Fourier
denominator as a positive trace divided by the positive central rotor weight. -/
theorem gaussianFull_one_eq_trace {V : ℕ} (hV : 1 ≤ V) (t : ℝ) :
    gaussianFull V t (fun _ => 1) =
      ((ZPer gaussianBeta t V / rotorWeight gaussianBeta V 0 : ℝ) : ℂ) := by
  unfold gaussianFull gaussianSector
  simp only [Complex.ofReal_one, one_mul]
  rw [Complex.ofReal_div, ZPer_eq_tsum_sectors gaussianBeta_pos hV t, ← tsum_div_const]
  apply tsum_congr
  intro q
  rw [gaussianWeight_eq_rotor hV q, Complex.ofReal_div]
  ring

theorem gaussianFull_one_pos {V : ℕ} (hV : 1 ≤ V) (t : ℝ) :
    0 < (gaussianFull V t (fun _ => 1)).re := by
  rw [gaussianFull_one_eq_trace hV, Complex.ofReal_re]
  exact div_pos (ZPer_pos gaussianBeta_pos _ hV) (rotorWeight_pos gaussianBeta_pos hV _)

theorem gaussianRatio_tendsto_full {V : ℕ} (hV : 1 ≤ V) (t : ℝ)
    (b : ℤ → ℝ) {M : ℝ} (hb : ∀ q, |b q| ≤ M) :
    Tendsto (fun K => gaussianCutoff V K t b / gaussianCutoff V K t (fun _ => 1)) atTop
      (𝓝 (gaussianFull V t b / gaussianFull V t (fun _ => 1))) := by
  apply (gaussianCutoff_tendsto_full hV t b hb).div
    (gaussianCutoff_tendsto_full hV t (fun _ => 1) (M := 1) (by simp))
  intro hz
  have := gaussianFull_one_pos hV t
  simp [hz] at this

/-- A fixed bounded observable with support at charges zero and ±1. -/
def gaussianWitness (q : ℤ) : ℝ :=
  if q = 0 then 2 else if q = 1 ∨ q = -1 then 1 else 0

theorem gaussianWitness_bound (q : ℤ) : |gaussianWitness q| ≤ 2 := by
  unfold gaussianWitness
  split_ifs <;> norm_num

theorem gaussianWitness_off (q : ℤ) (hq : q ∉ ({0, 1, -1} : Finset ℤ)) :
    gaussianWitness q = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  simp [gaussianWitness, hq.1, hq.2.1, hq.2.2]

theorem gaussianWitness_full_pi (V : ℕ) :
    gaussianFull V Real.pi gaussianWitness =
      ((2 * (1 - Real.exp (-1 / (2 * (V : ℝ)))) : ℝ) : ℂ) := by
  unfold gaussianFull
  rw [tsum_eq_sum (s := ({0, 1, -1} : Finset ℤ)) (fun q hq => by
    rw [gaussianWitness_off q hq]; simp)]
  have he : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  norm_num [gaussianWitness, gaussianSector, gaussianWeight, he, Complex.exp_neg]
  ring

theorem gaussianWitness_cutoff_pi {K : ℕ} (hK : 1 ≤ K) (V : ℕ) :
    gaussianCutoff V K Real.pi gaussianWitness = gaussianFull V Real.pi gaussianWitness := by
  unfold gaussianCutoff gaussianFull
  symm
  apply tsum_eq_sum
  intro q hq
  have hout : q ∉ ({0, 1, -1} : Finset ℤ) := by
    simp only [Finset.mem_Icc, not_and] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  simp [gaussianWitness_off q hout]

theorem gaussianCutoff_one_pi_tendsto (K : ℕ) :
    Tendsto (fun V => gaussianCutoff V K Real.pi (fun _ => 1)) atTop (𝓝 ((-1 : ℂ)^K)) := by
  have h := gaussianCutoff_tendsto_fourier K Real.pi (fun _ => 1)
  have he := sin_mul_dirichletKernel K Real.pi
  rw [show ((K : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + K * Real.pi by ring,
    Real.sin_add_nat_mul_pi, Real.sin_pi_div_two] at he
  have hd : dirichletKernel K Real.pi = (-1 : ℂ)^K := by simpa using he
  rw [← hd]
  simpa [dirichletKernel] using h

theorem gaussianCutoff_ratio_pi_tendsto_zero {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun V => gaussianCutoff V K Real.pi gaussianWitness /
      gaussianCutoff V K Real.pi (fun _ => 1)) atTop (𝓝 0) := by
  have hn : Tendsto (fun V => gaussianCutoff V K Real.pi gaussianWitness) atTop (𝓝 0) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.sub (gaussianWeight_tendsto_one 1)).const_mul 2 : Tendsto
        (fun V => 2 * (1 - gaussianWeight V 1)) atTop (𝓝 (2 * (1 - 1))))
    simpa [gaussianWitness_cutoff_pi hK, gaussianWitness_full_pi, gaussianWeight,
      Function.comp_def] using hc
  rw [← zero_div ((-1 : ℂ)^K)]
  exact hn.div (gaussianCutoff_one_pi_tendsto K) (pow_ne_zero K (by norm_num))

/-- At angle π, the real numerator times the volume tends to one. -/
theorem gaussianWitness_scaled_numerator :
    Tendsto (fun V : ℕ => (V : ℝ) * (gaussianFull V Real.pi gaussianWitness).re) atTop (𝓝 1) := by
  simp only [gaussianWitness_full_pi, Complex.ofReal_re]
  have h := (tendsto_mul_exp_sub_one_atTop (1/2)).const_mul (-2)
  convert h using 1
  · funext V
    rw [show -(1 / 2 : ℝ) / V = -1 / (2 * V) by ring]
    ring
  · norm_num

/-- Decay coefficient in the dual Gaussian. -/
def gaussianGap (t : ℝ) : ℝ := (1 / (2 * gaussianBeta)) * (t / (2 * Real.pi))^2

theorem gaussian_den_factor {V : ℕ} (hV : 1 ≤ V) (t : ℝ) :
    (gaussianFull V t (fun _ => 1)).re =
      (ZPer gaussianBeta t V / (rotorEig gaussianBeta t 0)^V) *
        (Real.sqrt (V : ℝ) * Real.exp (-gaussianGap t * V)) /
        Real.sqrt (2 * Real.pi * gaussianBeta) := by
  have hp : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  have hc : 0 < 2 * Real.pi * gaussianBeta := by
    have := gaussianBeta_pos
    positivity
  have he : rotorEig gaussianBeta t 0 =
      1 / Real.sqrt (2 * Real.pi * gaussianBeta) * Real.exp (-gaussianGap t) := by
    simp [rotorEig, gaussianGap, neg_mul]
  rw [gaussianFull_one_eq_trace hV, Complex.ofReal_re, he,
    show -gaussianGap t * (V : ℝ) = (V : ℝ) * (-gaussianGap t) by ring, Real.exp_natCast_mul]
  simp only [rotorWeight, sq, mul_zero, Real.exp_zero, mul_one, Real.sqrt_div hc.le, mul_pow]
  field_simp [(Real.sqrt_pos.mpr hp).ne', (Real.sqrt_pos.mpr hc).ne', (Real.exp_pos _).ne']


theorem gaussian_scaled_den_from_trace {t L : ℝ} (ht : t ≠ 0)
    (htrace : Tendsto (fun V : ℕ => ZPer gaussianBeta t V / (rotorEig gaussianBeta t 0)^V)
      atTop (𝓝 L)) :
    Tendsto (fun V : ℕ => (V : ℝ) * (gaussianFull V t (fun _ => 1)).re) atTop (𝓝 0) := by
  have hg : 0 < gaussianGap t := by
    unfold gaussianGap
    exact mul_pos (by have := gaussianBeta_pos; positivity)
      (sq_pos_of_ne_zero (div_ne_zero ht (by positivity)))
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 + 1/2) (gaussianGap t) hg).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs : Tendsto (fun V : ℕ => (V : ℝ) * Real.sqrt (V : ℝ) * Real.exp (-gaussianGap t * V))
      atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with V hV
    have hp : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
    simp [Real.rpow_add hp, Real.sqrt_eq_rpow]
  have hh := (htrace.mul hs).div_const (Real.sqrt (2 * Real.pi * gaussianBeta))
  simp only [mul_zero, zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with V hV
  rw [gaussian_den_factor hV]
  ring

/-- At every nonzero frequency inside the principal interval, the full Gaussian
denominator decays faster than `1/V`. -/
theorem gaussian_scaled_den_interior {t : ℝ} (ht : t ≠ 0)
    (hlo : -Real.pi < t) (hhi : t < Real.pi) :
    Tendsto (fun V : ℕ => (V : ℝ) * (gaussianFull V t (fun _ => 1)).re) atTop (𝓝 0) :=
  gaussian_scaled_den_from_trace ht (tendsto_ZPer_div_eig0 gaussianBeta_pos hlo hhi)

/-- At π, the volume times the real denominator tends to zero. -/
theorem gaussian_scaled_den_pi :
    Tendsto (fun V : ℕ => (V : ℝ) * (gaussianFull V Real.pi (fun _ => 1)).re) atTop (𝓝 0) :=
  gaussian_scaled_den_from_trace Real.pi_ne_zero (tendsto_ZPer_div_eig0_pi gaussianBeta_pos)

/-- Summing all charges before the volume limit gives an unbounded real ratio at π. -/
theorem gaussianFull_ratio_pi_tendsto_atTop :
    Tendsto (fun V => (gaussianFull V Real.pi gaussianWitness /
      gaussianFull V Real.pi (fun _ => 1)).re) atTop atTop := by
  have hd : Tendsto (fun V : ℕ => (V : ℝ) * (gaussianFull V Real.pi (fun _ => 1)).re)
      atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ gaussian_scaled_den_pi ?_
    filter_upwards [eventually_ge_atTop 1] with V hV
    have hv : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
    exact mul_pos hv (gaussianFull_one_pos hV _)
  have h := gaussianWitness_scaled_numerator.pos_mul_atTop zero_lt_one hd.inv_tendsto_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with V hV
  have hv : (V : ℝ) ≠ 0 := by exact_mod_cast (by omega : V ≠ 0)
  simp only [Pi.inv_apply, gaussianWitness_full_pi, gaussianFull_one_eq_trace hV]
  rw [← Complex.ofReal_div]
  simp only [Complex.ofReal_re, ← div_eq_mul_inv]
  exact mul_div_mul_left _ _ hv

/-- Gaussian charge weight as a function of distance from the central cell. -/
def radialWeight (V k : ℕ) : ℝ := Real.exp (-(k : ℝ)^2 / (2 * V))

theorem gaussianWeight_radial (V : ℕ) (q : ℤ) :
    gaussianWeight V q = radialWeight V q.natAbs := by
  simp [gaussianWeight, radialWeight, Nat.cast_natAbs, sq_abs]

theorem radialWeight_antitone {V : ℕ} (hV : 1 ≤ V) : Antitone (radialWeight V) := by
  intro k j hkj
  have hp : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hk : (k : ℝ) ≤ j := by exact_mod_cast hkj
  exact neg_le_neg (pow_le_pow_left₀ (by positivity) hk 2)

theorem radialWeight_pos (V k : ℕ) : 0 < radialWeight V k := Real.exp_pos _

@[simp] theorem radialWeight_zero (V : ℕ) : radialWeight V 0 = 1 := by simp [radialWeight]

theorem gaussianWeight_summable {V : ℕ} (hV : 1 ≤ V) : Summable (gaussianWeight V) := by
  have hp : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  refine (summable_exp_neg_mul_int_sq (by positivity : 0 < 1 / (2 * (V : ℝ)))).congr fun q => ?_
  unfold gaussianWeight
  congr 1
  ring

/-- At trivial phase the full complex sum is the cast of the ordinary real sum. -/
theorem gaussianFull_zero (V : ℕ) (b : ℤ → ℝ) :
    gaussianFull V 0 b = ((∑' q, b q * gaussianWeight V q : ℝ) : ℂ) := by
  simp [gaussianFull, gaussianSector, Complex.ofReal_tsum]

theorem gaussianCutoff_zero (V K : ℕ) (b : ℤ → ℝ) :
    gaussianCutoff V K 0 b =
      ((∑ q ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), b q * gaussianWeight V q : ℝ) : ℂ) := by
  simp [gaussianCutoff, gaussianSector]

theorem gaussianFull_ratio_zero (V : ℕ) (b : ℤ → ℝ) :
    gaussianFull V 0 b / gaussianFull V 0 (fun _ => 1) =
      (((∑' q, b q * gaussianWeight V q) / (∑' q, gaussianWeight V q) : ℝ) : ℂ) := by
  simp [gaussianFull_zero]

theorem gaussianCutoff_ratio_zero (V K : ℕ) (b : ℤ → ℝ) :
    gaussianCutoff V K 0 b / gaussianCutoff V K 0 (fun _ => 1) =
      (((∑ q ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), b q * gaussianWeight V q) /
        (∑ q ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), gaussianWeight V q) : ℝ) : ℂ) := by
  simp [gaussianCutoff_zero]

/-- At trivial phase the full Gaussian normalization diverges with the volume. -/
theorem gaussianMass_tendsto_atTop :
    Tendsto (fun V : ℕ => ∑' q, gaussianWeight V q) atTop atTop := by
  have htr := tendsto_ZPer_div_eig0 gaussianBeta_pos
    (by linarith [Real.pi_pos] : -Real.pi < 0) Real.pi_pos
  have hc : 0 < Real.sqrt (2 * Real.pi * gaussianBeta) := by
    have := gaussianBeta_pos
    positivity
  have h := (htr.pos_mul_atTop zero_lt_one
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).atTop_div_const hc
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with V hV
  have he := gaussian_den_factor hV 0
  simpa [gaussianFull_zero, gaussianGap, Function.comp_def] using he.symm

/-- Shifting the angle by any integer number of turns leaves every sector unchanged. -/
theorem gaussianSector_add_turns (V : ℕ) (t : ℝ) (q k : ℤ) :
    gaussianSector V (t + (k : ℝ) * (2 * Real.pi)) q = gaussianSector V t q := by
  unfold gaussianSector
  have he : Complex.I * ((t + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * (q : ℂ) =
      Complex.I * (t : ℂ) * (q : ℂ) + ((k * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem gaussianFull_add_turns (V : ℕ) (t : ℝ) (b : ℤ → ℝ) (k : ℤ) :
    gaussianFull V (t + (k : ℝ) * (2 * Real.pi)) b = gaussianFull V t b := by
  simp [gaussianFull, gaussianSector_add_turns]

theorem gaussianCutoff_add_turns (V K : ℕ) (t : ℝ) (b : ℤ → ℝ) (k : ℤ) :
    gaussianCutoff V K (t + (k : ℝ) * (2 * Real.pi)) b = gaussianCutoff V K t b := by
  simp [gaussianCutoff, gaussianSector_add_turns]

/-- At every nontrivial phase modulo (2π), the full denominator is `o(1/V)`. -/
theorem gaussian_scaled_den_nontrivial {t : ℝ} (ht : ∀ k : ℤ, t ≠ k * (2 * Real.pi)) :
    Tendsto (fun V : ℕ => (V : ℝ) * (gaussianFull V t (fun _ => 1)).re) atTop (𝓝 0) := by
  have hp : 0 < 2 * Real.pi := by positivity
  let s := toIocMod hp (-Real.pi) t
  obtain ⟨hs, k, hk⟩ := (toIocMod_eq_iff hp).mp (rfl : toIocMod hp (-Real.pi) t = s)
  rw [zsmul_eq_mul] at hk
  change t = s + (k : ℝ) * (2 * Real.pi) at hk
  have hs0 : s ≠ 0 := by
    intro hz
    exact ht k (by simpa [hz] using hk)
  have hhi : s ≤ Real.pi := by linarith [hs.2]
  have hslim : Tendsto (fun V : ℕ => (V : ℝ) * (gaussianFull V s (fun _ => 1)).re)
      atTop (𝓝 0) := by
    rcases hhi.lt_or_eq with hi | he
    · exact gaussian_scaled_den_interior hs0 hs.1 hi
    · rw [he]
      exact gaussian_scaled_den_pi
  refine hslim.congr' (.of_forall fun V => ?_)
  have he : gaussianFull V t (fun _ => 1) = gaussianFull V s (fun _ => 1) :=
    (congrArg (fun x => gaussianFull V x (fun _ => 1)) hk).trans
      (gaussianFull_add_turns V s _ k)
  exact congrArg (fun z : ℂ => (V : ℝ) * z.re) he.symm

/-- Indicator of the central cell. Its full numerator is one at every angle. -/
def centralCell (q : ℤ) : ℝ := if q = 0 then 1 else 0

theorem centralCell_bounded (q : ℤ) : |centralCell q| ≤ 1 := by
  unfold centralCell
  split_ifs <;> norm_num

theorem gaussianFull_centralCell (V : ℕ) (t : ℝ) : gaussianFull V t centralCell = 1 := by
  unfold gaussianFull
  rw [tsum_eq_single 0 (fun q hq => by simp [centralCell, hq])]
  simp [centralCell, gaussianSector, gaussianWeight]

/-- Every nontrivial phase admits a fixed bounded observable with divergent full
normalized expectation. Its numerator is one. At positive integer volumes
the denominator is positive and tends to zero as the volume grows. -/
theorem gaussianFull_centralCell_nontrivial {t : ℝ} (ht : ∀ k : ℤ, t ≠ k * (2 * Real.pi)) :
    Tendsto (fun V => (gaussianFull V t centralCell / gaussianFull V t (fun _ => 1)).re)
      atTop atTop := by
  have hd : Tendsto (fun V => (gaussianFull V t (fun _ => 1)).re) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h := (gaussian_scaled_den_nontrivial ht).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with V hV
      have hv : (V : ℝ) ≠ 0 := by exact_mod_cast (by omega : V ≠ 0)
      exact mul_div_cancel_left₀ _ hv
    · filter_upwards [eventually_ge_atTop 1] with V hV
      exact gaussianFull_one_pos hV t
  refine hd.inv_tendsto_nhdsGT_zero.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with V hV
  simp only [Pi.inv_apply, gaussianFull_centralCell, gaussianFull_one_eq_trace hV,
    one_div, ← Complex.ofReal_inv, Complex.ofReal_re]

/-- The volume-first limit of the truncated Gaussian denominator is the Dirichlet kernel. -/
theorem gaussianCutoff_dirichlet (K : ℕ) (t : ℝ) :
    Tendsto (fun V => gaussianCutoff V K t (fun _ => 1)) atTop (𝓝 (dirichletKernel K t)) := by
  simpa [dirichletKernel] using gaussianCutoff_tendsto_fourier K t (fun _ => 1)

/-- At the Dirichlet zeros, the fixed-cutoff volume limit of the denominator is zero. -/
theorem gaussianCutoff_dirichlet_root {K j : ℕ} (hK : 1 ≤ K) (hj : 1 ≤ j) (hmax : j ≤ 2*K) :
    Tendsto (fun V => gaussianCutoff V K (2 * Real.pi * j / (2 * K + 1)) (fun _ => 1))
      atTop (𝓝 0) := by
  rw [← (dirichlet_at_root hK hj hmax).1]
  exact gaussianCutoff_dirichlet _ _

end
end LeanHEP.Topics.StrongCP.Extensions.T001_217

namespace LeanHEP.Topics.StrongCP.Extensions.T001_217

noncomputable section
open Filter
open scoped Topology BigOperators

theorem gaussianWeighted_summable {V : ℕ} (hV : 1 ≤ V) (b : ℤ → ℝ)
    {M : ℝ} (hb : ∀ q, |b q| ≤ M) :
    Summable fun q : ℤ => gaussianWeight V q * b q := by
  apply ((gaussianWeight_summable hV).mul_right M).of_norm_bounded
  intro q
  have hw : 0 ≤ gaussianWeight V q := (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hb q) hw

theorem gaussianFull_ratio_tendsto_mean (b : ℤ → ℝ) {M L : ℝ} (hb : ∀ q, |b q| ≤ M)
    (hmean : Tendsto (fun K : ℕ => (∑ q ∈ window K, b q) / ((window K).card : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun V => gaussianFull V 0 b / gaussianFull V 0 (fun _ => 1)) atTop (𝓝 (L : ℂ)) := by
  have hm := radial_mean_of_symmetric_mean b radialWeight L hmean (by
    filter_upwards [eventually_ge_atTop 1] with V hV
    refine ⟨radialWeight_antitone hV, fun k => (radialWeight_pos V k).le, radialWeight_zero V, ?_, ?_⟩
    · simpa only [← gaussianWeight_radial] using gaussianWeight_summable hV
    · simpa only [← gaussianWeight_radial] using gaussianWeighted_summable hV b hb)
    (by simpa only [← gaussianWeight_radial] using gaussianMass_tendsto_atTop)
  have hc := (Complex.continuous_ofReal.tendsto L).comp hm
  simpa only [Function.comp_def, gaussianFull_ratio_zero, ← gaussianWeight_radial,
    mul_comm (b _) (gaussianWeight _ _)] using hc

theorem gaussianCutoff_one_zero_pos (V K : ℕ) :
    0 < (gaussianCutoff V K 0 (fun _ => 1)).re := by
  rw [gaussianCutoff_zero, Complex.ofReal_re]
  simp only [one_mul]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, by simp⟩

theorem gaussianCutoff_ratio_tendsto_mean (K : ℕ) (b : ℤ → ℝ) :
    Tendsto (fun V => gaussianCutoff V K 0 b / gaussianCutoff V K 0 (fun _ => 1)) atTop
      (𝓝 (((∑ q ∈ window K, b q) / ((window K).card : ℝ) : ℝ) : ℂ)) := by
  have hnum : Tendsto (fun V => gaussianCutoff V K 0 b) atTop
      (𝓝 ((∑ q ∈ window K, b q : ℝ) : ℂ)) := by
    simpa [window] using gaussianCutoff_tendsto_fourier K 0 b
  have hden : Tendsto (fun V => gaussianCutoff V K 0 (fun _ => 1)) atTop
      (𝓝 ((window K).card : ℂ)) := by
    simpa [window] using gaussianCutoff_tendsto_fourier K 0 (fun _ => 1)
  have hk : (window K).card ≠ 0 := Finset.card_ne_zero.mpr ⟨0, by simp [window]⟩
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  exact hnum.div hden (by exact_mod_cast hk)

/-- At any trivial phase, both orders give the symmetric Cesàro mean of a bounded
real cell observable whenever that mean exists. The full denominator is positive at
each positive volume, and the finite denominator is positive in every cutoff window. -/
theorem gaussian_orders_trivial_phase (k : ℤ) (b : ℤ → ℝ) {M L : ℝ}
    (hb : ∀ q, |b q| ≤ M)
    (hmean : Tendsto (fun K : ℕ => (∑ q ∈ window K, b q) / ((window K).card : ℝ)) atTop (𝓝 L)) :
    let t := (k : ℝ) * (2 * Real.pi)
    let m := fun K : ℕ => (((∑ q ∈ window K, b q) / ((window K).card : ℝ) : ℝ) : ℂ)
    (∀ V, 1 ≤ V → 0 < (gaussianFull V t (fun _ => 1)).re) ∧
    (∀ V K, 0 < (gaussianCutoff V K t (fun _ => 1)).re) ∧
    (∀ V, 1 ≤ V → Tendsto (fun K => gaussianCutoff V K t b / gaussianCutoff V K t (fun _ => 1))
      atTop (𝓝 (gaussianFull V t b / gaussianFull V t (fun _ => 1)))) ∧
    Tendsto (fun V => gaussianFull V t b / gaussianFull V t (fun _ => 1)) atTop (𝓝 (L : ℂ)) ∧
    (∀ K, Tendsto (fun V => gaussianCutoff V K t b / gaussianCutoff V K t (fun _ => 1))
      atTop (𝓝 (m K))) ∧ Tendsto m atTop (𝓝 (L : ℂ)) := by
  dsimp only
  have hf (V : ℕ) (c : ℤ → ℝ) :
      gaussianFull V ((k : ℝ) * (2 * Real.pi)) c = gaussianFull V 0 c := by
    simpa only [zero_add] using gaussianFull_add_turns V 0 c k
  have hc (V K : ℕ) (c : ℤ → ℝ) :
      gaussianCutoff V K ((k : ℝ) * (2 * Real.pi)) c = gaussianCutoff V K 0 c := by
    simpa only [zero_add] using gaussianCutoff_add_turns V K 0 c k
  simp only [hf, hc]
  exact ⟨fun _ hV => gaussianFull_one_pos hV _, gaussianCutoff_one_zero_pos,
    fun _ hV => gaussianRatio_tendsto_full hV 0 b hb, gaussianFull_ratio_tendsto_mean b hb hmean,
    fun K => gaussianCutoff_ratio_tendsto_mean K b, (Complex.continuous_ofReal.tendsto L).comp hmean⟩

end
end LeanHEP.Topics.StrongCP.Extensions.T001_217

namespace LeanHEP.Topics.StrongCP.Extensions.T001_217
open Filter
open scoped Topology BigOperators

/-- A fixed-width positive Gaussian with an additional central weight that tends to zero.
A single summable sequence bounds the weights at every volume. -/
def tightWeight (n : ℕ) (q : ℤ) : ℝ :=
  gaussianWeight 1 q + if q = 0 then (1/2 : ℝ)^n else 0

theorem tightWeight_pos (n : ℕ) (q : ℤ) : 0 < tightWeight n q := by
  unfold tightWeight gaussianWeight
  exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (by split_ifs <;> positivity)

/-- For a fixed bounded complex observable this strictly positive, uniformly
dominated family gives both orders for every real angle. -/
theorem tightWeight_orders (t : ℝ) (b : ℤ → ℂ) {M : ℝ} (hb : ∀ q, ‖b q‖ ≤ M) :
    SameOrders (fun n q => b q * ((tightWeight n q : ℂ) * phase t q))
      (fun n q => (tightWeight n q : ℂ) * phase t q)
      (fun q => b q * ((gaussianWeight 1 q : ℂ) * phase t q))
      (fun q => (gaussianWeight 1 q : ℂ) * phase t q) := by
  let spike (q : ℤ) : ℝ := if q = 0 then 1 else 0
  have hs : Summable spike := by
    apply summable_of_ne_finset_zero (s := ({0} : Finset ℤ))
    intro q hq
    have h : q ≠ 0 := by simpa only [Finset.mem_singleton] using hq
    simp [spike, h]
  apply weights_orders t tightWeight (gaussianWeight 1) (fun _ => b) b
    (fun q => gaussianWeight 1 q + spike q) M ((gaussianWeight_summable le_rfl).add hs)
  · intro n q
    refine ⟨(tightWeight_pos n q).le, ?_⟩
    unfold tightWeight
    apply add_le_add (le_refl _)
    by_cases h : q = 0
    · simpa only [h, spike, ↓reduceIte] using (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) : (1/2:ℝ)^n ≤ 1)
    · simp [h, spike]
  · exact fun _ => hb
  · intro q
    by_cases h : q = 0
    · have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
      simpa [tightWeight, h] using hp.const_add (gaussianWeight 1 0)
    · simp [tightWeight, h]
  · exact fun _ => tendsto_const_nhds
  · have hpos := gaussianFull_one_pos (V := 1) le_rfl t
    intro hz
    have he : gaussianFull 1 t (fun _ => 1) = 0 := by
      simpa only [gaussianFull, gaussianSector, phase, Complex.ofReal_one, one_mul] using hz
    simp [he] at hpos

def weights_orders_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_217.weights_orders"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 227, lineEnd := 227 }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def boundary_height_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_217.boundary_height"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 251, lineEnd := 251 }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def cellAction_cut_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-21"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_217.cellAction_cut"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 246, lineEnd := 246, latexLabel := some "fig:contours" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def gaussianFull_ratio_pi_tendsto_atTop_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-22"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_217.gaussianFull_ratio_pi_tendsto_atTop"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 253, lineEnd := 253 }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_217
