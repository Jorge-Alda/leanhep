import LeanHEP.Topics.StrongCP.Extensions.T001_126

/-!
# Globally minimized three-flavour energy

Ai:2020ptm, CPlimits.tex L1630–1648, L1663–1678 and L2166–2171. This continues T001-110 and
T001-126. The static potential has nonnegative coefficients `A i` for the three masses and `C`
for the determinant term. `minEnergy A C q` is its minimum over all three angles.

* `exists_minimizer`, `minEnergy_periodic`, `minEnergy_even`, `minEnergy_lipschitz`: basic
  properties for arbitrary real coefficients.
* `hasDerivAt_iff`: the derivative exists exactly when all global minimizers share one slope.
* `curvature`: for nonnegative coefficients the second derivative at zero is `susceptibility`.
* `box_exists_unique`: for positive masses, `C ≥ 0` and `|q| < π/8` the cube of T001-126 holds exactly one stationary point,
  and it is a global minimizer.
* `deriv_inside`, `differentiableAt_pi`: for positive coefficients the only possible points of
  non-differentiability are the odd multiples of `π`, with an exact criterion there.
* `strong_coupling_rate`, `strong_coupling_uniform`: for positive masses and `|q| < π/8`,
  approach to a minimizer of the mass term at fixed total `q` as `C → ∞`.

The potential is an input. Matching to QCD is not treated.

@Jorge-Alda | claude-opus-5-6 | medium
-/

open Filter Topology LeanHEP
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_132

open Real

section Folding

variable {ι : Type*}

/-- Distance to `2πℤ` is subadditive, written with `arccos ∘ cos`. -/
theorem fold_add (a b : ℝ) : arccos (cos (a + b)) ≤ arccos (cos a) + arccos (cos b) := by
  set α := arccos (cos a)
  set β := arccos (cos b)
  have hα : cos α = cos a := cos_arccos (neg_one_le_cos a) (cos_le_one a)
  have hβ : cos β = cos b := cos_arccos (neg_one_le_cos b) (cos_le_one b)
  have sα : sin α = |sin a| := by
    rw [sin_arccos, ← abs_sin_eq_sqrt_one_sub_cos_sq]
  have sβ : sin β = |sin b| := by
    rw [sin_arccos, ← abs_sin_eq_sqrt_one_sub_cos_sq]
  rcases le_total π (α + β) with h | h
  · exact (arccos_le_pi _).trans h
  have h0 : 0 ≤ α + β := add_nonneg (arccos_nonneg _) (arccos_nonneg _)
  rw [← arccos_cos h0 h]
  apply arccos_le_arccos
  rw [cos_add, cos_add, hα, hβ, sα, sβ, ← abs_mul]
  linarith [le_abs_self (sin a * sin b)]

theorem fold_sum (s : Finset ι) (y : ι → ℝ) :
    arccos (cos (∑ i ∈ s, y i)) ≤ ∑ i ∈ s, arccos (cos (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (fold_add _ _).trans (add_le_add_right ih _)

/-- Angles with sum `q ∈ [0,π]` can be replaced by nonnegative angles with the same sum and
no smaller cosines. -/
theorem fold_simplex [Fintype ι] {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ π) {y : ι → ℝ}
    (hy : ∑ i, y i = q) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ ∑ i, z i = q ∧ ∀ i, cos (y i) ≤ cos (z i) := by
  let t (i : ι) := arccos (cos (y i))
  have ht (i : ι) : 0 ≤ t i := arccos_nonneg _
  have hT : q ≤ ∑ i, t i := by
    have h := fold_sum Finset.univ y
    rwa [hy, arccos_cos h0 h1] at h
  have hc (i : ι) : cos (t i) = cos (y i) := cos_arccos (neg_one_le_cos _) (cos_le_one _)
  rcases h0.eq_or_lt with rfl | hq
  · exact ⟨0, fun _ => le_rfl, by simp, fun i => by simpa using cos_le_one _⟩
  have hp := hq.trans_le hT
  refine ⟨fun i => q / (∑ i, t i) * t i, fun i => mul_nonneg (by positivity) (ht i), ?_, fun i => ?_⟩
  · rw [← Finset.mul_sum, div_mul_cancel₀ _ hp.ne']
  · rw [← hc i]
    apply cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) (ht i)) (arccos_le_pi _)
    exact mul_le_of_le_one_left (ht i) ((div_le_one hp).mpr hT)

/-- Tangent-line bound for cosine on the first quadrant. -/
theorem cos_tangent {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) (hz : 0 ≤ z) (hz' : z ≤ π / 2) :
    cos z ≤ cos x - sin x * (z - x) := by
  have hp := pi_pos
  have hd (t : ℝ) : HasDerivAt (fun t => cos x - sin x * (t - x) - cos t) (sin t - sin x) t := by
    have h := ((((hasDerivAt_id' t).sub_const x).const_mul (sin x)).const_sub (cos x)).sub
      (hasDerivAt_cos t)
    convert h using 1
    ring
  have hc : Continuous (fun t => cos x - sin x * (t - x) - cos t) := by fun_prop
  have key : 0 ≤ cos x - sin x * (z - x) - cos z := by
    rcases le_total x z with h | h
    · have hm : MonotoneOn (fun t => cos x - sin x * (t - x) - cos t) (Set.Icc x (π / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
          (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [interior_Icc] at ht
        rw [(hd t).deriv, sub_nonneg]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht.2.le ht.1.le
      simpa using hm ⟨le_rfl, hx'⟩ ⟨h, hz'⟩ h
    · have hm : AntitoneOn (fun t => cos x - sin x * (t - x) - cos t) (Set.Icc 0 x) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
          (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [interior_Icc] at ht
        rw [(hd t).deriv, sub_nonpos]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1]) hx' ht.2.le
      simpa using hm ⟨hz, h⟩ ⟨hx, le_rfl⟩ h
  linarith

/-- For nonnegative weights `a i`, nonnegative angles with total at most `π/2` and a common slope
`a i * sin (x i) = s` maximize the weighted sum of cosines among all real angles with the same
total. -/
theorem balanced_max [Fintype ι] {a x y : ι → ℝ} {q s : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hx : ∀ i, 0 ≤ x i) (hq : q ≤ π / 2) (sx : ∑ i, x i = q) (hs : ∀ i, a i * sin (x i) = s)
    (sy : ∑ i, y i = q) : ∑ i, a i * cos (y i) ≤ ∑ i, a i * cos (x i) := by
  have hp := pi_pos
  have h0 : 0 ≤ q := sx ▸ Finset.sum_nonneg fun i _ => hx i
  obtain ⟨z, hz, sz, hc⟩ := fold_simplex h0 (by linarith) sy
  have bound {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = q) (i : ι) : w i ≤ π / 2 :=
    (sw ▸ Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i) : w i ≤ q).trans hq
  calc
    ∑ i, a i * cos (y i) ≤ ∑ i, (a i * cos (x i) - s * (z i - x i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := mul_le_mul_of_nonneg_left ((hc i).trans
        (cos_tangent (hx i) (bound hx sx i) (hz i) (bound hz sz i))) (ha i)
      rw [← hs i]
      linarith
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sz, sx]
      simp

/-- For positive weights on a nonempty finite index type and `0 ≤ q ≤ π/2` there are nonnegative
angles with total `q` and a common slope `a i * sin (x i) = s`. -/
theorem balanced_exists [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) {q : ℝ}
    (h0 : 0 ≤ q) (hq : q ≤ π / 2) :
    ∃ (x : ι → ℝ) (s : ℝ), (∀ i, 0 ≤ x i) ∧ ∑ i, x i = q ∧ ∀ i, a i * sin (x i) = s := by
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let g (s : ℝ) := ∑ i, arcsin (s / a i)
  have hg : Continuous g := by
    unfold g
    exact continuous_finsetSum _ fun i _ => continuous_arcsin.comp (continuous_id.div_const _)
  have g0 : g 0 = 0 := by simp [g]
  have g1 : π / 2 ≤ g (a j) := by
    have h := Finset.single_le_sum (f := fun i => arcsin (a j / a i))
      (fun i _ => arcsin_nonneg.mpr (div_pos (ha j) (ha i)).le) (Finset.mem_univ j)
    simpa [div_self (ha j).ne'] using h
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (ha j).le hg.continuousOn
    ⟨g0.le.trans h0, hq.trans g1⟩
  refine ⟨fun i => arcsin (s / a i), s, fun i => arcsin_nonneg.mpr (div_nonneg hs.1 (ha i).le),
    hgs, fun i => ?_⟩
  have h1 : s / a i ≤ 1 := (div_le_one (ha i)).mpr (hs.2.trans (hj i (Finset.mem_univ i)))
  rw [sin_arcsin (by linarith [div_nonneg hs.1 (ha i).le]) h1, mul_div_cancel₀ _ (ha i).ne']

/-- For positive weights, angles in `[-π/2, π/2]` with a common slope depend monotonically on
their total. -/
theorem balanced_mono [Fintype ι] {a x y : ι → ℝ} {s t : ℝ} (ha : ∀ i, 0 < a i)
    (hx : ∀ i, x i ∈ Set.Icc (-(π / 2)) (π / 2)) (hy : ∀ i, y i ∈ Set.Icc (-(π / 2)) (π / 2))
    (hs : ∀ i, a i * sin (x i) = s) (ht : ∀ i, a i * sin (y i) = t)
    (h : ∑ i, x i ≤ ∑ i, y i) (i : ι) : x i ≤ y i := by
  rcases le_or_gt s t with hst | hst
  · exact (strictMonoOn_sin.le_iff_le (hx i) (hy i)).mp
      (le_of_mul_le_mul_left (by rw [hs, ht]; exact hst) (ha i))
  · have hl (j : ι) : y j < x j := (strictMonoOn_sin.lt_iff_lt (hy j) (hx j)).mp
      (lt_of_mul_lt_mul_left (by rw [hs, ht]; exact hst) (ha j).le)
    exact absurd (Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ i⟩ fun j _ => hl j) h.not_gt

/-- For positive weights, angles in `[-π/2, π/2]` with a common slope are 1-Lipschitz in their
total. -/
theorem balanced_lipschitz [Fintype ι] {a x y : ι → ℝ} {s t : ℝ} (ha : ∀ i, 0 < a i)
    (hx : ∀ i, x i ∈ Set.Icc (-(π / 2)) (π / 2)) (hy : ∀ i, y i ∈ Set.Icc (-(π / 2)) (π / 2))
    (hs : ∀ i, a i * sin (x i) = s) (ht : ∀ i, a i * sin (y i) = t) (i : ι) :
    |x i - y i| ≤ |∑ j, x j - ∑ j, y j| := by
  have main {x y : ι → ℝ} (h : ∀ j, x j ≤ y j) : |x i - y i| ≤ |∑ j, x j - ∑ j, y j| := by
    rw [abs_sub_comm, abs_sub_comm (∑ j, x j), ← Finset.sum_sub_distrib,
      abs_of_nonneg (sub_nonneg.mpr (h i)),
      abs_of_nonneg (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (h j))]
    exact Finset.single_le_sum (f := fun j => y j - x j) (fun j _ => sub_nonneg.mpr (h j))
      (Finset.mem_univ i)
  rcases le_total (∑ j, x j) (∑ j, y j) with h | h
  · exact main (balanced_mono ha hx hy hs ht h)
  · rw [abs_sub_comm, abs_sub_comm (∑ j, x j)]
    exact main (balanced_mono ha hy hx ht hs h)

end Folding

section Energy

open LeanHEP.Topics.StrongCP.Extensions.T001_96 LeanHEP.Topics.StrongCP.Extensions.T001_99
  LeanHEP.Topics.StrongCP.Extensions.T001_110 LeanHEP.Topics.StrongCP.Extensions.T001_126

/-- The four coefficients, with the anomaly coefficient first. -/
def weight (A : Angles) (C : ℝ) : Fin 4 → ℝ := Fin.cons C A

/-- The residual angle followed by the three free angles. -/
def four (q : ℝ) (x : Angles) : Fin 4 → ℝ := Fin.cons (q - ∑ i, x i) x

theorem four_sum (q : ℝ) (x : Angles) : ∑ i, four q x i = q := by
  rw [Fin.sum_univ_succ]
  simp [four]

theorem four_tail {q : ℝ} {y : Fin 4 → ℝ} (h : ∑ i, y i = q) : four q (fun i => y i.succ) = y := by
  rw [Fin.sum_univ_succ] at h
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [four, Fin.cons_zero]
    linarith
  · simp [four]

theorem potential_four (A : Angles) (C q : ℝ) (x : Angles) :
    potential A C q x = -∑ i, weight A C i * cos (four q x i) := by
  rw [Fin.sum_univ_succ]
  simp only [potential, weight, four, Fin.cons_zero, Fin.cons_succ]
  ring

theorem weight_pos {A : Angles} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) (i : Fin 4) :
    0 < weight A C i := Fin.cases hc ha i

theorem weight_nonneg {A : Angles} {C : ℝ} (ha : ∀ i, 0 ≤ A i) (hc : 0 ≤ C) (i : Fin 4) :
    0 ≤ weight A C i := Fin.cases hc ha i

/-- `x` is a global minimizer of the potential at `q`. -/
def Minimizer (A : Angles) (C q : ℝ) (x : Angles) : Prop :=
  ∀ y, potential A C q x ≤ potential A C q y

/-- Minimized energy. -/
def minEnergy (A : Angles) (C q : ℝ) : ℝ := ⨅ x, potential A C q x

theorem Minimizer.energy_eq {A : Angles} {C q : ℝ} {x : Angles} (h : Minimizer A C q x) :
    minEnergy A C q = potential A C q x :=
  le_antisymm (ciInf_le ⟨potential A C q x, by rintro _ ⟨y, rfl⟩; exact h y⟩ x) (le_ciInf h)

/-- Angles in `[-π,π]`. -/
def box : Set Angles := Set.univ.pi fun _ => Set.Icc (-π) π

theorem box_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc

theorem reduce (A : Angles) (C q : ℝ) (y : Angles) :
    ∃ z ∈ box, potential A C q z = potential A C q y := by
  let k (i : Fin 3) := toIocDiv two_pi_pos (-π) (y i)
  have hz (i : Fin 3) : y i - k i * (2 * π) = toIocMod two_pi_pos (-π) (y i) := by
    rw [toIocMod, zsmul_eq_mul]
  refine ⟨fun i => y i - k i * (2 * π), fun i _ => ?_, ?_⟩
  · have h := toIocMod_mem_Ioc two_pi_pos (-π) (y i)
    rw [← hz i] at h
    exact ⟨h.1.le, by linarith [h.2]⟩
  · have h : q - ∑ i, (y i - k i * (2 * π)) = q - ∑ i, y i + ((∑ i, k i : ℤ) : ℝ) * (2 * π) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      push_cast
      ring
    simp only [potential, cos_sub_int_mul_two_pi, h, cos_add_int_mul_two_pi]

theorem potential_continuous (A : Angles) (C q : ℝ) : Continuous (potential A C q) := by
  unfold potential
  fun_prop

/-- For arbitrary real coefficients the minimum is attained, with angles in `[-π,π]`. -/
theorem exists_minimizer (A : Angles) (C q : ℝ) :
    ∃ x ∈ box, Minimizer A C q x := by
  obtain ⟨x, hx, h⟩ := box_compact.exists_isMinOn
    ⟨0, fun _ _ => ⟨neg_nonpos.mpr pi_pos.le, pi_pos.le⟩⟩ (potential_continuous A C q).continuousOn
  refine ⟨x, hx, fun y => ?_⟩
  obtain ⟨z, hz, e⟩ := reduce A C q y
  rw [← e]
  exact isMinOn_iff.mp h z hz

theorem minEnergy_le (A : Angles) (C q : ℝ) (y : Angles) : minEnergy A C q ≤ potential A C q y := by
  obtain ⟨x, _, h⟩ := exists_minimizer A C q
  exact (Minimizer.energy_eq h).trans_le (h y)

theorem minEnergy_periodic (A : Angles) (C : ℝ) : Function.Periodic (minEnergy A C) (2 * π) := by
  intro q
  refine iInf_congr fun x => ?_
  unfold potential
  rw [show q + 2 * π - ∑ i, x i = q - ∑ i, x i + 2 * π by ring, cos_add_two_pi]

theorem potential_neg (A : Angles) (C q : ℝ) (x : Angles) :
    potential A C (-q) (-x) = potential A C q x := by
  simp only [potential, Pi.neg_apply, cos_neg, Finset.sum_neg_distrib]
  rw [show -q - -∑ i, x i = -(q - ∑ i, x i) by ring, cos_neg]

theorem Minimizer.neg {A : Angles} {C q : ℝ} {x : Angles} (h : Minimizer A C q x) :
    Minimizer A C (-q) (-x) := fun y => by
  have := potential_neg A C q (-y)
  rw [neg_neg] at this
  rw [potential_neg, this]
  exact h _

theorem minEnergy_even (A : Angles) (C q : ℝ) : minEnergy A C (-q) = minEnergy A C q := by
  obtain ⟨x, -, h⟩ := exists_minimizer A C q
  rw [h.energy_eq, h.neg.energy_eq, potential_neg]

theorem sin_quadratic (h : ℝ) : |sin h - h| ≤ h ^ 2 / 2 := by
  have pos {h : ℝ} (hh : 0 < h) : |sin h - h| ≤ h ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (sin_le hh.le))]
    rcases le_or_gt h 3 with h3 | h3
    · have := sin_gt_sub_cube hh
      nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr h3)]
    · nlinarith [neg_one_le_sin h]
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · have := pos (neg_pos.mpr hh)
    rwa [sin_neg, neg_sub_neg, abs_sub_comm, neg_sq] at this
  · simp
  · exact pos hh

/-- Moving `q` at fixed angles changes the potential linearly up to a quadratic error. -/
theorem potential_shift (A : Angles) (C q h : ℝ) (x : Angles) :
    |potential A C (q + h) x - potential A C q x - C * sin (q - ∑ i, x i) * h| ≤
      |C| * h ^ 2 := by
  set r := q - ∑ i, x i
  have e : potential A C (q + h) x - potential A C q x - C * sin r * h =
      C * (cos r * (1 - cos h) + sin r * (sin h - h)) := by
    simp only [potential]
    rw [show q + h - ∑ i, x i = r + h by ring, cos_add]
    ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
  have h1 : |1 - cos h| ≤ h ^ 2 / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one h))]
    linarith [one_sub_sq_div_two_le_cos (x := h)]
  calc
    _ ≤ |cos r * (1 - cos h)| + |sin r * (sin h - h)| := abs_add_le _ _
    _ ≤ 1 * (h ^ 2 / 2) + 1 * (h ^ 2 / 2) := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact abs_cos_le_one r
      · exact abs_sin_le_one r
      · exact sin_quadratic h
    _ = h ^ 2 := by ring

theorem potential_lipschitz (A : Angles) (C q h : ℝ) (x : Angles) :
    |potential A C (q + h) x - potential A C q x| ≤ |C| * |h| := by
  have e : potential A C (q + h) x - potential A C q x =
      C * (cos (q - ∑ i, x i) - cos (q + h - ∑ i, x i)) := by
    simp only [potential]
    ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_cos_sub_cos_le _ _).trans_eq ?_) (abs_nonneg C)
  rw [← abs_neg]
  congr 1
  ring

theorem minEnergy_lipschitz (A : Angles) (C q h : ℝ) :
    |minEnergy A C (q + h) - minEnergy A C q| ≤ |C| * |h| := by
  obtain ⟨x, -, hx⟩ := exists_minimizer A C q
  obtain ⟨y, -, hy⟩ := exists_minimizer A C (q + h)
  have h1 := abs_le.mp (potential_lipschitz A C q h x)
  have h2 := abs_le.mp (potential_lipschitz A C q h y)
  rw [hx.energy_eq, hy.energy_eq, abs_le]
  constructor <;> linarith [hx y, hy x]

/-- For arbitrary real coefficients, `minEnergy` has derivative `l` at `q` exactly when every
global minimizer at `q` has slope `l`. -/
theorem hasDerivAt_iff (A : Angles) (C q l : ℝ) :
    HasDerivAt (minEnergy A C) l q ↔ ∀ x, Minimizer A C q x → C * sin (q - ∑ i, x i) = l := by
  constructor
  · intro hd x hx
    have hp : HasDerivAt (fun t => potential A C t x) (C * sin (q - ∑ i, x i)) q := by
      unfold potential
      have h := (((hasDerivAt_id' q).sub_const (∑ i, x i)).cos.const_mul C).const_sub
        (-(∑ i, A i * cos (x i)))
      convert h using 1
      ring
    have hm : IsLocalMax (fun t => minEnergy A C t - potential A C t x) q :=
      Filter.Eventually.of_forall fun t => by
        change _ ≤ minEnergy A C q - potential A C q x
        rw [hx.energy_eq, sub_self]
        exact sub_nonpos.mpr (minEnergy_le A C t x)
    linarith [hm.hasDerivAt_eq_zero (hd.sub hp)]
  · intro hs
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨x, -, hx⟩ := exists_minimizer A C q
    let K : Set Angles := box ∩ {y | ε / 2 ≤ |C * sin (q - ∑ i, y i) - l|}
    have hK : IsCompact K := box_compact.inter_right
      (isClosed_le continuous_const (by fun_prop))
    have gap : ∃ δ > 0, ∀ y ∈ K, minEnergy A C q + δ ≤ potential A C q y := by
      rcases K.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne (potential_continuous A C q).continuousOn
        have hlt : minEnergy A C q < potential A C q y := by
          refine lt_of_le_of_ne (minEnergy_le A C q y) fun he => ?_
          have hm : Minimizer A C q y := fun z => by
            rw [← he]
            exact minEnergy_le A C q z
          have h2 := hy.2
          simp only [Set.mem_ofPred_eq, hs y hm, sub_self, abs_zero] at h2
          linarith
        exact ⟨_, sub_pos.mpr hlt, fun z hz => by linarith [isMinOn_iff.mp hmin z hz]⟩
    obtain ⟨δ, hδ, hgap⟩ := gap
    have small (c : ℝ) (hc : 0 < c) : ∀ᶠ h : ℝ in 𝓝 0, |C| * |h| < c := by
      have ht : Tendsto (fun h : ℝ => |C| * |h|) (𝓝 0) (𝓝 0) := by
        have : Continuous (fun h : ℝ => |C| * |h|) := by fun_prop
        exact this.tendsto' _ _ (by simp)
      exact ht.eventually_lt_const hc
    filter_upwards [small (δ / 2) (by positivity), small (ε / 2) (by positivity)] with h h1 h2
    obtain ⟨y, hyb, hy⟩ := exists_minimizer A C (q + h)
    have a1 := abs_le.mp (potential_shift A C q h x)
    have a2 := abs_le.mp (potential_shift A C q h y)
    have hquad : |C| * h ^ 2 ≤ ε / 2 * |h| := by
      rw [← sq_abs, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2.le (abs_nonneg h)
    have hyK : |C * sin (q - ∑ i, y i) - l| < ε / 2 := by
      by_contra hn
      have g := hgap y ⟨hyb, not_lt.mp hn⟩
      have b1 := abs_le.mp (potential_lipschitz A C q h y)
      have b2 := abs_le.mp (minEnergy_lipschitz A C q h)
      rw [hy.energy_eq] at b2
      linarith [b1.1, b1.2, b2.1, b2.2]
    have hmul : |(C * sin (q - ∑ i, y i) - l) * h| ≤ ε / 2 * |h| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hyK.le (abs_nonneg h)
    have h3 := abs_le.mp hmul
    have hxl := hs x hx
    rw [hxl] at a1
    rw [smul_eq_mul, norm_eq_abs, norm_eq_abs, hy.energy_eq, hx.energy_eq, abs_le]
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, h3.1, h3.2, hx y, hy x]

end Energy

section Curvature

open LeanHEP.Topics.StrongCP.Extensions.T001_96 LeanHEP.Topics.StrongCP.Extensions.T001_99
  LeanHEP.Topics.StrongCP.Extensions.T001_110 LeanHEP.Topics.StrongCP.Extensions.T001_126

theorem abs_sin_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    |sin (∑ i ∈ s, u i)| ≤ ∑ i ∈ s, |sin (u i)| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, sin_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ (le_trans ?_ ih))
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

theorem half_angle (t : ℝ) : 1 - cos t = 2 * |sin (t / 2)| ^ 2 := by
  have h := cos_two_mul' (t / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, cos_sq'] at h
  rw [sq_abs, h]
  ring

/-- Lower bound for the weighted cost of angles with a prescribed total. -/
theorem cost_lower {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i, 0 < a i) (y : ι → ℝ) :
    1 - cos (∑ i ∈ s, y i) ≤ (∑ i ∈ s, (a i)⁻¹) * ∑ i ∈ s, a i * (1 - cos (y i)) := by
  have h1 := abs_sin_sum s fun i => y i / 2
  rw [← Finset.sum_div] at h1
  have h2 : (∑ i ∈ s, |sin (y i / 2)|) ^ 2 ≤
      (∑ i ∈ s, (a i)⁻¹) * ∑ i ∈ s, a i * |sin (y i / 2)| ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => (inv_pos.mpr (ha i)).le)
      (fun i _ => mul_nonneg (ha i).le (sq_nonneg _))
      fun i _ => by rw [← mul_assoc, inv_mul_cancel₀ (ha i).ne', one_mul]
  have h3 := (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans h2
  have h4 : ∑ i ∈ s, a i * (1 - cos (y i)) = 2 * ∑ i ∈ s, a i * |sin (y i / 2)| ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [half_angle]; ring
  rw [half_angle, h4]
  linarith

theorem susceptibility_weight {A : Angles} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    susceptibility A C = (∑ i, (weight A C i)⁻¹)⁻¹ := by
  have hs : ∑ i, (weight A C i)⁻¹ = C⁻¹ + ∑ i, (A i)⁻¹ := by
    rw [Fin.sum_univ_succ]
    simp [weight]
  have hp : 0 ≤ ∑ i, (A i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le
  rw [susceptibility_eq_inverse C fun i => (ha i).ne', inverseSusceptibility, hs]
  generalize ∑ i, (A i)⁻¹ = P at hp ⊢
  have : C⁻¹ + P ≠ 0 := by positivity
  have : 1 + C * P ≠ 0 := by positivity
  field_simp

theorem weight_sum (A : Angles) (C : ℝ) : ∑ i, weight A C i = ∑ i, A i + C := by
  rw [Fin.sum_univ_succ]
  simp [weight, add_comm]

theorem cost_eq (A : Angles) (C q : ℝ) (x : Angles) :
    potential A C q x + (∑ i, A i + C) = ∑ i, weight A C i * (1 - cos (four q x i)) := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [weight_sum, potential_four]
  ring

/-- For positive coefficients the minimized energy lies between two explicit functions with
the same second-order expansion at zero. Both bounds hold for every real `q`. -/
theorem energy_sandwich {A : Angles} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) (q : ℝ) :
    susceptibility A C * (1 - cos q) ≤ minEnergy A C q + (∑ i, A i + C) ∧
    minEnergy A C q + (∑ i, A i + C) ≤ susceptibility A C * q ^ 2 / 2 := by
  have hw := weight_pos ha hc
  have hR : 0 < ∑ i, (weight A C i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hw i)) Finset.univ_nonempty
  rw [susceptibility_weight ha hc]
  constructor
  · obtain ⟨x, _, hx⟩ := exists_minimizer A C q
    have h := cost_lower Finset.univ hw (four q x)
    rw [four_sum, ← cost_eq] at h
    rw [hx.energy_eq, inv_mul_le_iff₀ hR]
    exact h
  · set R := ∑ i, (weight A C i)⁻¹
    let y (i : Fin 4) := q / R * (weight A C i)⁻¹
    have hy : ∑ i, y i = q := by
      rw [← Finset.mul_sum]
      exact div_mul_cancel₀ _ hR.ne'
    have h := add_le_add_left (minEnergy_le A C q fun i => y i.succ) (∑ i, A i + C)
    rw [cost_eq, four_tail hy] at h
    refine h.trans ?_
    calc
      _ ≤ ∑ i, (q / R) ^ 2 / 2 * (weight A C i)⁻¹ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := one_sub_sq_div_two_le_cos (x := y i)
        have h2 : weight A C i * (y i ^ 2 / 2) = (q / R) ^ 2 / 2 * (weight A C i)⁻¹ := by
          have := (hw i).ne'
          simp only [y]
          field_simp
        rw [← h2]
        exact mul_le_mul_of_nonneg_left (by linarith) (hw i).le
      _ = _ := by
        rw [← Finset.mul_sum]
        change (q / R) ^ 2 / 2 * R = _
        field_simp

/-- Every global minimizer solves the stationarity equations. -/
theorem Minimizer.critical {A : Angles} {C q : ℝ} {x : Angles} (h : Minimizer A C q x) :
    critical A C q x := by
  intro i
  let e : Angles := Pi.single i 1
  have hd : HasDerivAt (fun t : ℝ => potential A C q fun j => x j + t * e j)
      (∑ j, A j * sin (x j) * e j - C * sin (q - ∑ j, x j) * ∑ j, e j) 0 := by
    have h1 (j : Fin 3) : HasDerivAt (fun t : ℝ => x j + t * e j) (e j) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (e j)).const_add (x j)
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).cos.const_mul (A j)
    have h3 := (((HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h1 j).const_sub q).cos).const_mul C
    have h4 := h2.neg.sub h3
    unfold potential
    convert h4 using 1
    simp only [zero_mul, add_zero, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib, mul_assoc]
  have hm : IsLocalMin (fun t : ℝ => potential A C q fun j => x j + t * e j) 0 :=
    Filter.Eventually.of_forall fun t => by simpa using h fun j => x j + t * e j
  have h0 := hm.hasDerivAt_eq_zero hd
  simp only [e, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h0
  linarith

/-- For positive masses, `C ≥ 0` and `|q| ≤ π/2` there is a stationary point with every angle
bounded by `|q|`, and it is a global minimizer. -/
theorem balanced_minimizer {A : Angles} {C q : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 ≤ C)
    (hq : |q| ≤ π / 2) : ∃ x : Angles, (∀ i, |x i| ≤ |q|) ∧ |q - ∑ i, x i| ≤ |q| ∧
      Minimizer A C q x := by
  have pos {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ π / 2) : ∃ x : Angles, (∀ i, |x i| ≤ |q|) ∧
      |q - ∑ i, x i| ≤ |q| ∧ Minimizer A C q x := by
    rcases hc.eq_or_lt with rfl | hc
    · refine ⟨0, by simp, by simp, fun y => ?_⟩
      simp only [potential, zero_mul, sub_zero, neg_le_neg_iff, Pi.zero_apply, cos_zero]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cos_le_one _) (ha i).le
    · obtain ⟨y, s, hy, sy, hs⟩ := balanced_exists (weight_pos ha hc) h0 hq
      have hle (i : Fin 4) : |y i| ≤ |q| := by
        rw [abs_of_nonneg (hy i), abs_of_nonneg h0, ← sy]
        exact Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ i)
      have hf := four_tail sy
      refine ⟨fun i => y i.succ, fun i => hle _, ?_, fun z => ?_⟩
      · have h := hle 0
        rw [← hf] at h
        simpa [four] using h
      · rw [potential_four, potential_four, neg_le_neg_iff, hf]
        exact balanced_max (fun i => (weight_pos ha hc i).le) hy hq sy hs (four_sum q z)
  rcases le_total 0 q with h | h
  · exact pos h (by rwa [abs_of_nonneg h] at hq)
  · obtain ⟨x, h1, h2, h3⟩ := pos (neg_nonneg.mpr h) (by rwa [abs_of_nonpos h] at hq)
    refine ⟨-x, by simpa using h1, ?_, by simpa using h3.neg⟩
    rw [abs_neg] at h2
    rw [← abs_neg]
    convert h2 using 2
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    ring

/-- For every `|q| < π/8`, positive masses and `C ≥ 0` the cube of T001-126 contains exactly one
stationary point, and that point is a global minimizer. -/
theorem box_exists_unique {A : Angles} {C q : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 ≤ C)
    (hq : |q| < π / 8) :
    (∃! x : Angles, (∀ i, |x i| < π / 8) ∧ critical A C q x) ∧
    ∀ x : Angles, (∀ i, |x i| < π / 8) → critical A C q x → Minimizer A C q x := by
  obtain ⟨x, hx, -, hm⟩ := balanced_minimizer ha hc (hq.le.trans (by linarith [pi_pos]))
  have hb (i : Fin 3) := (hx i).trans_lt hq
  have hu (y : Angles) (hy : ∀ i, |y i| < π / 8) (cy : critical A C q y) : y = x :=
    critical_unique ha hc hq hy hb cy hm.critical
  exact ⟨⟨x, ⟨hb, hm.critical⟩, fun y hy => hu y hy.1 hy.2⟩, fun y hy cy => hu y hy cy ▸ hm⟩

theorem minEnergy_massless {A : Angles} {C : ℝ} (ha : ∀ i, 0 ≤ A i) (hc : 0 ≤ C)
    (h : C = 0 ∨ ∃ i, A i = 0) (q : ℝ) : minEnergy A C q = -(∑ i, A i) - C := by
  have key : ∃ x, potential A C q x = -(∑ i, A i) - C := by
    rcases h with rfl | ⟨i, hi⟩
    · exact ⟨0, by simp [potential]⟩
    · refine ⟨Pi.single i q, ?_⟩
      have h1 (j : Fin 3) : A j * cos ((Pi.single i q : Angles) j) = A j := by
        by_cases hj : j = i
        · rw [hj, hi, zero_mul]
        · rw [Pi.single_eq_of_ne hj, cos_zero, mul_one]
      simp [potential, h1]
  obtain ⟨x, hx⟩ := key
  refine le_antisymm (hx ▸ minEnergy_le A C q x) (le_ciInf fun y => ?_)
  have h2 : ∑ i, A i * cos (y i) ≤ ∑ i, A i := Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (ha i) (cos_le_one _)
  have h3 := mul_le_of_le_one_right hc (cos_le_one (q - ∑ i, y i))
  unfold potential
  linarith

/-- For all nonnegative coefficients the minimized energy is twice differentiable at zero, with
vanishing slope and curvature equal to the susceptibility. If a coefficient vanishes both
sides are zero. -/
theorem curvature {A : Angles} {C : ℝ} (ha : ∀ i, 0 ≤ A i) (hc : 0 ≤ C) :
    HasDerivAt (minEnergy A C) 0 0 ∧
    HasDerivAt (deriv (minEnergy A C)) (susceptibility A C) 0 := by
  by_cases h : C = 0 ∨ ∃ i, A i = 0
  · have hE : minEnergy A C = fun _ => -(∑ i, A i) - C := funext (minEnergy_massless ha hc h)
    have hs : susceptibility A C = 0 := by
      rcases h with rfl | ⟨i, hi⟩
      · simp [susceptibility]
      · exact guarded_massless C hi
    rw [hE, hs]
    simp only [deriv_const']
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  · push Not at h
    have ha' (i : Fin 3) : 0 < A i := (ha i).lt_of_ne' (h.2 i)
    obtain ⟨x, hx, hv, hs⟩ := branch_exists A C ha' hc
    have he : minEnergy A C =ᶠ[𝓝 0] energy A C x := by
      filter_upwards [hs, eventually_small hx fun i => (hv i).continuousAt] with q h1 h2
      exact ((box_exists_unique ha' hc h2.1).2 _ h2.2 h1.2).energy_eq
    have hr := relaxed A C ha' hc x hx hv hs
    exact ⟨hr.1.congr_of_eventuallyEq he, hr.2.congr_of_eventuallyEq he.deriv⟩

/-- In physical variables: for positive `f`, `B` and nonnegative masses the minimum over the
three angles, as a function of `θ` at fixed mass phases, has zero slope and curvature
`susceptibility` at `θ = -∑ α`. -/
theorem theta_curvature {f B : ℝ} (lam : ℝ) (m α : Angles) (hf : 0 < f) (hB : 0 < B)
    (hm : ∀ i, 0 ≤ m i) :
    HasDerivAt (fun θ => ⨅ x, shiftedPotential f B lam θ m α x) 0 (-∑ i, α i) ∧
    HasDerivAt (deriv fun θ => ⨅ x, shiftedPotential f B lam θ m α x)
      (susceptibility (coeff f B m) (strength f lam)) (-∑ i, α i) := by
  have hE : (fun θ => ⨅ x, shiftedPotential f B lam θ m α x) =
      fun θ => minEnergy (coeff f B m) (strength f lam) (θ + ∑ i, α i) := by
    funext θ
    exact iInf_congr fun x => shifted_eq f B lam θ m α x
  have h := curvature (A := coeff f B m) (C := strength f lam)
    (fun i => mul_nonneg (by positivity) (hm i)) (by unfold strength; positivity)
  have hd : deriv (fun θ => minEnergy (coeff f B m) (strength f lam) (θ + ∑ i, α i)) =
      fun θ => deriv (minEnergy (coeff f B m) (strength f lam)) (θ + ∑ i, α i) := by
    funext θ
    exact deriv_comp_add_const _ _ θ
  rw [hE, hd]
  exact ⟨HasDerivAt.comp_add_const _ _ (by simpa using h.1),
    HasDerivAt.comp_add_const _ _ (by simpa using h.2)⟩

end Curvature

section Slope

open LeanHEP.Topics.StrongCP.Extensions.T001_96 LeanHEP.Topics.StrongCP.Extensions.T001_99
  LeanHEP.Topics.StrongCP.Extensions.T001_110 LeanHEP.Topics.StrongCP.Extensions.T001_126

theorem Minimizer.slope {A : Angles} {C q : ℝ} {x : Angles} (h : Minimizer A C q x)
    (i : Fin 4) : weight A C i * sin (four q x i) = C * sin (q - ∑ j, x j) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [weight, four]
  · simpa [weight, four] using h.critical i

theorem Minimizer.cost_le {A : Angles} {C q : ℝ} {x : Angles} (h : Minimizer A C q x)
    {y : Fin 4 → ℝ} (hy : ∑ i, y i = q) :
    ∑ i, weight A C i * (1 - cos (four q x i)) ≤ ∑ i, weight A C i * (1 - cos (y i)) := by
  have := h fun i => y i.succ
  have e := cost_eq A C q fun i => y i.succ
  rw [four_tail hy] at e
  rw [← cost_eq, ← e]
  linarith

theorem reflected_sum {ι : Type*} (s : Finset ι) {y t : ι → ℝ} (hc : ∀ i, cos (y i) = cos (t i))
    (hs : ∀ i, sin (y i) = -sin (t i)) :
    cos (∑ i ∈ s, y i) = cos (∑ i ∈ s, t i) ∧ sin (∑ i ∈ s, y i) = -sin (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, cos_add, cos_add, sin_add, sin_add, ih.1, ih.2,
      hc, hs]
    constructor <;> ring

/-- For `0 < q < π` and positive coefficients every global minimizer agrees, up to multiples of
`2π`, with nonnegative angles of total `q`. -/
theorem Minimizer.unfold {A : Angles} {C q : ℝ} {x : Angles} (ha : ∀ i, 0 < A i) (hc : 0 < C)
    (h0 : 0 < q) (h1 : q < π) (h : Minimizer A C q x) :
    ∃ t : Fin 4 → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = q ∧ (∀ i, cos (four q x i) = cos (t i)) ∧
      ∀ i, sin (four q x i) = sin (t i) := by
  have hw := weight_pos ha hc
  let t (i : Fin 4) := arccos (cos (four q x i))
  have ht (i : Fin 4) : 0 ≤ t i := arccos_nonneg _
  have hcos (i : Fin 4) : cos (four q x i) = cos (t i) :=
    (cos_arccos (neg_one_le_cos _) (cos_le_one _)).symm
  have hsin (i : Fin 4) : sin (t i) = |sin (four q x i)| := by
    rw [sin_arccos, ← abs_sin_eq_sqrt_one_sub_cos_sq]
  have hT : q ≤ ∑ i, t i := by
    have h := fold_sum Finset.univ (four q x)
    rwa [four_sum, arccos_cos h0.le h1.le] at h
  have hsum : ∑ i, t i = q := by
    by_contra hne
    have hlt := lt_of_le_of_ne hT (Ne.symm hne)
    have hp := h0.trans hlt
    obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt
      (show ∑ _i : Fin 4, (0 : ℝ) < ∑ i, t i by simpa using hp)
    have hl : q / (∑ i, t i) < 1 := (div_lt_one hp).mpr hlt
    have hl0 : 0 ≤ q / (∑ i, t i) := by positivity
    have hle := h.cost_le (y := fun i => q / (∑ i, t i) * t i)
      (by rw [← Finset.mul_sum, div_mul_cancel₀ _ hp.ne'])
    have hle' (i : Fin 4) : cos (t i) ≤ cos (q / (∑ i, t i) * t i) :=
      cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hl0 (ht i)) (arccos_le_pi _)
        (mul_le_of_le_one_left (ht i) hl.le)
    have hlt' : cos (t k) < cos (q / (∑ i, t i) * t k) :=
      cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hl0 (ht k)) (arccos_le_pi _)
        (mul_lt_of_lt_one_left hk hl)
    have hstrict : ∑ i, weight A C i * (1 - cos (q / (∑ i, t i) * t i)) <
        ∑ i, weight A C i * (1 - cos (t i)) :=
      Finset.sum_lt_sum
        (fun i _ => mul_le_mul_of_nonneg_left (by linarith [hle' i]) (hw i).le)
        ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left (by linarith) (hw k)⟩
    simp only [hcos] at hle
    exact hle.not_gt hstrict
  refine ⟨t, ht, hsum, hcos, fun i => ?_⟩
  rcases le_or_gt 0 (C * sin (q - ∑ j, x j)) with hs | hs
  · rw [hsin, abs_of_nonneg]
    have h2 : 0 ≤ weight A C i * sin (four q x i) := by
      rw [h.slope i]
      exact hs
    exact nonneg_of_mul_nonneg_right h2 (hw i)
  · have hn (i : Fin 4) : sin (four q x i) = -sin (t i) := by
      have h2 : sin (four q x i) < 0 := by
        by_contra hh
        have h3 := mul_nonneg (hw i).le (not_lt.mp hh)
        rw [h.slope i] at h3
        exact hs.not_ge h3
      rw [hsin, abs_of_neg h2, neg_neg]
    have h3 := (reflected_sum Finset.univ hcos hn).2
    rw [four_sum, hsum] at h3
    linarith [sin_pos_of_pos_of_lt_pi h0 h1]

theorem sin_ratio {l x y : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ π / 2) : sin (l * x) * sin y ≤ sin (l * y) * sin x := by
  have hp := pi_pos
  have hd (t : ℝ) : HasDerivAt (fun t => l * cos (l * t) * sin t - sin (l * t) * cos t)
      ((1 - l ^ 2) * (sin (l * t) * sin t)) t := by
    have h1 : HasDerivAt (fun t => l * t) l t := by simpa using (hasDerivAt_id' t).const_mul l
    have h := ((h1.cos.const_mul l).mul (hasDerivAt_sin t)).sub (h1.sin.mul (hasDerivAt_cos t))
    convert h using 1
    ring
  have hk {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ π / 2) :
      0 ≤ l * cos (l * t) * sin t - sin (l * t) * cos t := by
    have hm : MonotoneOn (fun t => l * cos (l * t) * sin t - sin (l * t) * cos t)
        (Set.Icc 0 (π / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hd t).deriv]
      have h1 : l * t ≤ t := mul_le_of_le_one_left ht.1.le hl
      exact mul_nonneg (by nlinarith) (mul_nonneg
        (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hl0 ht.1.le) (by linarith [ht.2]))
        (sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2])))
    simpa using hm ⟨le_rfl, by positivity⟩ ⟨ht0, ht⟩ ht0
  have hs {t : ℝ} (ht : t ∈ Set.Icc x y) : 0 < sin t :=
    sin_pos_of_pos_of_lt_pi (hx.trans_le ht.1) (by linarith [ht.2])
  have hq (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt (fun t => sin (l * t) / sin t)
      ((l * cos (l * t) * sin t - sin (l * t) * cos t) / sin t ^ 2) t := by
    have h1 : HasDerivAt (fun t => l * t) l t := by simpa using (hasDerivAt_id' t).const_mul l
    have h := h1.sin.div (hasDerivAt_sin t) (hs ht).ne'
    convert h using 1
    ring
  have hm : MonotoneOn (fun t => sin (l * t) / sin t) (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hq t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hq t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have ht := interior_subset ht
    rw [(hq t ht).deriv]
    exact div_nonneg (hk (hx.le.trans ht.1) (ht.2.trans hy)) (sq_nonneg _)
  have h := hm ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  exact (div_le_div_iff₀ (hs ⟨le_rfl, hxy⟩) (hs ⟨hxy, le_rfl⟩)).mp h

/-- For `0 < m ≤ a` the ratio `arcsin (s/a) / arcsin (s/m)` does not increase with `s` on
`0 < s ≤ m`. -/
theorem arcsin_ratio {m a s t : ℝ} (hm : 0 < m) (ha : m ≤ a) (hs : 0 < s) (hst : s ≤ t)
    (ht : t ≤ m) : arcsin (t / a) * arcsin (s / m) ≤ arcsin (s / a) * arcsin (t / m) := by
  have ha0 := hm.trans_le ha
  have ht0 := hs.trans_le hst
  have h1 : t / m ≤ 1 := (div_le_one hm).mpr ht
  have h2 : t / a ≤ t / m := div_le_div_of_nonneg_left ht0.le hm ha
  have h3 : s / m ≤ t / m := div_le_div_of_nonneg_right hst hm.le
  have p1 : 0 < s / m := by positivity
  have p2 : 0 < t / a := by positivity
  have p3 : 0 < s / a := by positivity
  set y := arcsin (t / m)
  set z := arcsin (s / m)
  set w := arcsin (t / a)
  have hy : 0 < y := arcsin_pos.mpr (by positivity)
  have hz : 0 < z := arcsin_pos.mpr p1
  have hw : 0 < w := arcsin_pos.mpr p2
  have hzy : z ≤ y := arcsin_le_arcsin h3
  have hwy : w ≤ y := arcsin_le_arcsin h2
  have hl : z / y ≤ 1 := (div_le_one hy).mpr hzy
  have h := sin_ratio (by positivity) hl hw hwy (arcsin_le_pi_div_two _)
  have sy : sin y = t / m := sin_arcsin (by linarith [h3]) h1
  have sz : sin z = s / m := sin_arcsin (by linarith) (h3.trans h1)
  have sw : sin w = t / a := sin_arcsin (by linarith) (h2.trans h1)
  rw [div_mul_cancel₀ _ hy.ne', sy, sz, sw] at h
  have h4 : sin (z / y * w) ≤ s / a := by
    refine le_of_mul_le_mul_right (h.trans_eq ?_) (show 0 < t / m by positivity)
    field_simp
  have h5 : z / y * w ≤ arcsin (s / a) := by
    have hlw : z / y * w ≤ w := mul_le_of_le_one_left hw.le hl
    have hw2 : w ≤ π / 2 := arcsin_le_pi_div_two _
    have : 0 ≤ z / y * w := by positivity
    rw [← arcsin_sin (by linarith) (hlw.trans hw2)]
    exact arcsin_le_arcsin h4
  calc
    w * z = z / y * w * y := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 hy.le

/-- `2 arcsin (s/m) - ∑ arcsin (s/a i)`, the deficit from `π` when the angle with the smallest
coefficient exceeds `π/2`. -/
def deficit (a : Fin 4 → ℝ) (m s : ℝ) : ℝ := 2 * arcsin (s / m) - ∑ i, arcsin (s / a i)

theorem deficit_lt {a : Fin 4 → ℝ} {m s t : ℝ} (hm : 0 < m) (ha : ∀ i, m ≤ a i) (hs : 0 < s)
    (hst : s < t) (ht : t ≤ m) (hd : 0 < deficit a m s) : deficit a m s < deficit a m t := by
  have h1 : t / m ≤ 1 := (div_le_one hm).mpr ht
  have h3 : s / m < t / m := div_lt_div_of_pos_right hst hm
  have p1 : 0 < s / m := by positivity
  have hz : 0 < arcsin (s / m) := arcsin_pos.mpr p1
  have hzy : arcsin (s / m) < arcsin (t / m) :=
    strictMonoOn_arcsin ⟨by linarith, by linarith⟩ ⟨by linarith, h1⟩ h3
  have h4 : deficit a m s * arcsin (t / m) ≤ deficit a m t * arcsin (s / m) := by
    have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      arcsin_ratio hm (ha i) hs hst.le ht
    rw [← Finset.sum_mul, ← Finset.sum_mul] at h5
    unfold deficit
    linarith
  by_contra hh
  have h6 := mul_lt_mul_of_pos_left hzy hd
  have h7 := mul_le_mul_of_nonneg_right (not_lt.mp hh) hz.le
  linarith

/-- For positive `a i`, let nonnegative angles `t` with total `q < π` and common slope
`a i * sin (t i) = s` minimize `∑ i, a i * (1 - cos (t i))` among all real angles with total `q`.
Then either the arcsines of `s / a i` sum to `q`, or `s > 0` and some index `j` with a smallest
coefficient has `deficit a (a j) s = π - q`. -/
theorem shape {a t : Fin 4 → ℝ} {q s : ℝ} (ha : ∀ i, 0 < a i) (h1 : q < π)
    (ht : ∀ i, 0 ≤ t i) (st : ∑ i, t i = q) (hs : ∀ i, a i * sin (t i) = s)
    (hopt : ∀ y : Fin 4 → ℝ, ∑ i, y i = q →
      ∑ i, a i * (1 - cos (t i)) ≤ ∑ i, a i * (1 - cos (y i))) :
    ∑ i, arcsin (s / a i) = q ∨
      ∃ j, (∀ i, a j ≤ a i) ∧ 0 < s ∧ deficit a (a j) s = π - q := by
  have hsin (i : Fin 4) : s / a i = sin (t i) := by
    rw [← hs i, mul_div_cancel_left₀ _ (ha i).ne']
  have hp := pi_pos
  by_cases hall : ∀ i, t i ≤ π / 2
  · left
    rw [← st]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hsin, arcsin_sin (by linarith [ht i]) (hall i)]
  · right
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    have two (i : Fin 4) (hi : i ≠ j) : t i + t j ≤ q := by
      rw [← st, ← Finset.sum_pair hi]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => ht k
    have hjq : t j ≤ q := st ▸ Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ j)
    have hsj : 0 < s := hs j ▸ mul_pos (ha j) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    refine ⟨j, fun i => ?_, hsj, ?_⟩
    · by_cases hi : i = j
      · rw [hi]
      have h := hopt (fun k => t (Equiv.swap i j k))
        (by rw [Equiv.sum_comp (Equiv.swap i j) t, st])
      have e : ∑ k, a k * (1 - cos (t (Equiv.swap i j k))) - ∑ k, a k * (1 - cos (t k)) =
          (a i - a j) * (cos (t i) - cos (t j)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ {i, j}),
          Finset.sum_pair hi, Equiv.swap_apply_left, Equiv.swap_apply_right]
        · ring
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]
      have hc : cos (t j) < cos (t i) :=
        cos_lt_cos_of_nonneg_of_le_pi (ht i) (by linarith) (by linarith [two i hi])
      by_contra hh
      nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr (not_le.mp hh)) (sub_pos.mpr hc)]
    · have hj' : arcsin (s / a j) = π - t j := by
        rw [hsin, ← sin_pi_sub, arcsin_sin (by linarith) (by linarith)]
      have he : ∑ i ∈ Finset.univ.erase j, arcsin (s / a i) = ∑ i ∈ Finset.univ.erase j, t i :=
        Finset.sum_congr rfl fun i hi => by
          rw [hsin, arcsin_sin (by linarith [ht i])
            (by linarith [two i (Finset.ne_of_mem_erase hi)])]
      rw [deficit, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), he, hj', ← st,
        ← Finset.add_sum_erase _ t (Finset.mem_univ j)]
      ring

/-- For `0 < q < π` and positive coefficients all global minimizers have the same slope. -/
theorem slope_unique {A : Angles} {C q : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) (h0 : 0 < q)
    (h1 : q < π) {x y : Angles} (hx : Minimizer A C q x) (hy : Minimizer A C q y) :
    C * sin (q - ∑ i, x i) = C * sin (q - ∑ i, y i) := by
  have hw := weight_pos ha hc
  have data {x : Angles} (hx : Minimizer A C q x) :
      0 ≤ C * sin (q - ∑ i, x i) ∧ (∀ i, C * sin (q - ∑ i, x i) ≤ weight A C i) ∧
      (∑ i, arcsin (C * sin (q - ∑ i, x i) / weight A C i) = q ∨
      ∃ j, (∀ i, weight A C j ≤ weight A C i) ∧ 0 < C * sin (q - ∑ i, x i) ∧
        deficit (weight A C) (weight A C j) (C * sin (q - ∑ i, x i)) = π - q) := by
    obtain ⟨t, ht, st, tc, ts⟩ := hx.unfold ha hc h0 h1
    have hs (i : Fin 4) : weight A C i * sin (t i) = C * sin (q - ∑ i, x i) := by
      rw [← ts, hx.slope]
    have hle (i : Fin 4) : t i ≤ q := st ▸ Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ i)
    refine ⟨?_, fun i => ?_, shape hw h1 ht st hs fun y hy => ?_⟩
    · rw [← hs 0]
      exact mul_nonneg (hw 0).le (sin_nonneg_of_nonneg_of_le_pi (ht 0) ((hle 0).trans h1.le))
    · rw [← hs i]
      exact mul_le_of_le_one_right (hw i).le (sin_le_one _)
    · simp only [← tc]
      exact hx.cost_le hy
  have key {s t : ℝ} (hs0 : 0 ≤ s) (hsw : ∀ i, s ≤ weight A C i) (htw : ∀ i, t ≤ weight A C i)
      (hs : ∑ i, arcsin (s / weight A C i) = q ∨ ∃ j, (∀ i, weight A C j ≤ weight A C i) ∧
        0 < s ∧ deficit (weight A C) (weight A C j) s = π - q)
      (ht : ∑ i, arcsin (t / weight A C i) = q ∨ ∃ j, (∀ i, weight A C j ≤ weight A C i) ∧
        0 < t ∧ deficit (weight A C) (weight A C j) t = π - q) (hst : s < t) : False := by
    have mono {s t : ℝ} (hs0 : 0 ≤ s) (htw : ∀ i, t ≤ weight A C i) (hst : s < t) :
        ∑ i, arcsin (s / weight A C i) < ∑ i, arcsin (t / weight A C i) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      have h2 : s / weight A C i < t / weight A C i := div_lt_div_of_pos_right hst (hw i)
      have h3 : 0 ≤ s / weight A C i := div_nonneg hs0 (hw i).le
      have h4 : t / weight A C i ≤ 1 := (div_le_one (hw i)).mpr (htw i)
      exact strictMonoOn_arcsin ⟨by linarith, by linarith⟩ ⟨by linarith, h4⟩ h2
    have top (j : Fin 4) : deficit (weight A C) (weight A C j) (weight A C j) =
        π - ∑ i, arcsin (weight A C j / weight A C i) := by
      rw [deficit, div_self (hw j).ne', arcsin_one]
      ring
    rcases hs with hs | ⟨j, hj, hs1, hs2⟩ <;> rcases ht with ht | ⟨k, hk, ht1, ht2⟩
    · exact (mono hs0 htw hst).ne (hs.trans ht.symm)
    · have h2 := mono hs0 hk (hst.trans_le (htw k))
      rcases (htw k).eq_or_lt with e | e
      · rw [e, top] at ht2
        linarith
      · have h3 := deficit_lt (hw k) hk ht1 e le_rfl (by rw [ht2]; linarith)
        rw [top] at h3
        linarith
    · have h3 := deficit_lt (hw j) hj hs1 (hst.trans_le (htw j)) le_rfl (by rw [hs2]; linarith)
      rw [top] at h3
      rcases (htw j).eq_or_lt with e | e
      · rw [e] at ht
        linarith
      · have h2 := mono (hs0.trans hst.le) hj e
        linarith
    · have e : weight A C j = weight A C k := le_antisymm (hj k) (hk j)
      rw [← e] at ht2
      have h3 := deficit_lt (hw j) hj hs1 hst (htw j) (by rw [hs2]; linarith)
      linarith
  obtain ⟨a1, a2, a3⟩ := data hx
  obtain ⟨b1, b2, b3⟩ := data hy
  rcases lt_trichotomy (C * sin (q - ∑ i, x i)) (C * sin (q - ∑ i, y i)) with h | h | h
  · exact (key a1 a2 b2 a3 b3 h).elim
  · exact h
  · exact (key b1 b2 a2 b3 a3 h).elim

end Slope

section Kink

open LeanHEP.Topics.StrongCP.Extensions.T001_96 LeanHEP.Topics.StrongCP.Extensions.T001_99
  LeanHEP.Topics.StrongCP.Extensions.T001_110 LeanHEP.Topics.StrongCP.Extensions.T001_126

/-- For positive coefficients and `|q| < π` the minimized energy is differentiable, with slope
given by any global minimizer. -/
theorem deriv_inside {A : Angles} {C q : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) (hq : |q| < π)
    {x : Angles} (hx : Minimizer A C q x) :
    HasDerivAt (minEnergy A C) (C * sin (q - ∑ i, x i)) q := by
  rw [hasDerivAt_iff]
  intro y hy
  rcases lt_trichotomy q 0 with h | rfl | h
  · have h1 := slope_unique ha hc (neg_pos.mpr h) (by linarith [neg_abs_le q]) hx.neg hy.neg
    have e (z : Angles) : C * sin (-q - ∑ i, (-z) i) = -(C * sin (q - ∑ i, z i)) := by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      rw [show -q - -∑ i, z i = -(q - ∑ i, z i) by ring, sin_neg, mul_neg]
    rw [e, e] at h1
    linarith
  · have h1 := (hasDerivAt_iff A C 0 0).mp (curvature (fun i => (ha i).le) hc.le).1
    rw [h1 x hx, h1 y hy]
  · exact slope_unique ha hc h ((le_abs_self q).trans_lt hq) hy hx

theorem abs_sin_sum_lt {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ) {k l : ι}
    (hk : k ∈ s) (hl : l ∈ s) (hkl : l ≠ k) (uk : sin (u k) ≠ 0) (ul : sin (u l) ≠ 0) :
    |sin (∑ i ∈ s, u i)| < ∑ i ∈ s, |sin (u i)| := by
  rw [← Finset.add_sum_erase s u hk, ← Finset.add_sum_erase s (fun i => |sin (u i)|) hk]
  set w := ∑ i ∈ s.erase k, u i
  have hw : |sin w| ≤ ∑ i ∈ s.erase k, |sin (u i)| := abs_sin_sum _ _
  have hr : 0 < ∑ i ∈ s.erase k, |sin (u i)| :=
    Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨l, Finset.mem_erase.mpr ⟨hkl, hl⟩, abs_pos.mpr ul⟩
  have h1 : |sin (u k + w)| ≤ |sin (u k)| * |cos w| + |cos (u k)| * |sin w| := by
    rw [sin_add, ← abs_mul, ← abs_mul]
    exact abs_add_le _ _
  have h2 : |sin (u k)| * |cos w| ≤ |sin (u k)| :=
    mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  rcases (abs_nonneg (sin w)).eq_or_lt with h | h
  · rw [← h, mul_zero] at h1
    linarith
  · have h3 : |cos (u k)| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]
      have := sin_sq_add_cos_sq (u k)
      have := sq_pos_of_ne_zero uk
      linarith
    have := mul_lt_of_lt_one_left h h3
    linarith

/-- Suppose the coefficients are positive and `a j` times the sum of the other three reciprocals
is at most one. Angles with total `π` and cost at most `2 a j` are then multiples of `2π` at every
index other than `j`. -/
theorem collapsed {a y : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) {j : Fin 4}
    (hj : a j * ∑ i ∈ Finset.univ.erase j, (a i)⁻¹ ≤ 1) (hy : ∑ i, y i = π)
    (hle : ∑ i, a i * (1 - cos (y i)) ≤ 2 * a j) :
    ∀ i, i ≠ j → sin (y i / 2) = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk, uk⟩ := hcon
  set s := Finset.univ.erase j
  have hks : k ∈ s := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
  set D := 1 - cos (∑ i ∈ s, y i)
  set Q := ∑ i ∈ s, a i * (1 - cos (y i))
  have hyj : cos (y j) = D - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hy
    rw [show y j = π - ∑ i ∈ s, y i by linarith, cos_pi_sub]
    ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hyj] at hle
  have hQ : Q ≤ a j * D := by linarith
  have h1 (i : Fin 4) : 0 ≤ a i * (1 - cos (y i)) :=
    mul_nonneg (ha i).le (sub_nonneg.mpr (cos_le_one _))
  by_cases hl : ∃ l ∈ s, l ≠ k ∧ sin (y l / 2) ≠ 0
  · obtain ⟨l, hls, hlk, ul⟩ := hl
    have h2 := abs_sin_sum_lt s (fun i => y i / 2) hks hls hlk uk ul
    rw [← Finset.sum_div] at h2
    have h3 : (∑ i ∈ s, |sin (y i / 2)|) ^ 2 ≤
        (∑ i ∈ s, (a i)⁻¹) * ∑ i ∈ s, a i * |sin (y i / 2)| ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => (inv_pos.mpr (ha i)).le)
        (fun i _ => mul_nonneg (ha i).le (sq_nonneg _))
        fun i _ => by rw [← mul_assoc, inv_mul_cancel₀ (ha i).ne', one_mul]
    have h4 : Q = 2 * ∑ i ∈ s, a i * |sin (y i / 2)| ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [half_angle]; ring
    have h5 : D = 2 * |sin ((∑ i ∈ s, y i) / 2)| ^ 2 := half_angle _
    have h6 := pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
    have h7 : D < (∑ i ∈ s, (a i)⁻¹) * Q := by
      rw [h4, h5]
      linarith
    have h8 := mul_lt_mul_of_pos_left h7 (ha j)
    have h9 := mul_le_mul_of_nonneg_right hj (Finset.sum_nonneg fun i (_ : i ∈ s) => h1 i)
    rw [one_mul, mul_assoc] at h9
    linarith
  · push Not at hl
    have h2 := abs_sin_sum s fun i => y i / 2
    have e : ∑ i ∈ s, |sin (y i / 2)| = |sin (y k / 2)| :=
      Finset.sum_eq_single_of_mem k hks fun i hi hik => by rw [hl i hi hik, abs_zero]
    rw [← Finset.sum_div, e] at h2
    have h3 : D ≤ 1 - cos (y k) := by
      rw [half_angle (y k), show D = _ from half_angle _]
      linarith [pow_le_pow_left₀ (abs_nonneg _) h2 2]
    have h4 : 0 < 1 - cos (y k) := by
      rw [half_angle]
      have := abs_pos.mpr uk
      positivity
    have h5 : a k * (1 - cos (y k)) ≤ Q := Finset.single_le_sum (fun i _ => h1 i) hks
    obtain ⟨l, hls, hlk⟩ : ∃ l ∈ s, l ≠ k := by
      have : 1 < s.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp
      exact Finset.exists_mem_ne this k
    have h6 : (a k)⁻¹ < ∑ i ∈ s, (a i)⁻¹ := by
      refine lt_of_lt_of_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset hks (Finset.singleton_subset_iff.mpr hls))
        fun i _ _ => (inv_pos.mpr (ha i)).le)
      rw [Finset.sum_pair (Ne.symm hlk)]
      linarith [inv_pos.mpr (ha l)]
    have h7 : a j < a k := by
      have h8 := (mul_lt_mul_of_pos_left h6 (ha j)).trans_le hj
      rwa [← div_eq_mul_inv, div_lt_one (ha k)] at h8
    nlinarith [mul_le_mul_of_nonneg_left h3 (ha j).le, mul_lt_mul_of_pos_right h7 h4]

/-- If the coefficients are positive and `a j` times the sum of the other three reciprocals
exceeds one, some angles with total `π` cost less than `2 a j`. -/
theorem spread {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) {j : Fin 4}
    (hj : 1 < a j * ∑ i ∈ Finset.univ.erase j, (a i)⁻¹) :
    ∃ y : Fin 4 → ℝ, ∑ i, y i = π ∧ ∑ i, a i * (1 - cos (y i)) < 2 * a j := by
  set s := Finset.univ.erase j
  set R := ∑ i ∈ s, (a i)⁻¹
  have hR : 0 < R := by
    by_contra h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (ha j).le (not_lt.mp h)]
  have small : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ 1 < a j * R * (1 - d ^ 2) := by
    have ht : Tendsto (fun d : ℝ => a j * R * (1 - d ^ 2)) (𝓝[>] 0) (𝓝 (a j * R)) := by
      have : Continuous (fun d : ℝ => a j * R * (1 - d ^ 2)) := by fun_prop
      exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have hI : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
    obtain ⟨d, h1, h2⟩ := ((ht.eventually_const_lt hj).and hI).exists
    exact ⟨d, h2.1, h2.2, h1⟩
  obtain ⟨d, hd, hd1, hgain⟩ := small
  let y (i : Fin 4) := if i = j then π - d else d / R * (a i)⁻¹
  have ys : ∑ i ∈ s, y i = d := by
    rw [Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi), ← Finset.mul_sum]
    exact div_mul_cancel₀ _ hR.ne'
  have yj : y j = π - d := ite_eq_left rfl
  refine ⟨y, by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ys, yj]; ring, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), yj, cos_pi_sub]
  have h1 : ∑ i ∈ s, a i * (1 - cos (y i)) ≤ d ^ 2 / (2 * R) := by
    calc
      _ ≤ ∑ i ∈ s, (d / R) ^ 2 / 2 * (a i)⁻¹ := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [show y i = d / R * (a i)⁻¹ from ite_eq_right (Finset.ne_of_mem_erase hi)]
        have h2 := one_sub_sq_div_two_le_cos (x := d / R * (a i)⁻¹)
        have h3 : a i * ((d / R * (a i)⁻¹) ^ 2 / 2) = (d / R) ^ 2 / 2 * (a i)⁻¹ := by
          have := (ha i).ne'
          field_simp
        rw [← h3]
        exact mul_le_mul_of_nonneg_left (by linarith) (ha i).le
      _ = _ := by
        rw [← Finset.mul_sum]
        change (d / R) ^ 2 / 2 * R = _
        field_simp
  have h2 : d ^ 2 / 2 * (1 - d ^ 2) ≤ 1 - cos d := by
    have h3 := sin_gt_sub_cube (half_pos hd)
    have h4 : 0 ≤ d / 2 - (d / 2) ^ 3 / 6 := by nlinarith [pow_le_one₀ (n := 2) hd.le hd1]
    have h5 := pow_le_pow_left₀ h4 h3.le 2
    rw [half_angle, sq_abs]
    nlinarith [sq_nonneg (d ^ 3), sq_nonneg (d ^ 2)]
  have h3 : d ^ 2 / (2 * R) < a j * (d ^ 2 / 2 * (1 - d ^ 2)) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hgain (sq_pos_of_pos hd)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (ha j).le]

theorem threshold {A : Angles} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) (j : Fin 4) :
    weight A C j ≤ 2 * susceptibility A C ↔
      weight A C j * ∑ i ∈ Finset.univ.erase j, (weight A C i)⁻¹ ≤ 1 := by
  have hw := weight_pos ha hc
  have hR : 0 < ∑ i, (weight A C i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hw i)) Finset.univ_nonempty
  rw [susceptibility_weight ha hc, ← div_eq_mul_inv, le_div_iff₀ hR,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), mul_add, mul_inv_cancel₀ (hw j).ne']
  constructor <;> intro h <;> linarith

/-- For positive coefficients the minimized energy is differentiable at `π` exactly when the
smallest of the four coefficients is at most twice the susceptibility. -/
theorem differentiableAt_pi {A : Angles} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    DifferentiableAt ℝ (minEnergy A C) π ↔ ∃ j, weight A C j ≤ 2 * susceptibility A C := by
  have hw := weight_pos ha hc
  constructor
  · intro hd
    by_contra hcon
    push Not at hcon
    obtain ⟨x, _, hx⟩ := exists_minimizer A C π
    have h1 := (hasDerivAt_iff A C π _).mp hd.hasDerivAt
    have hneg : Minimizer A C π (-x) := by
      have h2 := hx.neg
      intro y
      have e (z : Angles) : potential A C π z = potential A C (-π) z := by
        simp only [potential]
        rw [show π - ∑ i, z i = -π - ∑ i, z i + 2 * π by ring, cos_add_two_pi]
      rw [e, e]
      exact h2 y
    have h3 := h1 x hx
    have h4 := h1 _ hneg
    have h5 : sin (π - ∑ i, (-x) i) = -sin (π - ∑ i, x i) := by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, sub_neg_eq_add, sin_pi_sub]
      rw [add_comm, sin_add_pi]
    rw [h5, mul_neg, h3] at h4
    have h6 : C * sin (π - ∑ i, x i) = 0 := by linarith
    have hsin (i : Fin 4) : sin (four π x i) = 0 := by
      have := hx.slope i
      rw [h6] at this
      exact (mul_eq_zero.mp this).resolve_left (hw i).ne'
    have hj : ∃ j, cos (four π x j) = -1 := by
      by_contra hno
      push Not at hno
      have h7 (i : Fin 4) : cos (four π x i) = 1 :=
        (sin_eq_zero_iff_cos_eq.mp (hsin i)).resolve_right (hno i)
      have h8 := fold_sum Finset.univ (four π x)
      rw [four_sum, arccos_cos pi_pos.le le_rfl] at h8
      simp only [h7, arccos_one, Finset.sum_const_zero] at h8
      exact h8.not_gt pi_pos
    obtain ⟨j, hj⟩ := hj
    obtain ⟨y, hy, hlt⟩ := spread hw (j := j) (by
      have := mt (threshold ha hc j).mpr (hcon j).not_ge
      exact not_le.mp this)
    have h9 := hx.cost_le hy
    have h10 : weight A C j * (1 - cos (four π x j)) ≤
        ∑ i, weight A C i * (1 - cos (four π x i)) :=
      Finset.single_le_sum (f := fun i => weight A C i * (1 - cos (four π x i)))
        (fun i _ => mul_nonneg (hw i).le (sub_nonneg.mpr (cos_le_one _))) (Finset.mem_univ j)
    rw [hj] at h10
    linarith
  · rintro ⟨j, hj⟩
    refine HasDerivAt.differentiableAt (f' := 0) ((hasDerivAt_iff A C π 0).mpr fun x hx => ?_)
    have h1 : ∑ i, (Pi.single j π : Fin 4 → ℝ) i = π := by simp
    have h2 := hx.cost_le h1
    have h3 : ∑ i, weight A C i * (1 - cos ((Pi.single j π : Fin 4 → ℝ) i)) = 2 * weight A C j := by
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, cos_pi]
        ring
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi, cos_zero, sub_self, mul_zero]
      · simp
    have h4 := collapsed hw ((threshold ha hc j).mp hj) (four_sum π x) (h2.trans_eq h3)
    obtain ⟨i, hi⟩ := exists_ne j
    have h5 := hx.slope i
    have h6 : sin (four π x i) = 0 := by
      rw [show four π x i = 2 * (four π x i / 2) by ring, sin_two_mul, h4 i hi]
      ring
    rw [← h5, h6, mul_zero]

/-- Equal coefficients `(1,1,1)` and `C = 1` give a point of non-differentiability at `π`,
while `C = 1/3` does not. -/
theorem kink_examples :
    ¬ DifferentiableAt ℝ (minEnergy (fun _ => 1) 1) π ∧
    DifferentiableAt ℝ (minEnergy (fun _ => 1) (1 / 3)) π := by
  constructor
  · rw [differentiableAt_pi (fun _ => one_pos) one_pos]
    push Not
    intro j
    refine Fin.cases ?_ (fun i => ?_) j <;> norm_num [weight, susceptibility]
  · rw [differentiableAt_pi (fun _ => one_pos) (by norm_num)]
    exact ⟨0, by norm_num [weight, susceptibility]⟩

end Kink

section StrongCoupling

open LeanHEP.Topics.StrongCP.Extensions.T001_96 LeanHEP.Topics.StrongCP.Extensions.T001_99
  LeanHEP.Topics.StrongCP.Extensions.T001_110 LeanHEP.Topics.StrongCP.Extensions.T001_126

/-- For positive coefficients and `|q| ≤ π/2` there are angles with total exactly `q` and a
common slope. They minimize the mass term among all angles with that total. -/
theorem constrained_exists {A : Angles} {q : ℝ} (ha : ∀ i, 0 < A i) (hq : |q| ≤ π / 2) :
    ∃ (z : Angles) (s : ℝ), (∀ i, |z i| ≤ |q|) ∧ ∑ i, z i = q ∧ (∀ i, A i * sin (z i) = s) ∧
      ∀ y : Angles, ∑ i, y i = q → -∑ i, A i * cos (z i) ≤ -∑ i, A i * cos (y i) := by
  have pos {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ π / 2) : ∃ (z : Angles) (s : ℝ), (∀ i, |z i| ≤ |q|) ∧
      ∑ i, z i = q ∧ (∀ i, A i * sin (z i) = s) ∧
      ∀ y : Angles, ∑ i, y i = q → -∑ i, A i * cos (z i) ≤ -∑ i, A i * cos (y i) := by
    obtain ⟨z, s, hz, sz, hs⟩ := balanced_exists ha h0 hq
    refine ⟨z, s, fun i => ?_, sz, hs, fun y hy =>
      neg_le_neg (balanced_max (fun i => (ha i).le) hz hq sz hs hy)⟩
    rw [abs_of_nonneg (hz i), abs_of_nonneg h0, ← sz]
    exact Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ i)
  rcases le_total 0 q with h | h
  · exact pos h (by rwa [abs_of_nonneg h] at hq)
  · obtain ⟨z, s, h1, h2, h3, h4⟩ := pos (neg_nonneg.mpr h) (by rwa [abs_of_nonpos h] at hq)
    refine ⟨-z, -s, by simpa using h1, by simp [h2], fun i => ?_, fun y hy => ?_⟩
    · rw [Pi.neg_apply, sin_neg, mul_neg, h3]
    · have := h4 (-y) (by simp [hy])
      simpa using this

/-- Explicit rate for strong coupling. For positive masses, `C > 0` and `|q| < π/8` the stationary
point in the cube differs from the angles `z` with total `q`, common slope and `|z i| ≤ |q|` by at
most `(π/2) A j |q| / C` in every angle, for each `j`. -/
theorem strong_coupling_rate {A x z : Angles} {C q s : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C)
    (hq : |q| < π / 8) (hx : ∀ i, |x i| < π / 8) (cx : critical A C q x)
    (hz : ∀ i, |z i| ≤ |q|) (sz : ∑ i, z i = q) (hs : ∀ i, A i * sin (z i) = s) (i j : Fin 3) :
    |x i - z i| ≤ π / 2 * (A j * |q|) / C := by
  have hp := pi_pos
  obtain ⟨w, hw, -, hm⟩ := balanced_minimizer ha hc.le (hq.le.trans (by linarith))
  obtain rfl : x = w := critical_unique ha hc.le hq hx (fun i => (hw i).trans_lt hq) cx hm.critical
  have box {u : Angles} (hu : ∀ i, |u i| ≤ |q|) (i : Fin 3) : u i ∈ Set.Icc (-(π / 2)) (π / 2) := by
    have := abs_le.mp (hu i)
    constructor <;> linarith [this.1, this.2]
  have h1 := balanced_lipschitz ha (box hw) (box hz) cx hs i
  rw [sz, abs_sub_comm (∑ i, x i)] at h1
  set r := q - ∑ i, x i
  have hr := residual_small hq hx
  have h2 : 2 / π * |r| ≤ |sin r| := mul_abs_le_abs_sin (abs_le.mpr ⟨hr.1.le, hr.2.le⟩)
  have h3 : C * |sin r| ≤ A j * |q| := by
    rw [← abs_of_pos hc, ← abs_mul, ← cx j, abs_mul, abs_of_pos (ha j)]
    exact mul_le_mul_of_nonneg_left (abs_sin_le_abs.trans (hw j)) (ha j).le
  refine h1.trans ?_
  rw [le_div_iff₀ hc]
  calc
    |r| * C = π / 2 * (C * (2 / π * |r|)) := by field_simp
    _ ≤ π / 2 * (C * |sin r|) := by gcongr
    _ ≤ _ := by gcongr

/-- For positive masses the stationary point in the cube converges as `C → ∞`, uniformly for
`|q| < π/8`, to angles with total `q` that minimize the mass term among all angles with that
total. -/
theorem strong_coupling_uniform {A : Angles} (ha : ∀ i, 0 < A i) :
    ∃ z : ℝ → Angles, (∀ q, |q| < π / 8 → ∑ i, z q i = q ∧
      ∀ y : Angles, ∑ i, y i = q → -∑ i, A i * cos (z q i) ≤ -∑ i, A i * cos (y i)) ∧
    ∀ ε > 0, ∀ᶠ C in atTop, ∀ q, |q| < π / 8 → ∀ x : Angles, (∀ i, |x i| < π / 8) →
      critical A C q x → ∀ i, |x i - z q i| < ε := by
  have hp := pi_pos
  have h (q : ℝ) : ∃ z : Angles, |q| < π / 8 → ∃ s : ℝ, (∀ i, |z i| ≤ |q|) ∧ ∑ i, z i = q ∧
      (∀ i, A i * sin (z i) = s) ∧
      ∀ y : Angles, ∑ i, y i = q → -∑ i, A i * cos (z i) ≤ -∑ i, A i * cos (y i) := by
    by_cases hq : |q| < π / 8
    · obtain ⟨z, s, h⟩ := constrained_exists ha (hq.le.trans (by linarith))
      exact ⟨z, fun _ => ⟨s, h⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose z hz using h
  refine ⟨z, fun q hq => ?_, fun ε hε => ?_⟩
  · obtain ⟨s, -, h2, -, h4⟩ := hz q hq
    exact ⟨h2, h4⟩
  · have ht : Tendsto (fun C : ℝ => π / 2 * (A 0 * (π / 8)) / C) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [ht.eventually_lt_const hε, eventually_gt_atTop 0] with C h1 hc q hq x hx cx i
    obtain ⟨s, h2, h3, h4, -⟩ := hz q hq
    refine (strong_coupling_rate ha hc hq hx cx h2 h3 h4 i 0).trans_lt (lt_of_le_of_lt ?_ h1)
    have := (ha 0).le
    gcongr

end StrongCoupling

def exists_minimizer_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.exists_minimizer"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def hasDerivAt_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.hasDerivAt_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def minEnergy_massless_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.minEnergy_massless"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def curvature_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.curvature"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def theta_curvature_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.theta_curvature"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def energy_sandwich_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.energy_sandwich"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def box_exists_unique_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-30"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.box_exists_unique"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1663
    lineEnd := 1678
    latexLabel := some "mphi"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def balanced_minimizer_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-30"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.balanced_minimizer"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1663
    lineEnd := 1678
    latexLabel := some "mphi"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def deriv_inside_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.deriv_inside"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def differentiableAt_pi_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.differentiableAt_pi"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def kink_examples_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.kink_examples"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def constrained_exists_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-30"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.constrained_exists"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1663
    lineEnd := 1678
    latexLabel := some "mphi"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def strong_coupling_rate_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-30"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.strong_coupling_rate"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1663
    lineEnd := 1678
    latexLabel := some "mphi"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def strong_coupling_uniform_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-30"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_132.strong_coupling_uniform"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1663
    lineEnd := 1678
    latexLabel := some "mphi"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_132
