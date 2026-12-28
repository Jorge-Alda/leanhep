import LeanHEP.Topics.StrongCP.Extensions.T001_189

/-!
# Adversarial Audit Witness for `T001-189` (`R001-189`)

Independent witness file for the blind adversarial review `R001-189` of
`LeanHEP.Topics.StrongCP.Extensions.T001_189`.

We verify:
1. Non-vacuity and nonzero limiting value for `absolute_orders`
   (`discrete_absolute_orders_nonzero`) and `disjoint_union_integral`
   (`discrete_disjoint_union_zeroDensity_eq_one`) on `(ℕ, Measure.count)` with
   action `S(n) = n`, insertion `z(n) = 1`, reference volume `V₀ = 1`, and
   singleton partition `s(n) = {n}`, where both iterated limits equal
   `(1 : ℂ) ≠ 0` and integrating `zeroDensity` over
   `taggedMeasure Measure.count singletonCells` gives `(1 : ℂ)`.
2. Contrast witness on `(ℝ, volume)` for the isolated-zero profile
   `centralWell 1` with insertion `(Set.Icc (0 : ℝ) 1).indicator (fun _ => 1)`,
   where `null_separator_integral` and `density_integral_limit` give limiting
   value `(0 : ℂ)` (`isolated_well_limit_zero`).
3. Positive-measure barrier witness for `barrier_height_limit` on `(ℝ, volume)`
   with `B = Set.Icc (0 : ℝ) 1`, `g = (Set.Icc (0 : ℝ) 2).indicator (fun _ => 1)`,
   and `V = 1`, whose limit as `H → +∞` equals `(1 : ℂ)`
   (`positive_measure_barrier_witness`).
4. Explicit evaluation and positivity of `centralWellMass 1 1`
   (`centralWellMass_unit_eval`) and a boundary witness showing that
   `centralWellMass 1 ((n : ℝ) + 1)` tends to `0` as `n → ∞` while failing to
   be summable over `ℕ` (`centralWellMass_harmonic_tendsto_zero_not_summable`).
5. Concrete witnesses for `paired_orders`, `pairedCell_halves_diverge`,
   `pairedCutoff_with_fragment` (with `M n = n + 1`, `t = 1`, `k n = n`,
   `a n = 1`, `b n = 0`), and `pairedCutoff_single_no_common_limit` (with
   `M n = 1`, `t = 1`), together with strict boundary witnesses showing that
   `ht : 0 ≤ t` is needed in `pairedFragment_bound` (counterexample at
   `t = -1, n = 0, m = 1, k = 0, a = 0, b = 1`) and `hm : 0 < m` is needed in
   `pairedCell_eq` (at `m = 0`, `pairArea 1 0 0 0 = 0` via totalized division
   by `0` and the empty sum `pairedCell 1 0 0 = 0` differs from
   `(pairWeight 1 1 - pairWeight 1 0) / 2`).
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_189

open MeasureTheory Set Filter Topology Function
open LeanHEP.Topics.StrongCP.Extensions.T001_189

/-- Concrete nonnegative action `S(n) = n` on `ℕ`, vanishing solely at `0`. -/
def discreteAction (n : ℕ) : ℝ := (n : ℝ)

/-- Constant unit complex insertion on `ℕ`. -/
def discreteInsertion (_ : ℕ) : ℂ := 1

/-- Countable measurable singleton partition `n ↦ {n}` of `ℕ`. -/
def singletonCells (n : ℕ) : Set ℕ := {n}

lemma discrete_density_integrable :
    Integrable (density discreteAction discreteInsertion 1) Measure.count := by
  rw [integrable_count_iff]
  refine Summable.of_norm ?_
  have hgeom : Summable (fun n : ℕ => (Real.exp (-1)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  refine hgeom.congr fun n => ?_
  simp only [density, discreteAction, discreteInsertion, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Real.abs_exp, ← Real.exp_natCast_mul]
  congr 1
  ring

lemma discrete_zeroDensity_integral :
    (∫ n, zeroDensity discreteAction discreteInsertion n ∂Measure.count) = (1 : ℂ) := by
  have hind : zeroDensity discreteAction discreteInsertion =
      ({0} : Set ℕ).indicator (fun _ => (1 : ℂ)) := by
    funext n
    by_cases hn : n = 0 <;> simp [zeroDensity, discreteAction, discreteInsertion, hn]
  rw [hind, integral_indicator (measurableSet_singleton 0), setIntegral_const]
  simp [Measure.real]

lemma singletonCells_measurable (n : ℕ) : MeasurableSet (singletonCells n) :=
  measurableSet_singleton n

lemma singletonCells_pairwise_disjoint : Pairwise (Disjoint on singletonCells) := by
  intro i j hij
  exact Set.disjoint_singleton.mpr hij

lemma singletonCells_iUnion : (⋃ n, singletonCells n) = univ := by
  ext n
  simp [singletonCells]

/-- Non-vacuity and nonzero-limit witness for `absolute_orders` on `(ℕ, Measure.count)`:
both iterated limits of the cell sums exist and equal `(1 : ℂ) ≠ 0`. -/
theorem discrete_absolute_orders_nonzero :
    (∀ V ≥ (1 : ℝ),
      Tendsto (fun N => ∑ i ∈ Finset.range N,
        ∫ x in singletonCells i, density discreteAction discreteInsertion V x ∂Measure.count)
        atTop (𝓝 (∫ x, density discreteAction discreteInsertion V x ∂Measure.count))) ∧
    Tendsto (fun V => ∫ x, density discreteAction discreteInsertion V x ∂Measure.count)
      atTop (𝓝 (1 : ℂ)) ∧
    (∀ N,
      Tendsto (fun V => ∑ i ∈ Finset.range N,
        ∫ x in singletonCells i, density discreteAction discreteInsertion V x ∂Measure.count)
        atTop (𝓝 (∑ i ∈ Finset.range N,
          ∫ x in singletonCells i, zeroDensity discreteAction discreteInsertion x ∂Measure.count))) ∧
    Tendsto (fun N => ∑ i ∈ Finset.range N,
      ∫ x in singletonCells i, zeroDensity discreteAction discreteInsertion x ∂Measure.count)
      atTop (𝓝 (1 : ℂ)) ∧
    ((1 : ℂ) ≠ 0) := by
  have hord := absolute_orders
    (μ := Measure.count) (S := discreteAction) (z := discreteInsertion) (V₀ := 1)
    (measurable_of_countable _) (measurable_of_countable _)
    (.of_forall fun n => Nat.cast_nonneg n)
    discrete_density_integrable
    singletonCells_measurable singletonCells_pairwise_disjoint singletonCells_iUnion
  rw [discrete_zeroDensity_integral] at hord
  exact ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2, one_ne_zero⟩

/-- Non-vacuity witness for `disjoint_union_integral`: integrating `zeroDensity`
over the labelled disjoint union `(ℕ × ℕ, taggedMeasure Measure.count singletonCells)`
recovers the exact nonzero value `(1 : ℂ)`. -/
theorem discrete_disjoint_union_zeroDensity_eq_one :
    (∫ p, zeroDensity discreteAction discreteInsertion p.2
      ∂taggedMeasure Measure.count singletonCells) = (1 : ℂ) := by
  have hi : Integrable (zeroDensity discreteAction discreteInsertion) Measure.count :=
    zeroDensity_integrable (measurable_of_countable _) discrete_density_integrable
  rw [disjoint_union_integral Measure.count singletonCells_measurable
    singletonCells_pairwise_disjoint singletonCells_iUnion hi,
    discrete_zeroDensity_integral]

/-- Contrast witness on `(ℝ, volume)` for an isolated zero (`centralWell 1` on `[0, 1]`):
because `{x | centralWell 1 x = 0} = {1 / 2}` is Lebesgue-null, `null_separator_integral`
gives `∫ zeroDensity = 0` and `density_integral_limit` gives limit `0`. -/
theorem isolated_well_limit_zero :
    let z : ℝ → ℂ := (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ))
    (∫ x, zeroDensity (centralWell 1) z x) = 0 ∧
    Tendsto (fun V => ∫ x, density (centralWell 1) z V x) atTop (𝓝 (0 : ℂ)) := by
  intro z
  have hS_meas : Measurable (centralWell 1) := by
    unfold centralWell
    fun_prop
  have hz_meas : Measurable z := measurable_const.indicator measurableSet_Icc
  have hS_nonneg : ∀ᵐ x ∂volume, 0 ≤ centralWell 1 x :=
    .of_forall fun x => by
      unfold centralWell
      positivity
  have h0_int : Integrable (density (centralWell 1) z 0) volume := by
    have heq : density (centralWell 1) z 0 = z := by
      funext x
      simp [density]
    rw [heq]
    exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc
  have hzero_int : (∫ x, zeroDensity (centralWell 1) z x) = 0 := by
    have hnull : volume ({(1 / 2 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    have hsep := null_separator_integral volume hnull
      (f := zeroDensity (centralWell 1) z) (g := fun _ => (0 : ℂ)) (fun x hx => by
        have hne : centralWell 1 x ≠ 0 := by
          intro h
          apply hx
          simp only [Set.mem_singleton_iff]
          have habs : |2 * x - 1| = 0 := by
            simpa [centralWell] using h
          linarith [abs_eq_zero.mp habs]
        simp [zeroDensity, hne])
    simpa using hsep
  refine ⟨hzero_int, ?_⟩
  have hlim := density_integral_limit hS_meas hz_meas hS_nonneg h0_int
  rwa [hzero_int] at hlim

/-- Positive-measure barrier witness for `barrier_height_limit`: on `(ℝ, volume)`
with `B = [0, 1]`, `g = 1_{[0, 2]}`, and `V = 1`, raising the barrier height
`H → +∞` yields the complement integral `(1 : ℂ)`. -/
theorem positive_measure_barrier_witness :
    let B : Set ℝ := Set.Icc (0 : ℝ) 1
    let g : ℝ → ℂ := (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℂ))
    Tendsto (fun H : ℝ => ∫ x, Bᶜ.indicator g x +
      (Real.exp (-1 * H) : ℂ) * B.indicator g x) atTop (𝓝 (1 : ℂ)) := by
  intro B g
  have hg : Integrable g volume :=
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc
  have hlim := barrier_height_limit (μ := volume) (B := B) measurableSet_Icc hg (V := 1) zero_lt_one
  have hcompl : (∫ x in Bᶜ, g x) = (1 : ℂ) := by
    rw [← integral_indicator measurableSet_Icc.compl]
    have hind : Bᶜ.indicator g = (Set.Ioc (1 : ℝ) 2).indicator (fun _ => (1 : ℂ)) := by
      funext x
      by_cases hx1 : x ∈ Set.Ioc (1 : ℝ) 2
      · have hx2 : x ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hx1.1], hx1.2⟩
        have hxB : x ∉ B := fun h => by linarith [hx1.1, h.2]
        simp [g, hx1, hx2, hxB]
      · simp only [Set.indicator_of_notMem hx1]
        by_cases hxB : x ∈ B
        · simp [hxB]
        · simp only [Set.mem_compl_iff, hxB, not_false_eq_true, Set.indicator_of_mem]
          have hx2 : x ∉ Set.Icc (0 : ℝ) 2 := by
            intro h2
            apply hx1
            refine ⟨?_, h2.2⟩
            by_contra hle
            exact hxB ⟨h2.1, le_of_not_gt hle⟩
          simp [g, hx2]
    rw [hind, integral_indicator measurableSet_Ioc, setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
    norm_num
  rwa [hcompl] at hlim

/-- Explicit evaluation and positivity witness for `centralWellMass` at `t = 1, a = 1`. -/
theorem centralWellMass_unit_eval :
    centralWellMass 1 1 = 1 - Real.exp (-1) ∧ 0 < centralWellMass 1 1 := by
  refine ⟨?_, centralWellMass_pos zero_lt_one zero_lt_one⟩
  simpa using centralWellMass_eq (t := 1) (a := 1) zero_lt_one zero_lt_one

/-- Scope/boundary witness for `centralWellMass_growing`: with `t = 1` and linearly
growing heights `a(n) = n + 1`, the cell masses tend to `0` yet are NOT summable
over `ℕ` (by comparison with the harmonic series). -/
theorem centralWellMass_harmonic_tendsto_zero_not_summable :
    Tendsto (fun n : ℕ => centralWellMass 1 ((n : ℝ) + 1)) atTop (𝓝 0) ∧
    ¬ Summable (fun n : ℕ => centralWellMass 1 ((n : ℝ) + 1)) := by
  have ha_tendsto : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨centralWellMass_growing zero_lt_one ha_tendsto, ?_⟩
  intro hsum
  have hpos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hle : ∀ n : ℕ, (1 - Real.exp (-1)) * (1 / ((n : ℝ) + 1)) ≤
      centralWellMass 1 ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [centralWellMass_eq zero_lt_one hn, one_mul, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hn.le
    have hexp : Real.exp (-((n : ℝ) + 1)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hharm_scaled : Summable (fun n : ℕ => (1 - Real.exp (-1)) * (1 / ((n : ℝ) + 1))) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle hsum
  have hharm_shift : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
    simpa [inv_mul_cancel_left₀ hpos.ne'] using hharm_scaled.mul_left (1 - Real.exp (-1))⁻¹
  let s : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)
  have hs_lim : Tendsto s atTop (𝓝 (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1))) :=
    hharm_shift.hasSum.tendsto_sum_nat
  have hs2_lim : Tendsto (fun N => s (2 * N)) atTop (𝓝 (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1))) :=
    hs_lim.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hdiff_lim : Tendsto (fun N => s (2 * N) - s N) atTop (𝓝 0) := by
    simpa using hs2_lim.sub hs_lim
  have hdiff_ge : ∀ N : ℕ, 1 ≤ N → (1 / 2 : ℝ) ≤ s (2 * N) - s N := by
    intro N hN
    have hsplit : s (2 * N) - s N = ∑ k ∈ Finset.Ico N (2 * N), (1 : ℝ) / ((k : ℝ) + 1) := by
      have hadd := Finset.sum_range_add_sum_Ico (fun k => (1 : ℝ) / ((k : ℝ) + 1)) (by omega : N ≤ 2 * N)
      dsimp [s]
      linarith
    rw [hsplit]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    calc
      (1 / 2 : ℝ) = ∑ _k ∈ Finset.Ico N (2 * N), (1 : ℝ) / (2 * (N : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 * N - N = N by omega, nsmul_eq_mul]
        field_simp [hNpos.ne']
      _ ≤ ∑ k ∈ Finset.Ico N (2 * N), (1 : ℝ) / ((k : ℝ) + 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hklt : k < 2 * N := (Finset.mem_Ico.mp hk).2
        have hkle : (k : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast hklt
        exact one_div_le_one_div_of_le (by positivity) hkle
  have hle0 : (1 / 2 : ℝ) ≤ 0 :=
    ge_of_tendsto hdiff_lim (eventually_atTop.mpr ⟨1, hdiff_ge⟩)
  norm_num at hle0

/-- Concrete witness for `paired_orders`, `pairedCell_halves_diverge`, and
`pairedCutoff_with_fragment` with linearly growing pair counts `M(n) = n + 1`,
`t = 1`, `k(n) = n`, `a(n) = 1`, and `b(n) = 0`. -/
theorem paired_linear_orders_and_fragment_witness :
    let M : ℕ → ℕ := fun n => n + 1
    (∀ t, Tendsto (pairedCutoff t M) atTop (𝓝 ((1 - pairWeight t 0) / 2))) ∧
    Tendsto (fun t => (1 - pairWeight t 0) / 2) atTop (𝓝 (1 / 2 : ℝ)) ∧
    (∀ N, Tendsto (fun t => pairedCutoff t M N) atTop (𝓝 0)) ∧
    ((1 / 2 : ℝ) ≠ 0) ∧
    (¬ Summable (fun n => pairWeight 1 (n + 1) / 2) ∧
      ¬ Summable (fun n => pairWeight 1 n / 2)) ∧
    Tendsto (fun n => pairedCutoff 1 M n + pairedFragment 1 n (M n) n 1 0)
      atTop (𝓝 ((1 - Real.exp (-1)) / 2)) := by
  intro M
  have hM : ∀ n, 0 < M n := fun n => Nat.succ_pos n
  have hord := paired_orders M hM
  have hM_tendsto : Tendsto M atTop atTop := tendsto_add_atTop_nat 1
  have hfrag := pairedCutoff_with_fragment 1 zero_le_one M (fun n => n) hM hM_tendsto
    (fun n => Nat.le_succ n) (fun _ => 1) (fun _ => 0)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ => ⟨le_rfl, zero_le_one⟩)
  have hpw0 : pairWeight 1 0 = Real.exp (-1) := by
    simp [pairWeight]
  rw [hpw0] at hfrag
  exact ⟨hord.1, hord.2.1, hord.2.2.1, by norm_num, pairedCell_halves_diverge 1, hfrag⟩

/-- Concrete witness at `t = 1` with `M(n) = 1`: endpoint and midpoint exhaustions
converge to distinct values differing by `1/2`, and no common limit exists. -/
theorem paired_single_pair_endpoint_vs_midpoint_witness :
    Tendsto (pairedCutoff 1 (fun _ => 1)) atTop (𝓝 ((1 - Real.exp (-1)) / 2)) ∧
    Tendsto (fun n => pairedCutoff 1 (fun _ => 1) n + pairedFragment 1 n 1 0 1 0)
      atTop (𝓝 ((1 - Real.exp (-1)) / 2 + 1 / 2)) ∧
    (¬ ∃ L : ℝ, Tendsto (pairedCutoff 1 (fun _ => 1)) atTop (𝓝 L) ∧
      Tendsto (fun n => pairedCutoff 1 (fun _ => 1) n + pairedFragment 1 n 1 0 1 0)
        atTop (𝓝 L)) := by
  have hpw0 : pairWeight 1 0 = Real.exp (-1) := by
    simp [pairWeight]
  have hend := pairedCutoff_tendsto_width (fun _ => 1) (fun _ => zero_lt_one) 1
  have hmid := pairedCutoff_single_midpoints 1
  rw [hpw0] at hend hmid
  exact ⟨hend, hmid, pairedCutoff_single_no_common_limit 1⟩

/-- Boundary witness showing that `ht : 0 ≤ t` is essential for `pairedFragment_bound`:
at `t = -1, n = 0, m = 1, k = 0, a = 0, b = 1`, the bound strictly fails because
`exp(1/2) > 1`. -/
theorem pairedFragment_bound_fails_at_neg_time :
    |(pairWeight (-1) (0 + 1) - pairWeight (-1) 0) / 2| + 1 / (2 * ((1 : ℕ) : ℝ)) <
      |pairedFragment (-1) 0 1 0 0 1| := by
  rw [pairedFragment_eq]
  have hpw0 : pairWeight (-1) 0 = Real.exp 1 := by
    norm_num [pairWeight]
  have hpw1 : pairWeight (-1) (0 + 1) = Real.exp (1 / 2) := by
    norm_num [pairWeight]
  rw [hpw0, hpw1]
  have h1 : Real.exp (1 / 2) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  have h2 : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  have h3 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hdiff : (Real.exp (1 / 2) - Real.exp 1) / 2 < 0 := by linarith
  have hfrag : ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) * ((Real.exp (1 / 2) - Real.exp 1) / 2) +
      (0 * Real.exp (1 / 2) - 1 * Real.exp 1) / (2 * ((1 : ℕ) : ℝ)) = -(Real.exp 1 / 2) := by
    norm_num
    ring
  rw [hfrag, abs_of_neg hdiff, abs_neg, abs_of_pos (by positivity)]
  linarith

/-- Boundary witness showing that `hm : 0 < m` is essential for `pairedCell_eq`:
at `m = 0`, `pairArea 1 0 0 0 = 0` via Lean's totalized division by `0` in the
integration bounds, and the empty sum `pairedCell 1 0 0 = 0` differs from
`(pairWeight 1 1 - pairWeight 1 0) / 2`. -/
theorem pairedCell_zero_pairs_junk_witness :
    pairArea 1 0 0 0 = 0 ∧
    pairedCell 1 0 0 = 0 ∧
    pairedCell 1 0 0 ≠ (pairWeight 1 (0 + 1) - pairWeight 1 0) / 2 := by
  have harea : pairArea 1 0 0 0 = 0 := by
    simp [pairArea_eq]
  have hzero : pairedCell 1 0 0 = 0 := by
    simp [pairedCell]
  refine ⟨harea, hzero, ?_⟩
  rw [hzero]
  have hlt : pairWeight 1 0 < pairWeight 1 (0 + 1) := by
    unfold pairWeight
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

end LeanHEP.Topics.StrongCP.Audits.R001_189
