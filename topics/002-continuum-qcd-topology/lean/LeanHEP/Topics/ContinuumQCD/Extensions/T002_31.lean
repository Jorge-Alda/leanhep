/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_22
import Mathlib.Probability.Independence.Basic

/-!
# Real zeros for a periodic chain of local charges

On a ring of positive length, let each edge carry the sum of its two endpoint
spins. The spins are independent fair signs. Each spin occurs twice in the
total charge. Edge families with disjoint endpoints are independent. For
lengths at least three, consecutive edge charges have covariance one. The
nearest real zero of the normalized tilt stays at distance π/4. For comparison, the sum of one copy of a single shared fair sign
per site has nearest-zero distance π/(2n) at positive length n.

The normalized tilt is the probability-law integral of T002-22. Its connection
with the finite-regulator normalization in `YM.Massive.Regulator.partition`
is described by `T002_22.unit_rate_radius`. All results here concern the
specified one-dimensional probability laws.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_31

open T002_22

/-- The two endpoint spins of edge `i` are read cyclically. -/
def edgeCharge {n : ℕ} [NeZero n] (i : Fin n) (x : Fin n → Bool) : ℝ :=
  signCharge 1 (x i) + signCharge 1 (x (i + 1))

/-- The vertex signs used by the edges indexed by `s`, including the periodic edge. -/
def edgeEndpoints {n : ℕ} [NeZero n] (s : Finset (Fin n)) : Finset (Fin n) :=
  s ∪ s.image (fun i ↦ i + 1)

/-- Edge-charge vectors on two sets of edges are independent whenever their sets of
incident vertices are disjoint. The edges within either set may share vertices. -/
theorem edgeCharge_groups_independent {n : ℕ} [NeZero n] (s t : Finset (Fin n))
    (hst : Disjoint (edgeEndpoints s) (edgeEndpoints t)) :
    IndepFun (fun (x : Fin n → Bool) (i : s) ↦ edgeCharge (i : Fin n) x)
      (fun (x : Fin n → Bool) (i : t) ↦ edgeCharge (i : Fin n) x)
      (productLaw fairSignLaw n) := by
  let readEdges (u : Finset (Fin n)) (x : edgeEndpoints u → Bool) (i : u) : ℝ :=
    signCharge 1 (x ⟨i.val, Finset.mem_union_left _ i.property⟩) +
      signCharge 1 (x ⟨i.val + 1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property)⟩)
  have hread (u : Finset (Fin n)) : Measurable (readEdges u) :=
    measurable_pi_lambda _ fun _ ↦
      ((Measurable.of_discrete (f := signCharge 1)).comp (measurable_pi_apply _)).add
        ((Measurable.of_discrete (f := signCharge 1)).comp (measurable_pi_apply _))
  have hcoord : iIndepFun (fun (i : Fin n) (x : Fin n → Bool) ↦ x i)
      (productLaw fairSignLaw n) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  exact (hcoord.indepFun_finset _ _ hst (fun i ↦ measurable_pi_apply i)).comp
    (hread s) (hread t)

theorem coordinate_pair_mean {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (∫ x, signCharge 1 (x i) * signCharge 1 (x j)
      ∂Measure.pi (fun _ : Fin n ↦ fairSignLaw)) = 0 := by
  let f (k : Fin n) (b : Bool) : ℝ := if k ∈ ({i, j} : Finset (Fin n)) then signCharge 1 b else 1
  have hp (x : Fin n → Bool) : (∏ k, f k (x k)) = signCharge 1 (x i) * signCharge 1 (x j) := by
    simp only [f, Fintype.prod_ite_mem]
    simp [hij]
  simp_rw [← hp]
  rw [integral_fintype_prod_eq_prod f]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [f] using fairSign_mean 1)

theorem edgeCharge_mean {n : ℕ} [NeZero n] (i : Fin n) :
    (∫ x, edgeCharge i x ∂Measure.pi (fun _ : Fin n ↦ fairSignLaw)) = 0 := by
  have hz (k : Fin n) : (∫ x, signCharge 1 (x k) ∂Measure.pi (fun _ : Fin n ↦ fairSignLaw)) = 0 :=
    (integral_comp_eval (μ := fun _ : Fin n ↦ fairSignLaw) (i := k) Measurable.of_discrete.aestronglyMeasurable).trans (fairSign_mean 1)
  simp only [edgeCharge, integral_add Integrable.of_finite Integrable.of_finite, hz, add_zero]

/-- Every pair of consecutive edge charges has covariance one on cycles of length at least three. -/
theorem adjacent_edgeCharge_covariance {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    let μ := Measure.pi (fun _ : Fin n ↦ fairSignLaw)
    (∫ x, edgeCharge i x * edgeCharge (i + 1) x ∂μ) -
      (∫ x, edgeCharge i x ∂μ) * (∫ x, edgeCharge (i + 1) x ∂μ) = 1 := by
  dsimp only
  rw [edgeCharge_mean, zero_mul, sub_zero]
  have hstep (k : Fin n) : k ≠ k + 1 := by
    intro h
    have hc : (0 : Fin n) = 1 := add_left_cancel (a := k) (by simpa using h)
    have hv := congrArg Fin.val hc
    change 0 = 1 % n at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have htwo : i ≠ i + 1 + 1 := by
    intro h
    have hc : (0 : Fin n) = 1 + 1 :=
      add_left_cancel (a := i) (by simpa only [add_zero, add_assoc] using h)
    have hv := congrArg Fin.val hc
    change 0 = (1 % n + 1 % n) % n at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hs (b : Bool) : signCharge 1 b * signCharge 1 b = 1 := by cases b <;> norm_num [signCharge]
  simp only [edgeCharge, add_mul, mul_add, hs, integral_add Integrable.of_finite Integrable.of_finite,
    coordinate_pair_mean _ _ (hstep i), coordinate_pair_mean _ _ htwo,
    coordinate_pair_mean _ _ (hstep (i + 1)), integral_const, probReal_univ, one_smul,
    zero_add, add_zero]

/-- Each spin contributes twice, including on the one-site ring. -/
theorem sum_edgeCharge {n : ℕ} [NeZero n] (x : Fin n → Bool) :
    ∑ i, edgeCharge i x = totalCharge n (signCharge 2) x := by
  have shift := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => signCharge 1 (x i))
  change ∑ i, signCharge 1 (x (i+1)) = ∑ i, signCharge 1 (x i) at shift
  have double (b : Bool) : signCharge 2 b = signCharge 1 b + signCharge 1 b := by
    cases b <;> norm_num [signCharge]
  simp only [edgeCharge, totalCharge, double, Finset.sum_add_distrib]
  rw [shift]

/-- At every real parameter, the normalized tilt of the edge sum factors
over the underlying independent spins. -/
theorem chain_tilt {n : ℕ} [NeZero n] (t : ℝ) :
    tilt (productLaw fairSignLaw n) (fun x => ∑ i, edgeCharge i x) t =
      (Real.cos (2 * t) : ℂ) ^ n := by
  simp_rw [sum_edgeCharge]
  rw [productLaw, product_tilt, fairSign_tilt]

/-- The nearest real zero is at distance π/4 for every nonempty ring. -/
theorem chain_zeroDistance {n : ℕ} [NeZero n] :
    zeroDistance (tilt (productLaw fairSignLaw n) (fun x => ∑ i, edgeCharge i x)) =
      ENNReal.ofReal (Real.pi / 4) := by
  apply zeroDistance_of_first_zero (by positivity)
  · intro t ht
    rw [chain_tilt]
    apply pow_ne_zero _ (cos_ne_zero_of_abs_lt ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [chain_tilt]
    have h : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    simp [h, NeZero.ne n]

/-- For `n > 0`, summing one copy per site of a single shared fair sign gives
a sign of amplitude `n`. Its nearest real zero is at distance π/(2n). -/
theorem shared_zeroDistance {n : ℕ} (hn : 0 < n) :
    zeroDistance (tilt fairSignLaw (fun b => ∑ _i : Fin n, signCharge 1 b)) =
      ENNReal.ofReal (Real.pi / (2 * (n : ℝ))) := by
  have h (b : Bool) : (∑ _i : Fin n, signCharge 1 b) = signCharge (n : ℝ) b := by
    cases b <;> simp [signCharge]
  simp_rw [h]
  exact (sign_zeroDistance_comparison hn).2

/-- As the length `k+1` increases, the local-chain radius stays at π/4
and the radius of the shared-spin chain tends to zero. -/
theorem radius_limits :
    Tendsto (fun k : ℕ => zeroDistance (tilt (productLaw fairSignLaw (k+1))
      (fun x => ∑ i, edgeCharge i x))) atTop (𝓝 (ENNReal.ofReal (Real.pi / 4))) ∧
    Tendsto (fun k : ℕ => zeroDistance (tilt fairSignLaw
      (fun b => ∑ _i : Fin (k+1), signCharge 1 b))) atTop (𝓝 0) := by
  constructor
  · simpa only [chain_zeroDistance] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ENNReal.ofReal (Real.pi / 4)) atTop _)
  · simp_rw [shared_zeroDistance (Nat.succ_pos _)]
    have h := (tendsto_const_div_atTop_nhds_zero_nat (Real.pi / 2)).comp
      (tendsto_add_atTop_nat 1)
    have h' : Tendsto (fun k : ℕ => Real.pi / (2 * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, div_div] using h
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h'

def t002_31_provenance : LeanProvenance where
  localDecl := ``radius_limits
  sources := [{moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition}]
  signedBy := {github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra}

run_cmd do
  for source in t002_31_provenance.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_31
