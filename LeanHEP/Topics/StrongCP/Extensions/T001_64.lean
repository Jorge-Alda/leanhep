/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_48

/-!
# Testing cluster cancellation with positive and summable weights

Ai:2024cnp, cpconservation.tex L606–613, EQ-10 and ASSUMP-05.
The integer model of T001-48 compares the same observable for two exterior
weights whenever both denominators are nonzero. Positive two-point tests
already recover all the minors needed for the classification. For an ℓ¹
exterior we additionally require absolute convergence of the weighted rows.
Neither continuum clustering nor fractional boundary windings enter here.

T001-64 by @philip-soerensen-physics, GPT-6.3-Astra, Ultra.
-/

namespace LeanHEP.Topics.StrongCP.ClusterCancellation.Tests

open SectorWeights
open scoped NNReal
noncomputable section

def embed (a : ℤ →₀ ℝ≥0) : ℤ →₀ ℂ :=
  a.mapRange (fun t : ℝ≥0 => ((t : ℝ) : ℂ)) (by simp)

def PositiveTests (f : ℤ → ℂ) : Prop :=
  ∀ (a b d : ℤ →₀ ℝ≥0) (O : ℤ → ℂ),
    clusterDen f (embed a) (embed b) ≠ 0 →
    clusterDen f (embed a) (embed d) ≠ 0 →
    clusterNum f (embed a) (embed b) O / clusterDen f (embed a) (embed b) =
    clusterNum f (embed a) (embed d) O / clusterDen f (embed a) (embed d)

def Form (f : ℤ → ℂ) : Prop :=
  f = 0 ∨ ∃ c r : ℂ, c ≠ 0 ∧ r ≠ 0 ∧ ∀ k : ℤ, f k = c * r ^ k

/-- Only one local test and two point exteriors are needed for each minor. -/
def Probes (f : ℤ → ℂ) : Prop :=
  ∀ (k : ℕ) (n m : ℤ) (O : ℤ → ℂ),
  let a := Finsupp.single 0 (k : ℂ) + Finsupp.single n (1 : ℂ)
  let b := Finsupp.single (0 : ℤ) (1 : ℂ)
  let d := Finsupp.single m (1 : ℂ)
  clusterDen f a b ≠ 0 → clusterDen f a d ≠ 0 →
  clusterNum f a b O / clusterDen f a b = clusterNum f a d O / clusterDen f a d

lemma embed_apply (a : ℤ →₀ ℝ≥0) (j : ℤ) :
    embed a j = ((a j : ℝ) : ℂ) := rfl

lemma embed_add (a b : ℤ →₀ ℝ≥0) : embed (a + b) = embed a + embed b := by
  ext1 j
  simp [embed_apply]

lemma embed_single (i : ℤ) (t : ℝ≥0) :
    embed (Finsupp.single i t) = Finsupp.single i ((t : ℝ) : ℂ) := by
  ext1 j
  by_cases hi : i = j <;> simp [embed_apply, hi]

theorem positive_probes {f : ℤ → ℂ} (h : PositiveTests f) : Probes f := by
  intro k n m O
  have H := h (Finsupp.single 0 (k : ℝ≥0) + Finsupp.single n 1)
      (Finsupp.single 0 1) (Finsupp.single m 1) O
  rw [embed_add, embed_single, embed_single, embed_single, embed_single] at H
  push_cast at H
  exact H

/-- If the slope vanishes we need a nonzero constant. Otherwise take a
natural coefficient larger than the norm of the only possible root. -/
lemma avoid {u v : ℂ} {k : ℕ} (h : u ≠ 0 ∨ v ≠ 0) (hk : ‖-v / u‖ < (k : ℝ)) :
    (k : ℂ) * u + v ≠ 0 := by
  by_cases hu : u = 0
  · simpa [hu] using h.resolve_left (not_not.mpr hu)
  intro he
  have e : (k : ℂ) = -v / u := (eq_div_iff hu).mpr (eq_neg_of_add_eq_zero_left he)
  rw [← e, Complex.norm_natCast] at hk
  exact lt_irrefl _ hk

theorem minor {f : ℤ → ℂ} (h : Probes f) (n m : ℤ) :
    f 0 * f (n + m) = f n * f m := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases h₁ : f 0 ≠ 0 ∨ f n ≠ 0
  · by_cases h₂ : f m ≠ 0 ∨ f (n + m) ≠ 0
    · obtain ⟨k, hk⟩ := exists_nat_gt (max ‖-f n / f 0‖ ‖-f (n + m) / f m‖)
      obtain ⟨hp, hq⟩ := max_lt_iff.mp hk
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ((norm_nonneg _).trans_lt hp))
      have hd := avoid h₁ hp
      have he := avoid h₂ hq
      have e := h k n m (fun j => if j = 0 then 1 else 0)
      simp only [clusterDen_two_point, add_zero, clusterNum_two_point_delta0 _ _ hn] at e
      have eq := (div_eq_div_iff hd he).mp (e hd he)
      apply mul_left_cancel₀ hk0
      linear_combination eq
    · push Not at h₂
      rw [h₂.1, h₂.2, mul_zero, mul_zero]
  · push Not at h₁
    rw [h₁.1, h₁.2, zero_mul, zero_mul]

theorem probes_form {f : ℤ → ℂ} (h : Probes f) : Form f := by
  by_cases h0 : f 0 = 0
  · left
    ext1 n
    have e := minor h n n
    rw [h0, zero_mul] at e
    exact (mul_self_eq_zero.mp e.symm)
  right
  have hm : SectorMultiplicative (fun j => f j / f 0) := by
    intro n m
    field_simp [h0]
    linear_combination minor h n m
  obtain ⟨hr, he⟩ := hm.eq_zpow_of_map_zero (div_self h0)
  refine ⟨f 0, f 1 / f 0, h0, hr, fun n => ?_⟩
  rw [← he n, mul_div_cancel₀ _ h0]

theorem positive_iff (f : ℤ → ℂ) : PositiveTests f ↔ Form f :=
  ⟨fun h => probes_form (positive_probes h), fun h a b d =>
    (finiteClusterCancellable_iff f).mpr h (embed a) (embed b) (embed d)⟩

/-- Row convergence is explicit. ℓ¹ alone need not control a growing character. -/
def Admissible (f b : ℤ → ℂ) : Prop :=
  (Summable fun m => ‖b m‖) ∧ ∀ n : ℤ, Summable fun m => ‖f (n + m) * b m‖

def row (f b : ℤ → ℂ) (n : ℤ) := ∑' m, f (n + m) * b m

def den (f : ℤ → ℂ) (a : ℤ →₀ ℂ) (b : ℤ → ℂ) :=
  a.sum fun n t => row f b n * t

def num (f : ℤ → ℂ) (a : ℤ →₀ ℂ) (b O : ℤ → ℂ) :=
  a.sum fun n t => row f b n * t * O n

def SummableTests (f : ℤ → ℂ) : Prop :=
  ∀ (a : ℤ →₀ ℂ) (b d O : ℤ → ℂ), Admissible f b → Admissible f d →
    den f a b ≠ 0 → den f a d ≠ 0 →
    num f a b O / den f a b = num f a d O / den f a d

def point (j m : ℤ) : ℂ := if m = j then 1 else 0

lemma admissible_point (f : ℤ → ℂ) (j : ℤ) : Admissible f (point j) := by
  constructor
  · simpa [point, apply_ite norm] using (hasSum_ite_eq j (1 : ℝ)).summable
  intro n
  apply (hasSum_ite_eq j ‖f (n + j)‖).summable.congr
  intro m
  by_cases hm : m = j <;> simp [point, hm]

lemma row_point (f : ℤ → ℂ) (j n : ℤ) : row f (point j) n = f (n + j) := by
  simp [row, point, mul_ite]

lemma den_point (f : ℤ → ℂ) (a : ℤ →₀ ℂ) (j : ℤ) :
    den f a (point j) = clusterDen f a (Finsupp.single j 1) := by
  simp only [den, row_point, clusterDen_single_right]

lemma num_point (f : ℤ → ℂ) (a : ℤ →₀ ℂ) (j : ℤ) (O : ℤ → ℂ) :
    num f a (point j) O = clusterNum f a (Finsupp.single j 1) O := by
  simp only [num, row_point, clusterNum_single_right]

lemma row_finite (f : ℤ → ℂ) (b : ℤ →₀ ℂ) (n : ℤ) :
    row f b n = b.sum (fun m t => f (n + m) * t) := by
  apply tsum_eq_sum
  intro m hm
  rw [Finsupp.notMem_support_iff.mp hm, mul_zero]

/-- The extension agrees exactly with both finite sums before taking ratios. -/
theorem finite_bridge (f : ℤ → ℂ) (a b : ℤ →₀ ℂ) (O : ℤ → ℂ) :
    den f a b = clusterDen f a b ∧ num f a b O = clusterNum f a b O := by
  simp only [den, num, clusterDen, clusterNum, row_finite, Finsupp.sum, Finset.sum_mul]
  constructor <;> refine Finset.sum_congr rfl fun n _ => ?_ <;>
    refine Finset.sum_congr rfl fun m _ => ?_ <;> ring

theorem summable_probes {f : ℤ → ℂ} (h : SummableTests f) : Probes f := by
  intro k n m O
  have e := h (Finsupp.single 0 (k : ℂ) + Finsupp.single n 1) (point 0) (point m) O
      (admissible_point _ _) (admissible_point _ _)
  simp only [den_point, num_point] at e
  exact e

/-- Any bounded sector function admits every absolutely summable exterior. -/
theorem admissible_bounded {f b : ℤ → ℂ} {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C)
    (hb : Summable fun m => ‖b m‖) : Admissible f b := by
  refine ⟨hb, fun n => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => ?_) (hb.mul_left C)⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)

theorem admissible_unit (c r : ℂ) (hr : ‖r‖ = 1) {b : ℤ → ℂ}
    (hb : Summable fun m => ‖b m‖) : Admissible (fun i => c * r ^ i) b :=
  admissible_bounded (C := ‖c‖) (by intro i; simp [norm_zpow, hr]) hb

/-- At each n we have a genuine HasSum, even when the common factor is zero. -/
theorem row_sum {f b : ℤ → ℂ} {r : ℂ} (hr : r ≠ 0)
    (hf : ∀ k, f k = f 0 * r ^ k) (hb : Admissible f b) (n : ℤ) :
    HasSum (fun m => f (n + m) * b m) (row f b 0 * r ^ n) := by
  apply ((hb.2 0).of_norm.hasSum.mul_right (r ^ n)).congr_fun
  intro m
  rw [zero_add, hf (n + m), hf m, zpow_add₀ hr]
  ring

lemma factored {f b : ℤ → ℂ} {r : ℂ} (hr : r ≠ 0)
    (hf : ∀ k, f k = f 0 * r ^ k) (hb : Admissible f b)
    (a : ℤ →₀ ℂ) (O : ℤ → ℂ) :
    num f a b O = row f b 0 * (a.sum fun n t => r ^ n * t * O n) ∧
    den f a b = row f b 0 * (a.sum fun n t => r ^ n * t) := by
  have he (n : ℤ) : row f b n = row f b 0 * r ^ n := (row_sum hr hf hb n).tsum_eq
  simp only [num, den, Finsupp.sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_congr rfl fun n _ => ?_ <;> rw [he n] <;> ring

theorem summable_iff (f : ℤ → ℂ) : SummableTests f ↔ Form f := by
  refine ⟨fun h => probes_form (summable_probes h), ?_⟩
  rintro (rfl | ⟨c, r, _, hr, hf⟩) a b d O hb hd h₁ h₂
  · simp [den, row, Finsupp.sum] at h₁
  have h (k : ℤ) : f k = f 0 * r ^ k := by rw [hf k, hf 0, zpow_zero, mul_one]
  obtain ⟨nb, db⟩ := factored hr h hb a O
  obtain ⟨nd, dd⟩ := factored hr h hd a O
  rw [db] at h₁
  rw [dd] at h₂
  rw [nb, db, nd, dd, mul_div_mul_left _ _ (left_ne_zero_of_mul h₁),
    mul_div_mul_left _ _ (left_ne_zero_of_mul h₂)]

theorem classification (f : ℤ → ℂ) :
    (PositiveTests f ↔ FiniteClusterCancellable f) ∧
    (SummableTests f ↔ FiniteClusterCancellable f) := by
  rw [positive_iff, summable_iff, finiteClusterCancellable_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

def provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.ClusterCancellation.Tests.classification"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 606, lineEnd := 613,
              latexLabel := some "eq:ftheta" }
  assumptions := ["Ai:2024cnp#ASSUMP-04", "Ai:2024cnp#ASSUMP-05"]
  validityLimits := []
  signedBy := { github := "philip-soerensen-physics", model := "GPT-6.3-Astra",
                reasoningEffort := .unknown }

end
end LeanHEP.Topics.StrongCP.ClusterCancellation.Tests
