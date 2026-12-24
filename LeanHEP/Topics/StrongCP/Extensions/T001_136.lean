import LeanHEP.Topics.StrongCP.Extensions.T001_123
import LeanHEP.Common.Provenance

/-!
# Trace ratios at large powers and averages over boundary-restricted transformations

Ai:2024cnp, reply_to_recents.tex L131–166 (EQ-18, EQ-19, ASSUMP-09 and LIMIT-08). This continues
T001-113 and T001-123 on finite graphs with a finite group.

* `ratio_converges_iff`, `ratio_converges_iff_symmetric`: when `tr(P S^N) / tr(S^N)` converges as
  `N → ∞` for Hermitian `S ≠ 0` and Hermitian `P`, and its limit. The convention `x / 0 = 0` is used.
* `ratio_tendsto_one`, `graph_limit`: if `P` is the average over a finite group acting on a nonempty
  finite set, the limit is `1` for a real symmetric invariant `T` with an entrywise positive power
  `T^k`, `k ≥ 1`.
* `trace_eq_iff_posDef`, `trace_eq_iff_posSemidef`: equality of the traces at one `N ≥ 1`.
* `projectors_agree_iff`: on a connected graph, when averaging over all vertex transformations
  equals averaging over those that are the identity on `B`.
* `full_orbits`, `interior_orbits`, `rank_difference`: orbit counts and ranks.

No continuum gauge group, functional integral or time limit is constructed.

@Jorge-Alda | claude-opus-5-6 | medium
-/

open Matrix LeanHEP Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_113 LeanHEP.Topics.StrongCP.Extensions.T001_123
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_136

section PowerSums

variable {ι : Type*} [Fintype ι]

/-- Total weight at eigenvalues of modulus `r`. -/
def evenMass (a w : ι → ℝ) (r : ℝ) : ℝ := ∑ i with |a i| = r, w i

/-- Weight at modulus `r`, counted with the sign of the eigenvalue. -/
def oddMass (a w : ι → ℝ) (r : ℝ) : ℝ := ∑ i with |a i| = r, Real.sign (a i) * w i

/-- For `r > 0`, `oddMass` is the weight at `r` minus the weight at `-r`. -/
theorem oddMass_eq (a w : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    oddMass a w r = ∑ i with a i = r, w i - ∑ i with a i = -r, w i := by
  rw [oddMass, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : a i = r
  · have h2 : ¬ r = -r := by linarith
    simp [h1, abs_of_pos hr, Real.sign_of_pos hr, h2]
  · by_cases h2 : a i = -r
    · have h3 : ¬ -r = r := by linarith
      simp [h2, abs_of_pos hr, Real.sign_of_neg (neg_lt_zero.mpr hr), h3]
    · have h3 : ¬ |a i| = r := fun h => ((abs_eq hr.le).mp h).elim h1 h2
      simp [h1, h2, h3]

theorem sum_top (a d : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (h : ∀ r' > r, ∑ i with |a i| = r', d i = 0) :
    Tendsto (fun N : ℕ => (∑ i, d i * |a i| ^ N) / r ^ N) atTop
      (𝓝 (∑ i with |a i| = r, d i)) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = Finset.univ.image fun i => |a i| := ⟨_, rfl⟩
  have e (N : ℕ) : (∑ i, d i * |a i| ^ N) / r ^ N =
      ∑ x ∈ T, (∑ i with |a i| = x, d i) * (x / r) ^ N := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := fun i => |a i|)
      (fun i hi => by rw [hT]; exact Finset.mem_image_of_mem _ hi), Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2, div_pow, mul_div_assoc]
  have hlim : ∑ i with |a i| = r, d i =
      ∑ x ∈ T, if x = r then ∑ i with |a i| = x, d i else 0 := by
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · refine Finset.sum_eq_zero fun i hi => absurd ?_ hm
      rw [hT, ← (Finset.mem_filter.mp hi).2]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [hlim]
  simp only [e]
  refine tendsto_finsetSum _ fun x hx => ?_
  have x0 : 0 ≤ x := by
    rw [hT] at hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact abs_nonneg _
  split_ifs with hxr
  · rw [hxr, div_self hr.ne']
    simp
  · rcases lt_or_gt_of_ne hxr with h1 | h1
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg x0 hr.le)
        ((div_lt_one hr).mpr h1)).const_mul (∑ i with |a i| = x, d i)
    · rw [h x h1]
      simp

/-- Weighted power sum. -/
def powerSum (a w : ι → ℝ) (N : ℕ) : ℝ := ∑ i, w i * a i ^ N

theorem powerSum_even (a w : ι → ℝ) (n : ℕ) :
    powerSum a w (2 * n) = ∑ i, w i * |a i| ^ (2 * n) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_mul, pow_mul, sq_abs]

theorem powerSum_odd (a w : ι → ℝ) (n : ℕ) :
    powerSum a w (2 * n + 1) = ∑ i, Real.sign (a i) * w i * |a i| ^ (2 * n + 1) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : a i = Real.sign (a i) * |a i| := by
    rcases lt_trichotomy (a i) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h, abs_zero, mul_zero]
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  rw [pow_succ, pow_succ, pow_mul, pow_mul, sq_abs]
  linear_combination w i * (a i ^ 2) ^ n * h

/-- Total weight at modulus `ρ` divided by the number of indices there. -/
def topRatio (a w : ι → ℝ) (ρ : ℝ) : ℝ := evenMass a w ρ / evenMass a (fun _ => 1) ρ

theorem even_tendsto : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id

theorem odd_tendsto : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
  tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id

theorem tendsto_iff_even_odd {f : ℕ → ℝ} {L : ℝ} : Tendsto f atTop (𝓝 L) ↔
    Tendsto (fun n => f (2 * n)) atTop (𝓝 L) ∧
      Tendsto (fun n => f (2 * n + 1)) atTop (𝓝 L) := by
  refine ⟨fun h => ⟨h.comp even_tendsto, h.comp odd_tendsto⟩, fun ⟨h1, h2⟩ => ?_⟩
  rw [Metric.tendsto_atTop] at h1 h2 ⊢
  intro ε hε
  obtain ⟨n1, h1⟩ := h1 ε hε
  obtain ⟨n2, h2⟩ := h2 ε hε
  refine ⟨2 * (n1 + n2) + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · exact h1 k (by omega)
  · exact h2 k (by omega)

variable {a w : ι → ℝ} {ρ : ℝ}

theorem evenMass_one_pos (hex : ∃ i, |a i| = ρ) : 0 < evenMass a (fun _ => 1) ρ := by
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos (fun _ _ => one_pos) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

theorem mass_above (hle : ∀ i, |a i| ≤ ρ) (d : ι → ℝ) (r : ℝ) (hr : r > ρ) :
    ∑ i with |a i| = r, d i = 0 :=
  Finset.sum_eq_zero fun i hi => absurd (hle i) (by rw [(Finset.mem_filter.mp hi).2]; linarith)

/-- If the largest modulus `ρ` of the finite family `a` is positive, the ratio of weighted to unweighted
power sums at even powers tends to `topRatio`. -/
theorem even_limit (hρ : 0 < ρ) (hle : ∀ i, |a i| ≤ ρ) (hex : ∃ i, |a i| = ρ) :
    Tendsto (fun n => powerSum a w (2 * n) / powerSum a (fun _ => 1) (2 * n)) atTop
      (𝓝 (topRatio a w ρ)) := by
  have h1 := (sum_top a w hρ (mass_above hle w)).comp even_tendsto
  have h2 := (sum_top a (fun _ => 1) hρ (mass_above hle _)).comp even_tendsto
  refine (h1.div h2 (evenMass_one_pos hex).ne').congr fun n => ?_
  simp only [Function.comp_apply, Pi.div_apply]
  rw [powerSum_even, powerSum_even, div_div_div_cancel_right₀ (by positivity)]

/-- At even powers the unweighted power sum is positive when some `a i` has modulus `ρ > 0`. -/
theorem even_pos (hρ : 0 < ρ) (hex : ∃ i, |a i| = ρ) (n : ℕ) :
    0 < powerSum a (fun _ => 1) (2 * n) := by
  obtain ⟨i, hi⟩ := hex
  rw [powerSum_even]
  refine Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, ?_⟩
  rw [hi]
  positivity

/-- If the unweighted `oddMass` vanishes at every positive modulus, all odd unweighted power sums
vanish. -/
theorem odd_zero (h : ∀ r > 0, oddMass a (fun _ => 1) r = 0) (n : ℕ) :
    powerSum a (fun _ => 1) (2 * n + 1) = 0 := by
  classical
  rw [powerSum_odd, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image fun i => |a i|) (g := fun i => |a i|)
    (fun i hi => Finset.mem_image_of_mem _ hi)]
  refine Finset.sum_eq_zero fun r hr => ?_
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
  have e : ∑ i with |a i| = |a j|, Real.sign (a i) * 1 * |a i| ^ (2 * n + 1) =
      oddMass a (fun _ => 1) |a j| * |a j| ^ (2 * n + 1) := by
    rw [oddMass, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [e]
  rcases (abs_nonneg (a j)).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · rw [h _ h0, zero_mul]

/-- A nonzero `oddMass` at some positive modulus has a largest such modulus. -/
theorem exists_top (d : ι → ℝ) (h : ∃ r > 0, oddMass a d r ≠ 0) :
    ∃ r > 0, oddMass a d r ≠ 0 ∧ ∀ r' > r, oddMass a d r' = 0 := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = (Finset.univ.image fun i => |a i|).filter
    fun r => 0 < r ∧ oddMass a d r ≠ 0 := ⟨_, rfl⟩
  have mem {r : ℝ} (h0 : 0 < r) (hr : oddMass a d r ≠ 0) : r ∈ T := by
    rw [hT, Finset.mem_filter]
    refine ⟨?_, h0, hr⟩
    by_contra hn
    refine hr (Finset.sum_eq_zero fun i hi => absurd ?_ hn)
    rw [← (Finset.mem_filter.mp hi).2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨r, h0, hr⟩ := h
  obtain ⟨m, hm, hmax⟩ := T.exists_max_image id ⟨r, mem h0 hr⟩
  have hm' := hm
  rw [hT, Finset.mem_filter] at hm'
  refine ⟨m, hm'.2.1, hm'.2.2, fun r' h' => ?_⟩
  by_contra hn
  exact absurd (hmax r' (mem (hm'.2.1.trans h') hn)) (not_le.mpr h')

theorem odd_top (d : ι → ℝ) {r : ℝ} (hr : 0 < r) (h : ∀ r' > r, oddMass a d r' = 0) :
    Tendsto (fun n => powerSum a d (2 * n + 1) / r ^ (2 * n + 1)) atTop (𝓝 (oddMass a d r)) := by
  refine ((sum_top a (fun i => Real.sign (a i) * d i) hr h).comp odd_tendsto).congr fun n => ?_
  rw [powerSum_odd]
  rfl

theorem oddMass_sub (c : ℝ) (r : ℝ) :
    oddMass a (fun i => w i - c) r = oddMass a w r - c * oddMass a (fun _ => 1) r := by
  simp only [oddMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem powerSum_sub (c : ℝ) (N : ℕ) :
    powerSum a (fun i => w i - c) N = powerSum a w N - c * powerSum a (fun _ => 1) N := by
  simp only [powerSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Let `r₁ > 0` be the largest modulus at which the unweighted `oddMass` is nonzero. Then the unweighted
power sums at odd powers are eventually nonzero. -/
theorem odd_ne {r₁ : ℝ} (h1 : 0 < r₁) (hd : oddMass a (fun _ => 1) r₁ ≠ 0)
    (hz : ∀ r > r₁, oddMass a (fun _ => 1) r = 0) :
    ∀ᶠ n in atTop, powerSum a (fun _ => 1) (2 * n + 1) ≠ 0 := by
  filter_upwards [(odd_top _ h1 hz).eventually_ne hd] with n hn h0
  exact hn (by rw [h0, zero_div])

/-- With `r₁` as in `odd_ne` and `ρ > 0` the largest modulus, the ratio over all powers converges
exactly when, at every modulus `r ≥ r₁`, the weighted `oddMass` equals `topRatio` times the unweighted
one. The limit is then `topRatio`. -/
theorem converge_iff {r₁ L : ℝ} (hρ : 0 < ρ) (hle : ∀ i, |a i| ≤ ρ) (hex : ∃ i, |a i| = ρ)
    (h1 : 0 < r₁) (hd : oddMass a (fun _ => 1) r₁ ≠ 0)
    (hz : ∀ r > r₁, oddMass a (fun _ => 1) r = 0) :
    Tendsto (fun N => powerSum a w N / powerSum a (fun _ => 1) N) atTop (𝓝 L) ↔
      L = topRatio a w ρ ∧
        ∀ r ≥ r₁, oddMass a w r = topRatio a w ρ * oddMass a (fun _ => 1) r := by
  have ev := even_limit (w := w) hρ hle hex
  obtain ⟨q, hq⟩ : ∃ q, q = topRatio a w ρ := ⟨_, rfl⟩
  rw [← hq] at ev ⊢
  rw [tendsto_iff_even_odd]
  have ne := odd_ne h1 hd hz
  constructor
  · rintro ⟨he, ho⟩
    have hL := tendsto_nhds_unique he ev
    refine ⟨hL, ?_⟩
    rw [hL] at ho
    by_contra hn
    push Not at hn
    obtain ⟨r, hr, hr'⟩ := hn
    have hne : oddMass a (fun i => w i - q) r ≠ 0 := by rw [oddMass_sub]; exact sub_ne_zero.mpr hr'
    obtain ⟨m, m0, hm, hm'⟩ := exists_top _ ⟨r, h1.trans_le hr, hne⟩
    have hrm : r ≤ m := not_lt.mp fun h => hne (hm' r h)
    have t1 := odd_top _ m0 hm'
    have t2 := odd_top (a := a) (fun _ => 1) m0 fun r' h' => hz r' (by linarith)
    have t3 := (ho.sub_const q).mul t2
    rw [sub_self, zero_mul] at t3
    refine hm (tendsto_nhds_unique (t1.congr' ?_) t3)
    filter_upwards [ne] with n hn
    rw [powerSum_sub]
    field_simp
  · rintro ⟨rfl, h⟩
    refine ⟨ev, ?_⟩
    have t1 := odd_top (a := a) (fun i => w i - L) h1 fun r hr => by
      rw [oddMass_sub, h r hr.le, sub_self]
    rw [oddMass_sub, h r₁ le_rfl, sub_self] at t1
    have t3 := (t1.div (odd_top _ h1 hz) hd).add_const L
    rw [zero_div, zero_add] at t3
    refine t3.congr' ?_
    filter_upwards [ne] with n hn
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ (by positivity), powerSum_sub]
    field_simp
    ring

/-- If the unweighted `oddMass` vanishes at every positive modulus and `ρ > 0` is the largest modulus,
then with the convention `x / 0 = 0` the ratio
converges exactly when `topRatio` is zero. -/
theorem converge_iff_symmetric {L : ℝ} (hρ : 0 < ρ) (hle : ∀ i, |a i| ≤ ρ)
    (hex : ∃ i, |a i| = ρ) (hz : ∀ r > 0, oddMass a (fun _ => 1) r = 0) :
    Tendsto (fun N => powerSum a w N / powerSum a (fun _ => 1) N) atTop (𝓝 L) ↔
      L = 0 ∧ topRatio a w ρ = 0 := by
  have ev := even_limit (w := w) hρ hle hex
  rw [tendsto_iff_even_odd]
  simp only [odd_zero hz, div_zero, tendsto_const_nhds_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2.symm, by rw [tendsto_nhds_unique ev h1, h2]⟩
  · rintro ⟨h1, h2⟩
    rw [h2] at ev
    exact ⟨by rwa [h1], h1.symm⟩

/-- If `ρ > 0` is the largest modulus and only `ρ`, not `-ρ`, occurs, the ratio over all powers
tends to `topRatio`. -/
theorem converge_of_one_sign (hρ : 0 < ρ) (hle : ∀ i, |a i| ≤ ρ) (hex : ∃ i, |a i| = ρ)
    (hp : ∀ i, a i ≠ -ρ) :
    Tendsto (fun N => powerSum a w N / powerSum a (fun _ => 1) N) atTop (𝓝 (topRatio a w ρ)) := by
  have e (d : ι → ℝ) : oddMass a d ρ = evenMass a d ρ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := ((abs_eq hρ.le).mp (Finset.mem_filter.mp hi).2).resolve_right (hp i)
    rw [h1, Real.sign_of_pos hρ, one_mul]
  have m := (evenMass_one_pos hex).ne'
  refine (converge_iff hρ hle hex hρ (by rwa [e]) (mass_above hle _)).mpr ⟨rfl, fun r hr => ?_⟩
  rcases hr.eq_or_lt with rfl | hr
  · rw [e, e, topRatio, div_mul_cancel₀ _ m]
  · rw [show oddMass a w r = 0 from mass_above hle _ r hr,
      show oddMass a (fun _ => 1) r = 0 from mass_above hle _ r hr, mul_zero]

end PowerSums

section Spectral

open scoped ComplexOrder

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Matrix X X ℂ} (hS : S.IsHermitian)

/-- Unitary matrix whose columns are the chosen eigenvectors. -/
def eigenMatrix : Matrix X X ℂ := hS.eigenvectorUnitary

theorem eigenMatrix_star_mul : (eigenMatrix hS)ᴴ * eigenMatrix hS = 1 :=
  Unitary.coe_star_mul_self hS.eigenvectorUnitary

theorem eigenMatrix_mul_star : eigenMatrix hS * (eigenMatrix hS)ᴴ = 1 :=
  Unitary.coe_mul_star_self hS.eigenvectorUnitary

theorem pow_mul_eigen (N : ℕ) : S ^ N * eigenMatrix hS =
    eigenMatrix hS * diagonal fun i => ((hS.eigenvalues i ^ N : ℝ) : ℂ) := by
  have h1 : S * eigenMatrix hS =
      eigenMatrix hS * diagonal fun i => ((hS.eigenvalues i : ℝ) : ℂ) := by
    have h := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    change S = eigenMatrix hS * diagonal (fun i => ((hS.eigenvalues i : ℝ) : ℂ)) *
      (eigenMatrix hS)ᴴ at h
    calc S * eigenMatrix hS = eigenMatrix hS * diagonal (fun i => ((hS.eigenvalues i : ℝ) : ℂ)) *
          (eigenMatrix hS)ᴴ * eigenMatrix hS := congrArg (· * eigenMatrix hS) h
      _ = _ := by rw [Matrix.mul_assoc, eigenMatrix_star_mul, Matrix.mul_one]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      diagonal_mul_diagonal]
    congr 2
    funext i
    push_cast
    ring

theorem pow_spectral (N : ℕ) : S ^ N =
    eigenMatrix hS * diagonal (fun i => ((hS.eigenvalues i ^ N : ℝ) : ℂ)) *
      (eigenMatrix hS)ᴴ := by
  rw [← pow_mul_eigen, Matrix.mul_assoc, eigenMatrix_mul_star, Matrix.mul_one]

/-- Real part of the diagonal entry `⟨uᵢ, P uᵢ⟩` of `P` at the `i`-th eigenvector of `S`. For Hermitian
`P` the entry is real. -/
def weight (P : Matrix X X ℂ) (i : X) : ℝ :=
  (((eigenMatrix hS)ᴴ * P * eigenMatrix hS) i i).re

theorem weight_one : weight hS 1 = fun _ => 1 := by
  funext i
  rw [weight, Matrix.mul_one, eigenMatrix_star_mul, one_apply_eq, Complex.one_re]

theorem weight_nonneg {P : Matrix X X ℂ} (hP : P.PosSemidef) (i : X) : 0 ≤ weight hS P i := by
  exact (Complex.le_def.mp (hP.conjTranspose_mul_mul_same (eigenMatrix hS)).diag_nonneg).1

/-- For Hermitian `S` and `P`, traces of `P S^N` are weighted power sums of the eigenvalues of `S`. -/
theorem trace_weights {P : Matrix X X ℂ} (hP : P.IsHermitian) (N : ℕ) :
    (P * S ^ N).trace = ((powerSum hS.eigenvalues (weight hS P) N : ℝ) : ℂ) := by
  have hd (i : X) : ((weight hS P i : ℝ) : ℂ) =
      ((eigenMatrix hS)ᴴ * P * eigenMatrix hS) i i :=
    (isHermitian_conjTranspose_mul_mul (eigenMatrix hS) hP).coe_re_apply_self i
  rw [pow_spectral hS N, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, powerSum, Complex.ofReal_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_diagonal, Complex.ofReal_mul, hd]

theorem trace_weights_one (N : ℕ) :
    (S ^ N).trace = ((powerSum hS.eigenvalues (fun _ => 1) N : ℝ) : ℂ) := by
  have := trace_weights hS isHermitian_one N
  rwa [Matrix.one_mul, weight_one] at this

/-- Ratio of traces, equal to zero when the denominator vanishes. -/
def traceRatio (P S : Matrix X X ℂ) (N : ℕ) : ℂ := (P * S ^ N).trace / (S ^ N).trace

theorem traceRatio_eq {P : Matrix X X ℂ} (hP : P.IsHermitian) (N : ℕ) :
    traceRatio P S N = ((powerSum hS.eigenvalues (weight hS P) N /
      powerSum hS.eigenvalues (fun _ => 1) N : ℝ) : ℂ) := by
  rw [traceRatio, trace_weights hS hP, trace_weights_one hS, Complex.ofReal_div]

theorem tendsto_real {f : ℕ → ℝ} {L : ℝ} :
    Tendsto (fun N => (f N : ℂ)) atTop (𝓝 (L : ℂ)) ↔ Tendsto f atTop (𝓝 L) :=
  ⟨fun h => (Complex.continuous_re.tendsto _).comp h,
    fun h => (Complex.continuous_ofReal.tendsto _).comp h⟩

/-- A nonzero Hermitian matrix has a positive largest eigenvalue modulus. -/
theorem exists_radius (h0 : S ≠ 0) : ∃ ρ > 0, (∀ i, |hS.eigenvalues i| ≤ ρ) ∧
    ∃ i, |hS.eigenvalues i| = ρ := by
  have hn : hS.eigenvalues ≠ 0 := fun h => h0 (hS.eigenvalues_eq_zero_iff.mp h)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  have : Nonempty X := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |hS.eigenvalues i|
  exact ⟨_, (abs_pos.mpr hj).trans_le (hi j), hi, i, rfl⟩

variable {ρ : ℝ} {P : Matrix X X ℂ}

/-- For Hermitian `S` and `P`, the trace ratio at even powers converges to the weight fraction at the
largest eigenvalue modulus `ρ > 0`. -/
theorem ratio_even (hP : P.IsHermitian) (hρ : 0 < ρ) (hle : ∀ i, |hS.eigenvalues i| ≤ ρ)
    (hex : ∃ i, |hS.eigenvalues i| = ρ) :
    Tendsto (fun n => traceRatio P S (2 * n)) atTop
      (𝓝 (topRatio hS.eigenvalues (weight hS P) ρ : ℝ)) := by
  simp only [traceRatio_eq hS hP]
  exact (Complex.continuous_ofReal.tendsto _).comp (even_limit hρ hle hex)

/-- Convergence criterion for Hermitian `S` and `P` when some odd mass of `S` is nonzero. Here `ρ > 0`
is the largest eigenvalue modulus and `r₁ > 0` the largest modulus at which the multiplicities of the
two signs differ. -/
theorem ratio_converges_iff {r₁ L : ℝ} (hP : P.IsHermitian) (hρ : 0 < ρ)
    (hle : ∀ i, |hS.eigenvalues i| ≤ ρ) (hex : ∃ i, |hS.eigenvalues i| = ρ) (h1 : 0 < r₁)
    (hd : oddMass hS.eigenvalues (fun _ => 1) r₁ ≠ 0)
    (hz : ∀ r > r₁, oddMass hS.eigenvalues (fun _ => 1) r = 0) :
    Tendsto (traceRatio P S) atTop (𝓝 (L : ℂ)) ↔
      L = topRatio hS.eigenvalues (weight hS P) ρ ∧
        ∀ r ≥ r₁, oddMass hS.eigenvalues (weight hS P) r =
          topRatio hS.eigenvalues (weight hS P) ρ * oddMass hS.eigenvalues (fun _ => 1) r := by
  rw [funext (traceRatio_eq hS hP), tendsto_real]
  exact converge_iff hρ hle hex h1 hd hz

/-- Convergence criterion for Hermitian `S` and `P` when each nonzero eigenvalue of `S` has the same
multiplicity as its negative. All odd denominators vanish and `x / 0 = 0` is used. -/
theorem ratio_converges_iff_symmetric {L : ℝ} (hP : P.IsHermitian) (hρ : 0 < ρ)
    (hle : ∀ i, |hS.eigenvalues i| ≤ ρ) (hex : ∃ i, |hS.eigenvalues i| = ρ)
    (hz : ∀ r > 0, oddMass hS.eigenvalues (fun _ => 1) r = 0) :
    Tendsto (traceRatio P S) atTop (𝓝 (L : ℂ)) ↔
      L = 0 ∧ topRatio hS.eigenvalues (weight hS P) ρ = 0 := by
  rw [funext (traceRatio_eq hS hP), tendsto_real]
  exact converge_iff_symmetric hρ hle hex hz

/-- For `S = 0` every ratio at `N ≥ 1` is zero by the convention `x / 0 = 0`. -/
theorem ratio_zero (P : Matrix X X ℂ) {N : ℕ} (hN : N ≠ 0) : traceRatio P 0 N = 0 := by
  rw [traceRatio, zero_pow hN, Matrix.trace_zero, div_zero]

/-- For a nonzero positive semidefinite `S` and Hermitian `P`, the trace ratio converges. -/
theorem ratio_posSemidef (hp : S.PosSemidef) (hP : P.IsHermitian) (hρ : 0 < ρ)
    (hle : ∀ i, |hS.eigenvalues i| ≤ ρ) (hex : ∃ i, |hS.eigenvalues i| = ρ) :
    Tendsto (traceRatio P S) atTop (𝓝 (topRatio hS.eigenvalues (weight hS P) ρ : ℝ)) := by
  rw [funext (traceRatio_eq hS hP), tendsto_real]
  exact converge_of_one_sign hρ hle hex fun i h => by linarith [hp.eigenvalues_nonneg i]

theorem weight_eq_sum (hi : P * P = P) (hP : P.IsHermitian) (i : X) :
    weight hS P i = ∑ x, Complex.normSq ((P * eigenMatrix hS) x i) := by
  have e : (eigenMatrix hS)ᴴ * P * eigenMatrix hS =
      (P * eigenMatrix hS)ᴴ * (P * eigenMatrix hS) := by
    rw [conjTranspose_mul, hP.eq, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P P, hi]
  rw [weight, e, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- Let `S` be Hermitian, `P` a Hermitian idempotent, `N ≥ 1`, and let all `N`-th powers of the
eigenvalues of `S` be nonnegative. Then the traces of `P S^N` and `S^N` agree exactly when
`P S = S`. -/
theorem trace_eq_iff (hi : P * P = P) (hP : P.IsHermitian) {N : ℕ} (hN : N ≠ 0)
    (hn : ∀ i, 0 ≤ hS.eigenvalues i ^ N) :
    (P * S ^ N).trace = (S ^ N).trace ↔ P * S = S := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 - P := ⟨_, rfl⟩
    have qh : Q.IsHermitian := by rw [hQ]; exact isHermitian_one.sub hP
    have qi : Q * Q = Q := by rw [hQ]; simp [Matrix.mul_sub, Matrix.sub_mul, hi]
    have h0 : powerSum hS.eigenvalues (weight hS Q) N = 0 := by
      have := trace_weights hS qh N
      rw [hQ, Matrix.sub_mul, Matrix.one_mul, trace_sub, h, sub_self, ← hQ] at this
      exact_mod_cast this.symm
    have w0 (i : X) : 0 ≤ weight hS Q i := by
      rw [weight_eq_sum hS qi qh]
      exact Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (w0 i) (hn i)).mp h0
    have hQS : Q * S = 0 := by
      have e := pow_spectral hS 1
      rw [pow_one] at e
      rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have : Q * eigenMatrix hS * diagonal (fun i => ((hS.eigenvalues i ^ 1 : ℝ) : ℂ)) = 0 := by
        ext x i
        rw [mul_diagonal, Matrix.zero_apply]
        rcases mul_eq_zero.mp (hz i (Finset.mem_univ _)) with h1 | h1
        · rw [weight_eq_sum hS qi qh,
            Finset.sum_eq_zero_iff_of_nonneg fun x _ => Complex.normSq_nonneg _] at h1
          rw [Complex.normSq_eq_zero.mp (h1 x (Finset.mem_univ _)), zero_mul]
        · rw [eq_zero_of_pow_eq_zero h1]
          simp
      rw [this, Matrix.zero_mul]
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hQS
    exact hQS.symm
  · intro h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    rw [Nat.succ_eq_add_one, pow_succ', ← Matrix.mul_assoc, h]

/-- For positive semidefinite `S`, a Hermitian idempotent `P` and one `N ≥ 1`, equality of the traces
means that `P` acts as the identity on the range of `S`. -/
theorem trace_eq_iff_posSemidef (hp : S.PosSemidef) (hi : P * P = P) (hP : P.IsHermitian) {N : ℕ}
    (hN : N ≠ 0) : (P * S ^ N).trace = (S ^ N).trace ↔ P * S = S :=
  trace_eq_iff hp.isHermitian hi hP hN fun i => pow_nonneg (hp.eigenvalues_nonneg i) N

/-- For any Hermitian `S`, a Hermitian idempotent `P` and one positive even power, equality of the traces
is equivalent to `P S = S`. -/
theorem trace_eq_iff_even (hs : S.IsHermitian) (hi : P * P = P) (hP : P.IsHermitian) {n : ℕ} (hn : n ≠ 0) :
    (P * S ^ (2 * n)).trace = (S ^ (2 * n)).trace ↔ P * S = S :=
  trace_eq_iff hs hi hP (by omega) fun i => (even_two_mul n).pow_nonneg _

/-- For positive definite `S`, a Hermitian idempotent `P` and one `N ≥ 1`, equality of the traces holds
only for `P = 1`. Commutation of `P` with `S` is not needed. -/
theorem trace_eq_iff_posDef (hp : S.PosDef) (hi : P * P = P) (hP : P.IsHermitian) {N : ℕ}
    (hN : N ≠ 0) : (P * S ^ N).trace = (S ^ N).trace ↔ P = 1 := by
  rw [trace_eq_iff_posSemidef hp.posSemidef hi hP hN]
  refine ⟨fun h => ?_, fun h => by rw [h, Matrix.one_mul]⟩
  exact hp.isUnit.mul_right_cancel (by rw [h, Matrix.one_mul])

/-- For the average over a finite permutation group and positive definite `S`, equality of the traces
at one `N ≥ 1` holds exactly when the group acts trivially. -/
theorem average_trace_eq_iff {K : Type*} [Group K] [Fintype K] (A : K →* Equiv.Perm X)
    (hp : S.PosDef) {N : ℕ} (hN : N ≠ 0) :
    (proj (induced A) 1 * S ^ N).trace = (S ^ N).trace ↔ ∀ g x, A g x = x := by
  rw [trace_eq_iff_posDef hp (proj_idem _ _) (proj_hermitian _ _ (induced_unitary A)) hN,
    proj_eq_one_iff]

end Spectral

section Positive

open scoped ComplexOrder

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `v` is an eigenvector or zero for the real matrix `M` at the real number `σ`. -/
def Eig (M : Matrix X X ℝ) (σ : ℝ) (v : X → ℂ) : Prop :=
  ∀ x, ∑ y, (M x y : ℂ) * v y = σ * v x

/-- `σ` bounds the quadratic form of `M`. -/
def Bounded (M : Matrix X X ℝ) (σ : ℝ) : Prop :=
  ∀ y : X → ℝ, ∑ x, y x * ∑ z, M x z * y z ≤ σ * ∑ x, y x * y x

variable {M : Matrix X X ℝ} {σ : ℝ}

omit [DecidableEq X] in
theorem Eig.sub_smul {v w : X → ℂ} (hv : Eig M σ v) (hw : Eig M σ w) (c : ℂ) :
    Eig M σ fun x => w x - c * v x := by
  intro x
  have e : ∑ y, (M x y : ℂ) * (w y - c * v y) =
      ∑ y, (M x y : ℂ) * w y - c * ∑ y, (M x y : ℂ) * v y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, hv x, hw x]
  ring

omit [DecidableEq X] in
theorem Eig.norm (hM : ∀ x y, 0 < M x y) (hσ : 0 ≤ σ) (hb : Bounded M σ) {v : X → ℂ}
    (hv : Eig M σ v) (x : X) : ∑ y, M x y * ‖v y‖ = σ * ‖v x‖ := by
  obtain ⟨z, hz⟩ : ∃ z : X → ℝ, z = fun x => ∑ y, M x y * ‖v y‖ - σ * ‖v x‖ := ⟨_, rfl⟩
  have z0 (x : X) : 0 ≤ z x := by
    rw [hz, sub_nonneg]
    calc σ * ‖v x‖ = ‖∑ y, (M x y : ℂ) * v y‖ := by
          rw [hv x, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ]
      _ ≤ ∑ y, ‖(M x y : ℂ) * v y‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun y _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM x y).le]
  by_contra hn
  have zx : 0 < z x := lt_of_le_of_ne (z0 x) fun h => hn (by
    rw [hz] at h
    exact sub_eq_zero.mp h.symm)
  obtain ⟨y, hy⟩ : ∃ y : X → ℝ, y = fun x => ∑ w, M x w * ‖v w‖ := ⟨_, rfl⟩
  have yz (x : X) : y x = z x + σ * ‖v x‖ := by rw [hy, hz]; ring
  have y0 (x : X) : 0 ≤ y x := by
    rw [yz]
    exact add_nonneg (z0 x) (mul_nonneg hσ (norm_nonneg _))
  have mz (x' : X) : 0 < ∑ w, M x' w * y w - σ * y x' := by
    have e : ∑ w, M x' w * y w - σ * y x' = ∑ w, M x' w * z w := by
      have e1 : σ * y x' = ∑ w, M x' w * (σ * ‖v w‖) := by
        rw [hy, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [e1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by rw [yz]; ring
    rw [e]
    exact Finset.sum_pos' (fun w _ => mul_nonneg (hM _ _).le (z0 w))
      ⟨x, Finset.mem_univ _, mul_pos (hM _ _) zx⟩
  have hp : 0 < ∑ x, y x * (∑ w, M x w * y w - σ * y x) :=
    Finset.sum_pos' (fun x' _ => mul_nonneg (y0 x') (mz x').le) ⟨x, Finset.mem_univ _,
      mul_pos (by rw [yz]; exact add_pos_of_pos_of_nonneg zx (mul_nonneg hσ (norm_nonneg _)))
        (mz x)⟩
  have e2 : ∑ x, y x * (∑ w, M x w * y w - σ * y x) =
      ∑ x, y x * ∑ w, M x w * y w - σ * ∑ x, y x * y x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  linarith [hb y]

omit [DecidableEq X] in
theorem Eig.zero_of_zero (hM : ∀ x y, 0 < M x y) (hσ : 0 ≤ σ) (hb : Bounded M σ) {v : X → ℂ}
    (hv : Eig M σ v) {x₀ : X} (h0 : v x₀ = 0) : v = 0 := by
  have h := hv.norm hM hσ hb x₀
  rw [h0, norm_zero, mul_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hM _ _).le (norm_nonneg _)] at h
  funext y
  exact norm_eq_zero.mp ((mul_eq_zero.mp (h y (Finset.mem_univ _))).resolve_left (hM _ _).ne')

omit [DecidableEq X] in
theorem Eig.proportional (hM : ∀ x y, 0 < M x y) (hσ : 0 ≤ σ) (hb : Bounded M σ) {v w : X → ℂ}
    (hv : Eig M σ v) (hw : Eig M σ w) {x₀ : X} (h0 : v x₀ ≠ 0) (x : X) :
    w x = w x₀ / v x₀ * v x := by
  have h := (hv.sub_smul hw (w x₀ / v x₀)).zero_of_zero hM hσ hb (x₀ := x₀)
    (by rw [div_mul_cancel₀ _ h0, sub_self])
  exact sub_eq_zero.mp (congrFun h x)

omit [DecidableEq X] in
/-- Let `M` have positive entries and let `σ ≥ 0` bound its quadratic form. A permutation under which
`M` is invariant fixes every solution of `M v = σ v`. -/
theorem Eig.fixed (hM : ∀ x y, 0 < M x y) (hσ : 0 ≤ σ) (hb : Bounded M σ) {v : X → ℂ}
    (hv : Eig M σ v) (e : Equiv.Perm X) (he : ∀ x y, M (e x) (e y) = M x y) (x : X) :
    v (e x) = v x := by
  by_cases h0 : v x = 0
  · rw [hv.zero_of_zero hM hσ hb h0]
    rfl
  have hu : Eig M σ fun x => (‖v x‖ : ℂ) := fun x => by
    have := hv.norm hM hσ hb x
    change ∑ y, (M x y : ℂ) * (‖v y‖ : ℂ) = (σ : ℂ) * (‖v x‖ : ℂ)
    exact_mod_cast this
  have hue : Eig M σ fun x => (‖v (e x)‖ : ℂ) := fun x => by
    refine Eq.trans ?_ (hu (e x))
    rw [← Equiv.sum_comp e fun y => (M (e x) y : ℂ) * (‖v y‖ : ℂ)]
    exact Finset.sum_congr rfl fun y _ => by rw [he]
  have u0 : (‖v x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  have p1 := hu.proportional hM hσ hb hue (x₀ := x) u0
  have hs : ∑ y, (‖v (e y)‖ : ℂ) = ∑ y, (‖v y‖ : ℂ) :=
    Equiv.sum_comp e fun y => (‖v y‖ : ℂ)
  have hp : (∑ y, (‖v y‖ : ℂ)) ≠ 0 := by
    have : 0 < ∑ y, ‖v y‖ := Finset.sum_pos' (fun _ _ => norm_nonneg _)
      ⟨x, Finset.mem_univ _, norm_pos_iff.mpr h0⟩
    exact_mod_cast this.ne'
  rw [Finset.sum_congr rfl fun y _ => p1 y, ← Finset.mul_sum] at hs
  have hc := mul_right_cancel₀ hp (hs.trans (one_mul _).symm)
  have h1 := p1 x
  rw [hc, one_mul] at h1
  rw [hu.proportional hM hσ hb hv (x₀ := x) u0 (e x), h1, div_mul_cancel₀ _ u0]

/-- Let `T` be a real symmetric matrix on a nonempty finite set, invariant under a finite group of
permutations, with some power `T^k`, `k ≥ 1`, having only positive entries. Then the trace ratio of
the group average tends to `1`. -/
theorem ratio_tendsto_one [Nonempty X] {K : Type*} [Group K] [Fintype K] (A : K →* Equiv.Perm X)
    (T : Matrix X X ℝ) (ht : Tᵀ = T) (hA : ∀ g x y, T (A g x) (A g y) = T x y) {k : ℕ}
    (hk : k ≠ 0) (hpos : ∀ x y, 0 < (T ^ k) x y) :
    Tendsto (traceRatio (proj (induced A) 1) (T.map Complex.ofRealHom)) atTop (𝓝 1) := by
  obtain ⟨S, hSd⟩ : ∃ S, S = T.map Complex.ofRealHom := ⟨_, rfl⟩
  have hpow (N : ℕ) : S ^ N = (T ^ N).map Complex.ofRealHom := by
    rw [hSd, Matrix.map_pow]
  have hS : S.IsHermitian := by
    ext x y
    rw [hSd, conjTranspose_apply, map_apply, map_apply, ← congrFun (congrFun ht x) y]
    simp
  have hT (N : ℕ) (g : K) (x y : X) : (T ^ N) (A g x) (A g y) = (T ^ N) x y := by
    induction N generalizing x y with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply,
        ← Equiv.sum_comp (A g) fun z => (T ^ n) (A g x) z * T z (A g y)]
      exact Finset.sum_congr rfl fun z _ => by rw [ih, hA]
  have hM (x y : X) : 0 < (T ^ (2 * k)) x y := by
    rw [two_mul, pow_add, Matrix.mul_apply]
    exact Finset.sum_pos (fun z _ => mul_pos (hpos _ _) (hpos _ _)) Finset.univ_nonempty
  have h0 : S ≠ 0 := by
    intro h
    obtain ⟨x⟩ := ‹Nonempty X›
    have := congrFun (congrFun (hpow k) x) x
    rw [h, zero_pow hk, Matrix.zero_apply, map_apply] at this
    exact (hpos x x).ne (Complex.ofReal_injective this)
  obtain ⟨ρ, hρ, hle, hex⟩ := exists_radius hS h0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ρ ^ (2 * k) := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hb : Bounded (T ^ (2 * k)) σ := by
    intro y
    obtain ⟨R, hR⟩ : ∃ R : Matrix X X ℂ, R = vecMulVec (fun x => (y x : ℂ)) fun x => (y x : ℂ) :=
      ⟨_, rfl⟩
    have hR0 : R.PosSemidef := by
      have := posSemidef_vecMulVec_self_star fun x => (y x : ℂ)
      rw [hR]
      convert this using 2
      funext x
      simp
    have tr (N : ℕ) : powerSum hS.eigenvalues (weight hS R) N =
        ∑ x, y x * ∑ z, (T ^ N) x z * y z := by
      have h := trace_weights hS hR0.1 N
      have h2 : (R * S ^ N).trace = ((∑ x, y x * ∑ z, (T ^ N) x z * y z : ℝ) : ℂ) := by
        rw [trace_mul_comm, hpow, hR]
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply, map_apply, vecMulVec_apply]
        push_cast
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by simp; ring
      rw [h2] at h
      exact_mod_cast h.symm
    rw [← tr]
    have t0 := tr 0
    simp only [pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at t0
    rw [← t0, powerSum, powerSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_zero, mul_one, mul_comm σ]
    refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hS hR0 i)
    rw [hσ, pow_mul, pow_mul, ← sq_abs]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hle i) 2) k
  have top (i : X) (hi : |hS.eigenvalues i| = ρ) :
      Eig (T ^ (2 * k)) σ fun x => eigenMatrix hS x i := by
    intro x
    have h := congrFun (congrFun (pow_mul_eigen hS (2 * k)) x) i
    rw [mul_diagonal, Matrix.mul_apply, hpow] at h
    have e : hS.eigenvalues i ^ (2 * k) = σ := by rw [hσ, ← hi, pow_mul, pow_mul, sq_abs]
    rw [e] at h
    rw [mul_comm (σ : ℂ)]
    exact h
  have w1 (i : X) (hi : |hS.eigenvalues i| = ρ) : weight hS (proj (induced A) 1) i = 1 := by
    have hf : proj (induced A) 1 *ᵥ (fun x => eigenMatrix hS x i) =
        fun x => eigenMatrix hS x i := by
      refine proj_fixed _ _ _ fun g => ?_
      funext x
      rw [act_function, MonoidHom.one_apply, one_smul]
      exact (top i hi).fixed hM σ0 hb (A g⁻¹) (hT _ _) x
    have e : ((eigenMatrix hS)ᴴ * proj (induced A) 1 * eigenMatrix hS) i i =
        ((eigenMatrix hS)ᴴ * eigenMatrix hS) i i := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ => congrArg _ (congrFun hf x)
    rw [weight, e, eigenMatrix_star_mul, one_apply_eq, Complex.one_re]
  have hP : (proj (induced A) 1).IsHermitian := proj_hermitian _ _ (induced_unitary A)
  obtain ⟨i, hi⟩ := hex
  have uniq (j : X) (hj : |hS.eigenvalues j| = ρ) : j = i := by
    by_contra hn
    have col (j : X) : ∃ x, eigenMatrix hS x j ≠ 0 := by
      by_contra h
      push Not at h
      have := congrFun (congrFun (eigenMatrix_star_mul hS) j) j
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun x _ => by rw [h x, mul_zero], one_apply_eq]
        at this
      exact zero_ne_one this
    obtain ⟨x₀, hx⟩ := col i
    have p := (top i hi).proportional hM σ0 hb (top j hj) (x₀ := x₀) hx
    have o := congrFun (congrFun (eigenMatrix_star_mul hS) i) j
    have o1 := congrFun (congrFun (eigenMatrix_star_mul hS) i) i
    rw [one_apply_ne (Ne.symm hn), Matrix.mul_apply] at o
    rw [one_apply_eq, Matrix.mul_apply] at o1
    have c0 : eigenMatrix hS x₀ j / eigenMatrix hS x₀ i = 0 := by
      rw [← mul_one (_ / _), ← o1, Finset.mul_sum, ← o]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show eigenMatrix hS x j = _ from p x]
      ring
    obtain ⟨x₁, h1⟩ := col j
    exact h1 (by rw [show eigenMatrix hS x₁ j = _ from p x₁, c0, zero_mul])
  have fil : (Finset.univ.filter fun j => |hS.eigenvalues j| = ρ) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨uniq j, fun h => h ▸ hi⟩
  have hq : topRatio hS.eigenvalues (weight hS (proj (induced A) 1)) ρ = 1 := by
    rw [topRatio, evenMass, evenMass, fil, Finset.sum_singleton, Finset.sum_singleton, w1 i hi,
      div_one]
  have hd : oddMass hS.eigenvalues (fun _ => 1) ρ ≠ 0 := by
    rw [oddMass, fil, Finset.sum_singleton, mul_one, Ne, Real.sign_eq_zero_iff, ← abs_eq_zero, hi]
    exact hρ.ne'
  have key := (ratio_converges_iff hS (L := 1) hP hρ hle ⟨i, hi⟩ hρ hd (mass_above hle _)).mpr
    ⟨hq.symm, fun r hr => by
      rcases hr.eq_or_lt with rfl | hr
      · rw [hq, one_mul, oddMass, oddMass, fil, Finset.sum_singleton, Finset.sum_singleton,
          w1 i hi]
      · rw [show oddMass _ _ r = 0 from mass_above hle _ r hr,
          show oddMass _ (fun _ => 1) r = 0 from mass_above hle _ r hr, mul_zero]⟩
  rw [← hSd]
  exact_mod_cast key

/-- For an entrywise nonnegative real matrix, the trace with the average over a finite group is at
least the full trace divided by the group order. -/
theorem trace_lower {K : Type*} [Group K] [Fintype K] (A : K →* Equiv.Perm X) (T : Matrix X X ℝ)
    (h0 : ∀ x y, 0 ≤ T x y) (N : ℕ) :
    (T ^ N).trace / Fintype.card K ≤
      (proj (induced A) 1 * (T.map Complex.ofRealHom) ^ N).trace.re := by
  have hN (x y : X) : 0 ≤ (T ^ N) x y := by
    induction N generalizing x y with
    | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih _ _) (h0 _ _)
  have e : (proj (induced A) 1 * (T.map Complex.ofRealHom) ^ N).trace =
      (((Fintype.card K : ℝ)⁻¹ * ∑ g, ∑ x, (T ^ N) x (A g x) : ℝ) : ℂ) := by
    rw [trace_mul_comm, proj, Matrix.mul_smul, trace_smul, Matrix.mul_sum, trace_sum, smul_eq_mul,
      ← Matrix.map_pow]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MonoidHom.one_apply, inv_one, one_smul, Matrix.trace]
    exact Finset.sum_congr rfl fun x _ => by rw [diag_apply, kernel_step]; rfl
  rw [e, Complex.ofReal_re, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : (T ^ N).trace = ∑ x, (T ^ N) x (A 1 x) := by
    simp [Matrix.trace]
  rw [h1]
  exact Finset.single_le_sum (f := fun g => ∑ x, (T ^ N) x (A g x))
    (fun g _ => Finset.sum_nonneg fun x _ => hN _ _) (Finset.mem_univ 1)

end Positive

section Examples

theorem swap_pow {X : Type*} [Fintype X] [DecidableEq X] {S : Matrix X X ℂ} (h : S * S = 1)
    (n : ℕ) : S ^ (2 * n) = 1 ∧ S ^ (2 * n + 1) = S := by
  have : S ^ (2 * n) = 1 := by rw [pow_mul, pow_two, h, one_pow]
  exact ⟨this, by rw [pow_succ, this, Matrix.one_mul]⟩

/-- Eigenvalues `1` and `-1`, with the trivial group: the ratio alternates between `1` and the value `0`
assigned to a zero denominator. -/
theorem ratio_alternates (n : ℕ) :
    traceRatio 1 !![0, 1; 1, 0] (2 * n) = 1 ∧ traceRatio 1 !![0, 1; 1, 0] (2 * n + 1) = 0 ∧
      ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ (2 * n + 1)).trace = 0 := by
  have h := swap_pow (S := (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]) n
  simp [traceRatio, h.1, h.2, Matrix.trace_fin_two]

/-- A Hermitian idempotent commuting with an entrywise nonnegative symmetric matrix whose ratio
alternates between `2/3` and `2`, with no zero denominator. -/
theorem ratio_two_limits :
    ∃ P S : Matrix (Fin 3) (Fin 3) ℂ, P * P = P ∧ P.IsHermitian ∧ S.IsHermitian ∧ Commute P S ∧
      S = !![0, 1, 0; 1, 0, 0; 0, 0, 1] ∧ (∀ N, (S ^ N).trace ≠ 0) ∧
      ∀ n, traceRatio P S (2 * n) = 2 / 3 ∧ traceRatio P S (2 * n + 1) = 2 := by
  refine ⟨!![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 1], !![0, 1, 0; 1, 0, 0; 0, 0, 1],
    ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · change _ * _ = _ * _
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  all_goals
    have h := swap_pow (S := (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℂ))
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
  · intro N
    obtain ⟨n, rfl | rfl⟩ := N.even_or_odd'
    · rw [(h n).1]; simp
    · rw [(h n).2]; simp [Matrix.trace_fin_three]
  · intro n
    rw [traceRatio, traceRatio, (h n).1, (h n).2]
    constructor
    · simp [Matrix.trace_fin_three]; norm_num
    · simp [Matrix.trace_fin_three]; norm_num

/-- The kernel `!![1, -1; -1, 1]` has eigenvalues `2` and `0` and entries of both signs. With the uniform
average on two points the averaged trace is zero at every `N ≥ 1`, while the full trace is `2^N`. -/
theorem signed_kernel_zero (N : ℕ) (hN : N ≠ 0) :
    ((!![1 / 2, 1 / 2; 1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, -1; -1, 1] ^ N).trace = 0 ∧
      ((!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ N).trace = 2 ^ N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have h1 : (!![1 / 2, 1 / 2; 1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, -1; -1, 1] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have h2 (n : ℕ) : (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ (n + 1) =
      (2 : ℂ) ^ n • !![1, -1; -1, 1] := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Matrix.smul_mul, pow_succ, mul_smul]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  constructor
  · rw [Nat.succ_eq_add_one, pow_succ', ← Matrix.mul_assoc, h1, Matrix.zero_mul, Matrix.trace_zero]
  · rw [Nat.succ_eq_add_one, h2, trace_smul, Matrix.trace_fin_two]
    simp
    ring

/-- For an invertible indefinite Hermitian `S` and a commuting Hermitian idempotent `P`, equality of the
traces at every odd power does not give `P S = S`. -/
theorem odd_equality_insufficient :
    ∃ P S : Matrix (Fin 3) (Fin 3) ℂ, P * P = P ∧ P.IsHermitian ∧ S.IsHermitian ∧ IsUnit S ∧
      Commute P S ∧ P * S ≠ S ∧
      ∀ n, (P * S ^ (2 * n + 1)).trace = (S ^ (2 * n + 1)).trace := by
  have h : (diagonal ![1, 1, -1] : Matrix (Fin 3) (Fin 3) ℂ) * diagonal ![1, 1, -1] = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i; fin_cases i <;> simp
  refine ⟨diagonal ![1, 0, 0], diagonal ![1, 1, -1], ?_, ?_, ?_, ⟨⟨_, _, h, h⟩, rfl⟩, ?_, ?_, ?_⟩
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i; fin_cases i <;> simp
  · refine isHermitian_diagonal_iff.mpr fun i => ?_
    fin_cases i <;> simp [IsSelfAdjoint]
  · refine isHermitian_diagonal_iff.mpr fun i => ?_
    fin_cases i <;> simp [IsSelfAdjoint]
  · change _ * _ = _ * _
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  · intro e
    have := congrFun (congrFun e 1) 1
    simp at this
  · intro n
    rw [(swap_pow h n).2, diagonal_mul_diagonal]
    simp [Fin.sum_univ_three]

/-- With `S = P = diag(1, 0)`, positive semidefinite and Hermitian idempotent, the traces agree at every
`N ≥ 1` although `P ≠ 1`. -/
theorem semidefinite_insufficient (N : ℕ) (hN : N ≠ 0) :
    ((diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![1, 0] ^ N).trace =
      ((diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ N).trace ∧
      (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 := by
  have h : (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![1, 0] = diagonal ![1, 0] := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i; fin_cases i <;> simp
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have h2 (D : Matrix (Fin 2) (Fin 2) ℂ) (h : D * D = D) : D * D ^ (n + 1) = D ^ (n + 1) := by
    rw [pow_succ', ← Matrix.mul_assoc, h]
  refine ⟨congrArg _ (h2 _ h), fun e => ?_⟩
  have := congrFun (congrFun e 1) 1
  simp at this

end Examples

section Orbits

variable {K X : Type*} [Group K]

/-- Two points are related when a group element moves one to the other. -/
def orbitSetoid (A : K →* Equiv.Perm X) : Setoid X where
  r x y := ∃ g, A g x = y
  iseqv := ⟨fun x => ⟨1, by simp⟩, fun {x y} ⟨g, h⟩ => ⟨g⁻¹, by simp [← h]⟩,
    fun {x y z} ⟨g, h⟩ ⟨k, h'⟩ => ⟨k * g, by simp [h, h']⟩⟩

/-- Number of orbits. -/
def orbitCount (A : K →* Equiv.Perm X) : ℕ := Nat.card (Quotient (orbitSetoid A))

/-- Burnside's count for a finite group acting on a finite set. -/
theorem burnside [Fintype K] [Fintype X] [DecidableEq X] (A : K →* Equiv.Perm X) :
    ∑ g, (Finset.univ.filter fun x => A g x = x).card = orbitCount A * Fintype.card K := by
  classical
  let _ : MulAction K X := MulAction.compHom X A
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group K X
  have e : orbitCount A = Fintype.card (Quotient (MulAction.orbitRel K X)) := by
    rw [orbitCount, Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Quotient.congr (Equiv.refl X) fun x y => ?_)
    rw [MulAction.orbitRel_apply, Equiv.refl_apply, Equiv.refl_apply]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      change A g⁻¹ y = x
      simp [← hg]
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      change A g y = x at hg
      simp [← hg]
  rw [e, ← h]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.card_subtype]
  rfl

theorem mulVecRank [Fintype X] (P : Matrix X X ℂ) :
    P.rank = Module.finrank ℂ (LinearMap.range P.mulVecLin) := by
  rw [Matrix.range_mulVecLin]
  rfl

/-- For a finite group acting on a finite set, the average onto invariant functions has rank equal
to the number of orbits. -/
theorem rank_proj [Fintype K] [Fintype X] [DecidableEq X] (A : K →* Equiv.Perm X) :
    (proj (induced A) 1).rank = orbitCount A := by
  classical
  have e : LinearMap.range (proj (induced A) 1).mulVecLin =
      LinearMap.range (LinearMap.funLeft ℂ ℂ (Quotient.mk (orbitSetoid A))) := by
    ext v
    rw [proj_mem_range]
    constructor
    · intro h
      refine ⟨Quotient.lift v fun x y ⟨g, hg⟩ => ?_, rfl⟩
      subst hg
      have := congrFun (h g) (A g x)
      rw [act_function] at this
      simpa using this
    · rintro ⟨f, rfl⟩ g
      ext y
      rw [act_function, MonoidHom.one_apply, one_smul]
      exact congrArg f (Quotient.sound ⟨g, by simp⟩)
  rw [mulVecRank, e, LinearMap.finrank_range_of_inj
    (LinearMap.funLeft_injective_of_surjective _ _ _ Quotient.mk_surjective), orbitCount,
    Nat.card_eq_fintype_card, Module.finrank_fintype_fun_eq_card]

/-- For a subgroup `H` of a finite group, the two averages agree exactly when they have the same
number of orbits. -/
theorem proj_eq_iff [Fintype K] [Fintype X] [DecidableEq X] (A : K →* Equiv.Perm X)
    (H : Subgroup K) [Fintype H] :
    proj (induced (A.comp H.subtype)) 1 = proj (induced A) 1 ↔
      orbitCount (A.comp H.subtype) = orbitCount A := by
  constructor
  · intro h
    rw [← rank_proj, ← rank_proj, h]
  · intro h
    have hn := nested_range (induced A) H
    have hr : LinearMap.range (proj (induced A) 1).mulVecLin =
        LinearMap.range (proj ((induced A).comp H.subtype) 1).mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq hn ?_
      rw [← mulVecRank, ← mulVecRank]
      exact (rank_proj A).trans (h.symm.trans (rank_proj (A.comp H.subtype)).symm)
    change proj ((induced A).comp H.subtype) 1 = _
    rw [← (proj_nested (induced A) H).2]
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec]
    refine (proj_fixed _ _ _ ((proj_mem_range _ _ _).mp ?_)).symm
    rw [hr]
    exact ⟨_, rfl⟩

end Orbits

section Graphs

variable {V E G : Type*} [Group G]

/-- Any two vertices are joined by a path of edges, in either direction. -/
def Linked (s t : E → V) : Prop :=
  ∀ v w, Relation.EqvGen (fun v w => ∃ e, s e = v ∧ t e = w) v w

theorem Linked.propagate {s t : E → V} (h : Linked s t) {R : V → V → Prop} (hR : Equivalence R)
    (he : ∀ e, R (s e) (t e)) (v w : V) : R v w := by
  induction h v w with
  | rel x y h => obtain ⟨e, rfl, rfl⟩ := h; exact he e
  | refl x => exact hR.refl x
  | symm x y _ ih => exact hR.symm ih
  | trans x y z _ _ i1 i2 => exact hR.trans i1 i2

theorem fixed_edge {s t : E → V} {g : V → G} {x : E → G} (h : linkAction s t g x = x) (e : E) :
    g (s e) * x e = x e * g (t e) := by
  have := congrFun h e
  rw [linkAction_apply] at this
  exact mul_inv_eq_iff_eq_mul.mp this

/-- On a connected graph a transformation fixing a configuration and equal to `1` at one vertex is
the identity. -/
theorem free_of_vertex {s t : E → V} (hc : Linked s t) {g : V → G} {x : E → G}
    (h : linkAction s t g x = x) {v : V} (hv : g v = 1) : g = 1 := by
  funext w
  refine (hc.propagate (R := fun v w => g v = 1 ↔ g w = 1)
    ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ (fun e => ?_) v w).mp hv
  have := fixed_edge h e
  constructor
  · intro h1
    rw [h1, one_mul] at this
    exact mul_eq_left.mp this.symm
  · intro h1
    rw [h1, mul_one] at this
    exact mul_eq_right.mp this

variable [Fintype G] [DecidableEq G]

/-- Number of elements commuting with `a`. -/
def centralizerCard (a : G) : ℕ := (Finset.univ.filter fun y : G => a * y = y * a).card

theorem centralizerCard_pos (a : G) : 0 < centralizerCard a :=
  Finset.card_pos.mpr ⟨1, by simp⟩

theorem centralizerCard_le (a : G) : centralizerCard a ≤ Fintype.card G :=
  Finset.card_le_univ _

theorem intertwiner_card {a c d : G} (hc : IsConj a c) (hd : IsConj a d) :
    (Finset.univ.filter fun y : G => c * y = y * d).card = centralizerCard a := by
  obtain ⟨p, rfl⟩ := isConj_iff.mp hc
  obtain ⟨q, rfl⟩ := isConj_iff.mp hd
  refine Finset.card_bij' (fun y _ => p⁻¹ * y * q) (fun y _ => p * y * q⁻¹) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    calc a * (p⁻¹ * y * q) = p⁻¹ * (p * a * p⁻¹ * y) * q := by group
      _ = _ := by rw [hy]; group
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    calc p * a * p⁻¹ * (p * y * q⁻¹) = p * (a * y) * q⁻¹ := by group
      _ = _ := by rw [hy]; group
  · intro y _
    group
  · intro y _
    group

/-- The size of a conjugacy class times the size of the centralizer is the group order. -/
theorem class_card (a : G) [DecidablePred (IsConj a)] :
    (Finset.univ.filter (IsConj a)).card * centralizerCard a = Fintype.card G := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G))
    (t := Finset.univ.filter (IsConj a)) (f := fun y => y * a * y⁻¹)
    (fun y _ => by simp [isConj_iff])
  rw [Finset.card_univ] at h
  rw [h, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← intertwiner_card (Finset.mem_filter.mp hc).2 (IsConj.refl a)]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mul_inv_eq_iff_eq_mul, eq_comm]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq V] in
/-- Fixed configurations on a connected graph: none unless all vertex values are conjugate. -/
theorem fixed_card {s t : E → V} (hc : Linked s t) (v₀ : V) (g : V → G)
    [Decidable (∀ v, IsConj (g v₀) (g v))] :
    (Finset.univ.filter fun x : E → G => linkAction s t g x = x).card =
      if ∀ v, IsConj (g v₀) (g v) then centralizerCard (g v₀) ^ Fintype.card E else 0 := by
  split_ifs with h
  · have e : (Finset.univ.filter fun x : E → G => linkAction s t g x = x) =
        Fintype.piFinset fun e => Finset.univ.filter fun y : G => g (s e) * y = y * g (t e) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      refine ⟨fun h => fixed_edge h, fun h => ?_⟩
      funext e
      rw [linkAction_apply, mul_inv_eq_iff_eq_mul]
      exact h e
    rw [e, Fintype.card_piFinset, Finset.prod_congr rfl fun e _ =>
      intertwiner_card (h (s e)) (h (t e)), Finset.prod_const, Finset.card_univ]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    refine h fun v => hc.propagate (R := fun v w => IsConj (g v) (g w))
      ⟨fun _ => IsConj.refl _, IsConj.symm, IsConj.trans⟩ (fun e => ?_) v₀ v
    refine isConj_iff.mpr ⟨(x e)⁻¹, ?_⟩
    rw [mul_assoc, inv_inv, fixed_edge hx e, inv_mul_cancel_left]

/-- Let the graph be connected with at least one vertex and `|E| + 1 = |V| + b`. The number of orbits of all vertex
transformations, times `|G|`, is the sum over `a` of the `b`-th power of the size of the
centralizer of `a`. -/
theorem full_orbits {s t : E → V} (hc : Linked s t) [Nonempty V] {b : ℕ}
    (hb : Fintype.card E + 1 = Fintype.card V + b) :
    orbitCount (linkAction (G := G) s t) * Fintype.card G = ∑ a : G, centralizerCard a ^ b := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨v₀⟩).ne'
  have hE : Fintype.card E = n + b := by omega
  have cnt (a : G) : (Finset.univ.filter fun g : V → G => g v₀ = a ∧ ∀ v, IsConj (g v₀) (g v)).card
      = (Finset.univ.filter (IsConj a)).card ^ n := by
    have e : (Finset.univ.filter fun g : V → G => g v₀ = a ∧ ∀ v, IsConj (g v₀) (g v)) =
        Fintype.piFinset fun v => if v = v₀ then {a} else Finset.univ.filter (IsConj a) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨rfl, h⟩ v
        split_ifs with hv
        · rw [hv]; exact Finset.mem_singleton_self _
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h v⟩
      · intro h
        have h0 : g v₀ = a := by simpa using h v₀
        refine ⟨h0, fun v => ?_⟩
        rw [h0]
        by_cases hv : v = v₀
        · rw [hv, h0]
        · simpa [hv] using h v
    rw [e, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀),
      Finset.prod_congr rfl fun v hv => by rw [ite_eq_right (Finset.ne_of_mem_erase hv)],
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hn]
    simp
  have h := burnside (linkAction (G := G) s t)
  simp only [fixed_card hc v₀] at h
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun g : V → G => g v₀)] at h
  have h2 (a : G) : ∑ g : V → G with g v₀ = a, (if ∀ v, IsConj (g v₀) (g v) then
      centralizerCard (g v₀) ^ Fintype.card E else 0) =
      Fintype.card G ^ n * centralizerCard a ^ b := by
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_congr rfl fun g hg => by
      rw [(Finset.mem_filter.mp hg).2.1], Finset.sum_const, cnt, smul_eq_mul, hE, pow_add,
      ← mul_assoc, ← mul_pow, class_card]
  simp only [h2] at h
  rw [← Finset.mul_sum, Fintype.card_fun, hn, pow_succ] at h
  have hp : 0 < Fintype.card G ^ n := pow_pos Fintype.card_pos n
  refine Nat.eq_of_mul_eq_mul_left hp ?_
  rw [h]
  ring

/-- Transformations equal to the identity on `B`, acting on link configurations. -/
def interiorAction (s t : E → V) (B : Set V) :
    interiorGroup (G := G) B →* Equiv.Perm (E → G) :=
  (linkAction s t).comp (interiorGroup B).subtype

omit [DecidableEq G] in
/-- Order of the group of transformations equal to the identity on `B`. -/
theorem interior_card (B : Finset V) [Fintype (interiorGroup (G := G) (B : Set V))] :
    Fintype.card (interiorGroup (G := G) (B : Set V)) * Fintype.card G ^ B.card =
      Fintype.card G ^ Fintype.card V := by
  have e : Fintype.card (interiorGroup (G := G) (B : Set V)) = Fintype.card G ^ Bᶜ.card := by
    have : Fintype.card (interiorGroup (G := G) (B : Set V)) = Fintype.card ({v // v ∈ Bᶜ} → G) :=
      Fintype.card_congr
        { toFun := fun g v => g.1 v.1
          invFun := fun f => ⟨fun v => if h : v ∈ Bᶜ then f ⟨v, h⟩ else 1, fun v hv => by
            have : ¬ v ∈ Bᶜ := by simpa using hv
            simp only [this, dite_false]⟩
          left_inv := fun g => by
            ext v
            by_cases h : v ∈ Bᶜ
            · simp only [h, dite_true]
            · simp only [h, dite_false]
              exact (g.2 v (by simpa using h)).symm
          right_inv := fun f => by
            funext v
            simp only [v.2, dite_true] }
    rw [this, Fintype.card_fun, Fintype.card_coe]
  rw [e, ← pow_add, Finset.card_compl_add_card]

/-- Let the graph be connected with `|E| + 1 = |V| + b`, and let `B` be nonempty. The number of orbits
of the transformations equal to `1` on `B`, times `|G|`, is `|G| ^ (b + |B|)`. -/
theorem interior_orbits {s t : E → V} (hc : Linked s t) {b : ℕ}
    (hb : Fintype.card E + 1 = Fintype.card V + b) {B : Finset V} (hB : B.Nonempty) :
    orbitCount (interiorAction (G := G) s t B) * Fintype.card G =
      Fintype.card G ^ (b + B.card) := by
  classical
  obtain ⟨v, hv⟩ := hB
  have h := burnside (interiorAction (G := G) s t B)
  rw [Finset.sum_eq_single 1] at h
  · have h1 : (Finset.univ.filter fun x : E → G =>
        interiorAction s t (B : Set V) 1 x = x).card = Fintype.card G ^ Fintype.card E := by
      simp
    rw [h1] at h
    have hp : 0 < Fintype.card G ^ Fintype.card V := pow_pos Fintype.card_pos _
    refine Nat.eq_of_mul_eq_mul_right hp ?_
    calc _ = orbitCount (interiorAction (G := G) s t B) *
          (Fintype.card (interiorGroup (G := G) (B : Set V)) * Fintype.card G ^ B.card) *
            Fintype.card G := by rw [interior_card]; ring
      _ = Fintype.card G ^ (Fintype.card E + 1) * Fintype.card G ^ B.card := by
        rw [← mul_assoc, ← h]; ring
      _ = _ := by rw [hb]; ring
  · intro g _ hg
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hg (Subtype.ext (free_of_vertex hc hx (g.2 v hv)))
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq E] in
/-- A connected graph has at least `|V| - 1` edges. -/
theorem edges_ge {s t : E → V} (hc : Linked s t) [Nonempty V] :
    ∃ b, Fintype.card E + 1 = Fintype.card V + b := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine Nat.exists_eq_add_of_le ?_
  let F : (interiorGroup (G := Equiv.Perm Bool) (({v₀} : Finset V) : Set V)) → (E → Equiv.Perm Bool) :=
    fun g => linkAction s t g.1 1
  have hF : Function.Injective F := by
    intro g h e
    have h2 : linkAction s t (h.1⁻¹ * g.1) 1 = 1 := by
      rw [map_mul, Equiv.Perm.mul_apply, map_inv]
      exact (Equiv.Perm.inv_eq_iff_eq).mpr e
    have h3 := free_of_vertex hc h2 (v := v₀) (by
      rw [Pi.mul_apply, Pi.inv_apply, g.2 v₀ (by simp), h.2 v₀ (by simp), inv_one, one_mul])
    exact Subtype.ext (inv_mul_eq_one.mp h3).symm
  have h1 := interior_card (G := Equiv.Perm Bool) ({v₀} : Finset V)
  have h2 : Fintype.card (interiorGroup (G := Equiv.Perm Bool) (({v₀} : Finset V) : Set V)) ≤
      Fintype.card (E → Equiv.Perm Bool) := by
    have := Nat.card_le_card_of_injective F hF
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  rw [Finset.card_singleton, pow_one] at h1
  rw [Fintype.card_fun] at h2
  have h3 : Fintype.card (Equiv.Perm Bool) ^ Fintype.card V ≤
      Fintype.card (Equiv.Perm Bool) ^ (Fintype.card E + 1) := by
    rw [← h1, pow_succ]
    exact Nat.mul_le_mul_right _ h2
  exact (Nat.pow_le_pow_iff_right (by decide)).mp h3

/-- The average over transformations equal to the identity on `B`. -/
def interiorProj (G : Type*) [Group G] [Fintype G] [DecidableEq G] (s t : E → V) (B : Set V) :
    Matrix (E → G) (E → G) ℂ :=
  proj (induced (interiorAction s t B)) 1

/-- The average over all vertex transformations. -/
def fullProj (G : Type*) [Group G] [Fintype G] [DecidableEq G] (s t : E → V) :
    Matrix (E → G) (E → G) ℂ :=
  proj (induced (linkAction s t)) 1

theorem interiorProj_empty (s t : E → V) : interiorProj G s t ∅ = fullProj G s t := by
  refine (proj_eq_iff (linkAction (G := G) s t) (interiorGroup ∅)).mpr ?_
  refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => ?_)
  exact ⟨fun ⟨g, h⟩ => ⟨g.1, h⟩, fun ⟨g, h⟩ => ⟨⟨g, fun v hv => hv.elim⟩, h⟩⟩

/-- Ranks of the two averages on any finite graph, as orbit counts. -/
theorem rank_orbits (s t : E → V) (B : Set V) :
    (interiorProj G s t B).rank = orbitCount (interiorAction (G := G) s t B) ∧
      (fullProj G s t).rank = orbitCount (linkAction (G := G) s t) :=
  ⟨rank_proj _, rank_proj _⟩

/-- For a connected graph with `|E| + 1 = |V| + b` and nonempty `B`, the difference of ranks in terms
of centralizer sizes. -/
theorem rank_difference {s t : E → V} (hc : Linked s t) {b : ℕ}
    (hb : Fintype.card E + 1 = Fintype.card V + b) {B : Finset V} (hB : B.Nonempty) :
    (((interiorProj G s t B).rank : ℚ) - (fullProj G s t).rank) * Fintype.card G =
      (Fintype.card G : ℚ) ^ (b + B.card) - ∑ a : G, (centralizerCard a : ℚ) ^ b := by
  have : Nonempty V := ⟨hB.choose⟩
  rw [(rank_orbits s t _).1, (rank_orbits s t (B : Set V)).2, sub_mul]
  have h1 := interior_orbits (G := G) hc hb hB
  have h2 := full_orbits (G := G) hc hb
  congr 1
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem centralizer_sum_le (b : ℕ) :
    ∑ a : G, centralizerCard a ^ b ≤ Fintype.card G ^ (b + 1) := by
  calc _ ≤ ∑ _a : G, Fintype.card G ^ b :=
        Finset.sum_le_sum fun a _ => Nat.pow_le_pow_left (centralizerCard_le a) b
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_succ, mul_comm]

theorem centralizer_sum_eq_iff (b : ℕ) :
    ∑ a : G, centralizerCard a ^ b = Fintype.card G ^ (b + 1) ↔
      b = 0 ∨ ∀ x y : G, x * y = y * x := by
  have e : Fintype.card G ^ (b + 1) = ∑ _a : G, Fintype.card G ^ b := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_succ, mul_comm]
  rw [e, Finset.sum_eq_sum_iff_of_le fun a _ => Nat.pow_le_pow_left (centralizerCard_le a) b]
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hb x y => ?_
    have h1 := Nat.pow_left_injective hb (h x (Finset.mem_univ _))
    have h2 := (Finset.card_eq_iff_eq_univ _).mp h1
    have h3 : y ∈ Finset.univ.filter fun y : G => x * y = y * x := by
      rw [h2]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp h3).2
  · rintro (rfl | h) a _
    · rfl
    · rw [centralizerCard, Finset.filter_true_of_mem fun y _ => h a y, Finset.card_univ]

/-- On a finite connected graph with at least one vertex, the average over transformations equal to
the identity on `B` agrees with the full average exactly when `G` is trivial, or `B` is empty, or
`B` is a single vertex and either `G` is commutative or the graph is a tree
(`|E| + 1 = |V|`). -/
theorem projectors_agree_iff {s t : E → V} (hc : Linked s t) [Nonempty V] (B : Finset V) :
    interiorProj G s t B = fullProj G s t ↔
      Fintype.card G = 1 ∨ B = ∅ ∨
        (B.card = 1 ∧ ((∀ x y : G, x * y = y * x) ∨ Fintype.card E + 1 = Fintype.card V)) := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [interiorProj_empty]
  obtain ⟨b, hb⟩ := edges_ge hc
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have h1 := interior_orbits (G := G) hc hb hB
  have h2 := full_orbits (G := G) hc hb
  have h3 : interiorProj G s t B = fullProj G s t ↔
      Fintype.card G ^ (b + B.card) = ∑ a : G, centralizerCard a ^ b := by
    rw [← h1, ← h2]
    refine (proj_eq_iff (linkAction (G := G) s t) (interiorGroup (B : Set V))).trans ?_
    exact ⟨fun h => congrArg (· * Fintype.card G) h, Nat.eq_of_mul_eq_mul_right hG⟩
  have tree : Fintype.card E + 1 = Fintype.card V ↔ b = 0 := by omega
  rw [h3, tree]
  have hB1 : 1 ≤ B.card := hB.card_pos
  constructor
  · intro h
    by_cases g1 : Fintype.card G = 1
    · exact Or.inl g1
    refine Or.inr (Or.inr ?_)
    have hle : Fintype.card G ^ (b + B.card) ≤ Fintype.card G ^ (b + 1) :=
      h.trans_le (centralizer_sum_le b)
    have hc1 := (Nat.pow_le_pow_iff_right (by omega)).mp hle
    have hc2 : B.card = 1 := by omega
    rw [hc2] at h
    exact ⟨hc2, ((centralizer_sum_eq_iff b).mp h.symm).symm⟩
  · rintro (h | h | ⟨h, h'⟩)
    · have hs : Subsingleton G := (Fintype.card_le_one_iff_subsingleton).mp h.le
      have := (centralizer_sum_eq_iff (G := G) b).mpr (Or.inr fun x y => Subsingleton.elim _ _)
      rw [this, h, one_pow, one_pow]
    · exact absurd h hB.ne_empty
    · rw [h]
      exact ((centralizer_sum_eq_iff b).mpr h'.symm).symm

/-- Two or more fixed vertices on a connected graph never give the full average when `G` is
nontrivial. -/
theorem several_vertices {s t : E → V} (hc : Linked s t) [Nonempty V] [Nontrivial G] {B : Finset V}
    (hB : 2 ≤ B.card) : interiorProj G s t B ≠ fullProj G s t := by
  intro h
  rcases (projectors_agree_iff hc B).mp h with h | h | h
  · exact Fintype.one_lt_card.ne' h
  · rw [h] at hB
    simp at hB
  · omega

end Graphs

section Checks

variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

theorem edge_linked : Linked (fun _ : Unit => false) (fun _ => true) := by
  have h : Relation.EqvGen (fun v w => ∃ _e : Unit, false = v ∧ true = w) false true :=
    .rel _ _ ⟨(), rfl, rfl⟩
  intro v w
  cases v <;> cases w
  exacts [.refl _, h, h.symm, .refl _]

theorem loop_linked : Linked (fun _ : Unit => ()) (fun _ => ()) := fun _ _ => .refl _

theorem edgeProj_eq (B : Set Bool) :
    edgeProj G B = interiorProj G (fun _ : Unit => false) (fun _ => true) B := by
  unfold edgeProj interiorProj interiorAction
  congr

theorem loopProj_eq : loopProj G = fullProj G (fun _ : Unit => ()) (fun _ => ()) := rfl

/-- The one-edge case of `projectors_agree_iff`. If at most one endpoint is fixed the averages agree. With
both endpoints fixed they agree only for the trivial group. This matches `T001_123.edgeProj_eq_fixed_iff`. -/
theorem edge_check (B : Finset Bool) :
    edgeProj G (B : Set Bool) = edgeProj G ∅ ↔ Fintype.card G = 1 ∨ B ≠ Finset.univ := by
  rw [edgeProj_eq, edgeProj_eq, interiorProj_empty, projectors_agree_iff edge_linked]
  have : B = ∅ ∨ B.card = 1 ↔ B ≠ Finset.univ := by revert B; decide
  rw [← this]
  simp

/-- The one-loop case of `projectors_agree_iff`, in agreement with
`T001_123.loopProj_eq_one_iff`. -/
theorem loop_check : loopProj G = 1 ↔ ∀ x y : G, x * y = y * x := by
  have h : interiorProj G (fun _ : Unit => ()) (fun _ => ()) (({()} : Finset Unit) : Set Unit) = 1 := by
    refine (proj_eq_one_iff (interiorAction (G := G) _ _ _)).mpr fun g x => ?_
    have : g = 1 := Subtype.ext (funext fun v => g.2 v (by simp))
    rw [this, map_one]
    rfl
  rw [loopProj_eq, eq_comm, ← h, projectors_agree_iff loop_linked]
  constructor
  · rintro (h | h | ⟨-, h | h⟩)
    · have hs : Subsingleton G := (Fintype.card_le_one_iff_subsingleton).mp h.le
      exact fun x y => Subsingleton.elim _ _
    · simp at h
    · exact h
    · simp at h
  · exact fun h => Or.inr (Or.inr ⟨by simp, Or.inl h⟩)

end Checks

section GraphTraces

open scoped ComplexOrder

variable {V E G : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

/-- Let `T` be real symmetric, invariant under all vertex transformations of a finite graph, with some
power `T^k`, `k ≥ 1`, having only positive entries. The trace ratios of the full average and of the
average over transformations equal to the identity on `B` both tend to `1`, for every `B`. -/
theorem graph_limit (s t : E → V) (B : Set V) (T : Matrix (E → G) (E → G) ℝ) (ht : Tᵀ = T)
    (hA : ∀ g x y, T (linkAction s t g x) (linkAction s t g y) = T x y) {k : ℕ} (hk : k ≠ 0)
    (hpos : ∀ x y, 0 < (T ^ k) x y) :
    Tendsto (traceRatio (fullProj G s t) (T.map Complex.ofRealHom)) atTop (𝓝 1) ∧
      Tendsto (traceRatio (interiorProj G s t B) (T.map Complex.ofRealHom)) atTop (𝓝 1) :=
  ⟨ratio_tendsto_one _ T ht hA hk hpos,
    ratio_tendsto_one (interiorAction s t B) T ht (fun g => hA g.1) hk hpos⟩

omit [DecidableEq V] in
/-- For positive definite `S` on link configurations and one `N ≥ 1`, the trace with the average over
transformations equal to the identity on `B` equals the full trace exactly when those transformations
fix every configuration. -/
theorem graph_trace_eq_iff (s t : E → V) (B : Set V) {S : Matrix (E → G) (E → G) ℂ}
    (hp : S.PosDef) {N : ℕ} (hN : N ≠ 0) :
    (interiorProj G s t B * S ^ N).trace = (S ^ N).trace ↔
      ∀ g ∈ interiorGroup (G := G) B, ∀ x, linkAction s t g x = x :=
  (average_trace_eq_iff (interiorAction s t B) hp hN).trans
    ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

end GraphTraces

def rank_proj_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.rank_proj"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def rank_orbits_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.rank_orbits"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def trace_eq_iff_posDef_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.trace_eq_iff_posDef"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def trace_eq_iff_posSemidef_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.trace_eq_iff_posSemidef"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def trace_eq_iff_even_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.trace_eq_iff_even"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def average_trace_eq_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.average_trace_eq_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def graph_trace_eq_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.graph_trace_eq_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def odd_equality_insufficient_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.odd_equality_insufficient"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def semidefinite_insufficient_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.semidefinite_insufficient"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def ratio_even_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.ratio_even"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def ratio_converges_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.ratio_converges_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def ratio_converges_iff_symmetric_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.ratio_converges_iff_symmetric"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def ratio_posSemidef_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.ratio_posSemidef"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def ratio_tendsto_one_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.ratio_tendsto_one"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def graph_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.graph_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def trace_lower_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.trace_lower"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def ratio_alternates_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.ratio_alternates"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def ratio_two_limits_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.ratio_two_limits"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def signed_kernel_zero_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.signed_kernel_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def full_orbits_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.full_orbits"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def interior_orbits_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.interior_orbits"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def rank_difference_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.rank_difference"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def projectors_agree_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.projectors_agree_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def edge_check_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.edge_check"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def loop_check_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.loop_check"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def several_vertices_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.several_vertices"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 164
    lineEnd := 166
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def interiorProj_empty_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_136.interiorProj_empty"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 164
    lineEnd := 166
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_136
