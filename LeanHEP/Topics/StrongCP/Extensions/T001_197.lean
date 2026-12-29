/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Where the last time slice ends

Ai:2024vfa (2403.00747v1), torus.tex L945–977, EQ-33, EQ-35 and EQ-36.
Signed by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: ultra.

ASSUMP-22 gives times iβ/N for i = 0,…,N. Thus N = n+1 intervals have n
interior times. In the finite analogue each insertion sums two states x,y
with weight P(x,y) K(y,previous). We allow any complex matrix P. Identity
insertions on the state space use P = 1. The final constrained measure
at L975 can instead be modeled by a diagonal weight. No gauge-fixing
identity, functional measure or continuum field theory is assumed proved.

For a working copy of the pinned source replace “N+1 segments” at L945 by
“N segments with N+1 time points”. Multiply the joint integrands ending
at L951, L962, L971, L974 and L975 by the following factor inside the
intermediate-state integrations, once outside the product over i.
\[
  \langle {\bf A}_{\mathcal A}({\bf x})|
  \e^{-\Delta\tau H'}|{\bf A}^{t_{N-1}}({\bf x})\rangle ,
  \qquad {\bf A}^{t_0}={\bf A}^{t_N}={\bf A}_{\mathcal A}.
\]
This closes the chain. For general P it gives K(PK)^n, which reduces to
K^(n+1) if PK = K. The endpoint convention agrees with L988–990.
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_197

open Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Joint finite sum, removing the first pair of insertions at each recursion.
The terminal weight g sees the last intermediate state, or the start for n = 0. -/
def slices (P K : Matrix S S ℂ) (g : S → ℂ) : ℕ → S → ℂ
  | 0, a => g a
  | n+1, a => ∑ x, ∑ y, slices P K g n x * (P x y * K y a)

/-- Summing the auxiliary state gives one PK per interior time. -/
theorem slices_eq (P K : Matrix S S ℂ) (g : S → ℂ) (n : ℕ) (a : S) :
    slices P K g n a = ∑ z, g z * ((P * K) ^ n) z a := by
  induction n generalizing a with
  | zero => simp [slices, Matrix.one_apply]
  | succ n ih =>
    rw [slices, pow_succ]
    conv_lhs =>
      arg 2
      ext x
      rw [← Finset.mul_sum, ← Matrix.mul_apply, ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Matrix.mul_apply, Finset.mul_sum]
    simp only [mul_assoc]

/-- EQ-33. The printed product sums an entire column, which is 1 for n = 0. -/
theorem printed (P K : Matrix S S ℂ) (n : ℕ) (a : S) :
    slices P K (fun _ => 1) n a = ∑ z, ((P * K) ^ n) z a := by
  simp [slices_eq]

/-- EQ-36. A finite slice weight absorbs the remaining measure factor. -/
theorem weighted (w : S → ℂ) (K : Matrix S S ℂ) (n : ℕ) (a : S) :
    slices (Matrix.diagonal w) K (fun _ => 1) (n+1) a =
      ∑ x, slices (Matrix.diagonal w) K (fun _ => 1) n x * (w x * K x a) := by
  rw [slices]
  simp_rw [← Finset.mul_sum, ← Matrix.mul_apply, Matrix.diagonal_mul]

theorem closed (P K : Matrix S S ℂ) (n : ℕ) (a : S) :
    slices P K (K a) n a = (K * (P * K) ^ n) a a := by
  rw [slices_eq, Matrix.mul_apply]

theorem composition (P K : Matrix S S ℂ) (h : P * K = K) (n : ℕ) (a : S) :
    slices P K (K a) n a = (K ^ (n+1)) a a := by
  rw [closed, h, pow_succ']

/-- An arbitrary K composes by summing just x at each interior time.
The terminal row adds the single last factor from x to the fixed endpoint. -/
theorem ordinary (K : Matrix S S ℂ) (n : ℕ) (a : S) :
    (K ^ (n+1)) a a = slices 1 K (K a) n a ∧
    ∀ m b, slices 1 K (K a) (m+1) b = ∑ x, slices 1 K (K a) m x * K x b := by
  refine ⟨(composition 1 K (one_mul K) n a).symm, ?_⟩
  intro m b
  rw [slices]
  simp_rw [← Finset.mul_sum, ← Matrix.mul_apply, one_mul]

omit [DecidableEq S] in
/-- Includes a zero multiplier. Apply also with the vectors reversed for
two-way proportionality, equivalent to allowing only nonzero multipliers. -/
theorem scale_iff (d g : S → ℂ) :
    (∃ c : ℂ, ∀ a, d a = c * g a) ↔
      (∀ a b, d a * g b = d b * g a) ∧ ((∀ a, g a = 0) → ∀ a, d a = 0) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun a b => by rw [hc a, hc b]; ring, fun h a => by rw [hc, h, mul_zero]⟩
  rintro ⟨hm, hz⟩
  by_cases h : ∀ a, g a = 0
  · exact ⟨0, fun a => by rw [hz h, zero_mul]⟩
  push Not at h
  obtain ⟨b, hb⟩ := h
  refine ⟨d b / g b, fun a => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hb]
  exact hm a b

/-- An endpoint-free normalization exists exactly on this locus of P,K,n.
The left side uses the orientation of L947–948. -/
theorem endpoint_test (P K : Matrix S S ℂ) (n : ℕ) :
    let d := fun a => (K ^ (n+1)) a a
    let g := fun a => ∑ z, ((P * K) ^ n) z a
    (∃ c : ℂ, ∀ a, d a = c * slices P K (fun _ => 1) n a) ↔
      (∀ a b, d a * g b = d b * g a) ∧ ((∀ a, g a = 0) → ∀ a, d a = 0) := by
  dsimp only
  simp_rw [printed]
  exact scale_iff _ _

/-- For diagonal kernels with identity insertions the open and closed weights are adjacent powers. -/
theorem diagonal_case (v : S → ℂ) (n : ℕ) (a : S) :
    slices 1 (Matrix.diagonal v) (fun _ => 1) n a = v a ^ n ∧
      (Matrix.diagonal v ^ (n+1)) a a = v a ^ (n+1) := by
  simp [printed, Matrix.diagonal_pow, Matrix.diagonal_apply]

/-- A single kernel fails for every positive number of intervals. -/
theorem finite_failure (n : ℕ) :
    let K := Matrix.diagonal (![1, (1:ℂ)/2] : Fin 2 → ℂ)
    ¬ ∃ c : ℂ, ∀ a, (K ^ (n+1)) a a = c * slices 1 K (fun _ => 1) n a := by
  dsimp only
  let v : Fin 2 → ℂ := ![1, (1:ℂ)/2]
  rintro ⟨c, h⟩
  have hc := h 0
  rw [(diagonal_case v n 0).1, (diagonal_case v n 0).2] at hc
  simp [v] at hc
  have he := h 1
  rw [(diagonal_case v n 1).1, (diagonal_case v n 1).2, ← hc, one_mul, pow_succ] at he
  exact (show v 1 ≠ 1 by norm_num [v]) (mul_left_cancel₀
    (pow_ne_zero n (show v 1 ≠ 0 by norm_num [v])) (he.trans (mul_one _).symm))

omit [DecidableEq S] in
/-- Each n on a nonempty finite space admits a largest printed magnitude. -/
theorem max_endpoints [Nonempty S] (g : ℕ → S → ℂ) :
    ∃ b : ℕ → S, ∀ n a, ‖g n a‖ ≤ ‖g n (b n)‖ := by
  have h (n : ℕ) : ∃ i, ∀ a, ‖g n a‖ ≤ ‖g n i‖ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖g n j‖)
      Finset.univ_nonempty
    exact ⟨i, fun a => hi a (Finset.mem_univ _)⟩
  exact Classical.skolem.mp h

/-- At a maximal coordinate of g, use its ratio when possible and zero
when g vanishes. No limit of the vectors themselves is needed. -/
def ratio (d g : S → ℂ) (b : S) : ℂ := if g b = 0 then 0 else d b / g b

omit [DecidableEq S] in
/-- For arbitrary sequences of target and printed vectors, this tests
vanishing absolute error even when normalization can depend on N. -/
theorem varying_scale_iff (d g : ℕ → S → ℂ) (b : ℕ → S)
    (hb : ∀ n a, ‖g n a‖ ≤ ‖g n (b n)‖) :
    (∃ c : ℕ → ℂ, ∀ a, Tendsto (fun n => d n a - c n * g n a) atTop (𝓝 0)) ↔
      ∀ a, Tendsto (fun n => d n a - ratio (d n) (g n) (b n) * g n a) atTop (𝓝 0) := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨c, hc⟩ a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : ∀ᶠ n in atTop, ∀ i, ‖d n i - c n * g n i‖ < ε / 2 := by
    rw [eventually_all]
    intro i
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp (hc i) _ (half_pos hε))
  filter_upwards [h] with n hn
  rw [dist_zero_right]
  by_cases hz : g n (b n) = 0
  · have hga := hb n a
    rw [hz, norm_zero, norm_le_zero_iff] at hga
    simpa only [hga, mul_zero] using (hn a).trans (half_lt_self hε)
  have he : d n a - ratio (d n) (g n) (b n) * g n a =
      (d n a - c n * g n a) - (d n (b n) - c n * g n (b n)) * (g n a / g n (b n)) := by
    rw [ratio, ite_eq_right hz]
    field_simp
    ring
  rw [he]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_mul, norm_div]
  have hle := mul_le_of_le_one_right (norm_nonneg (d n (b n) - c n * g n (b n)))
    (div_le_one_of_le₀ (hb n a) (norm_nonneg _))
  exact (add_lt_add (hn a) (hle.trans_lt (hn (b n)))).trans_eq (add_halves ε)

/-- Any entrywise limits of the two relevant powers determine the error.
This allows N-dependent insertions and kernels with no semigroup law. -/
theorem residual_limit (P K : ℕ → Matrix S S ℂ) (A B : Matrix S S ℂ)
    (hA : ∀ i j, Tendsto (fun n => ((P n * K n) ^ n) i j) atTop (𝓝 (A i j)))
    (hB : ∀ a, Tendsto (fun n => (K n ^ (n+1)) a a) atTop (𝓝 (B a a)))
    (c : ℂ) (a : S) :
    Tendsto (fun n => (K n ^ (n+1)) a a - c * slices (P n) (K n) (fun _ => 1) n a)
      atTop (𝓝 (B a a - c * ∑ z, A z a)) := by
  simp_rw [printed]
  exact (hB a).sub ((tendsto_finsetSum _ (fun z _ => hA z a)).const_mul c)

/-- A time step scaled so that the whole interval has length one. -/
def step (E : ℝ → Matrix S S ℂ) (n : ℕ) := E (1 / (n + 1 : ℝ))

theorem time_power (E : ℝ → Matrix S S ℂ) (h0 : E 0 = 1)
    (hadd : ∀ s t, E (s+t) = E s * E t) (t : ℝ) (n : ℕ) :
    E t ^ n = E (n * t) := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, hadd]

/-- With identity insertions, the exact evolution closes at time one.
The printed column is evaluated at time n/(n+1). -/
theorem evolution_limit (E : ℝ → Matrix S S ℂ) (h0 : E 0 = 1)
    (hadd : ∀ s t, E (s+t) = E s * E t) (hc : Continuous E) (c : ℂ) (a : S) :
    Tendsto (fun n => (step E n ^ (n+1)) a a -
      c * slices 1 (step E n) (fun _ => 1) n a)
      atTop (𝓝 (E 1 a a - c * ∑ z, E 1 z a)) := by
  apply residual_limit (fun _ => 1) (step E) (E 1) (E 1)
  · intro i j
    have ht : Tendsto (fun n : ℕ => 1 - 1 / (n + 1 : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hr (n : ℕ) : (n : ℝ) * (1 / (n + 1 : ℝ)) = 1 - 1 / (n + 1 : ℝ) := by
      field_simp
      ring
    simp_rw [one_mul, step, time_power E h0 hadd, hr]
    exact ((hc.matrix_elem i j).tendsto 1).comp ht
  · intro i
    have hr (n : ℕ) : ((n+1 : ℕ) : ℝ) * (1 / (n + 1 : ℝ)) = 1 := by
      rw [Nat.cast_succ]
      field_simp
    simp_rw [step, time_power E h0 hadd, hr]
    exact tendsto_const_nhds

/-- For a continuous real-time group, allowing the scalar to vary with
the subdivision gives precisely the same limiting test. -/
theorem evolution_scale_iff (E : ℝ → Matrix S S ℂ) (h0 : E 0 = 1)
    (hadd : ∀ s t, E (s+t) = E s * E t) (hc : Continuous E) :
    (∃ c : ℕ → ℂ, ∀ a, Tendsto (fun n => (step E n ^ (n+1)) a a -
      c n * slices 1 (step E n) (fun _ => 1) n a) atTop (𝓝 0)) ↔
    (∃ c : ℂ, ∀ a, E 1 a a = c * ∑ z, E 1 z a) := by
  let d := fun (n : ℕ) (a : S) => (step E n ^ (n+1)) a a
  let g := fun (n : ℕ) (a : S) => slices 1 (step E n) (fun _ => 1) n a
  have hd (a : S) : Tendsto (fun n => d n a) atTop (𝓝 (E 1 a a)) := by
    simpa [d] using evolution_limit E h0 hadd hc 0 a
  have hg (a : S) : Tendsto (fun n => g n a) atTop (𝓝 (∑ z, E 1 z a)) := by
    simpa [d, g] using (hd a).sub (evolution_limit E h0 hadd hc 1 a)
  constructor
  · rintro ⟨c, h⟩
    apply (scale_iff _ _).mpr
    constructor
    · intro a b
      have ht : Tendsto (fun n => d n a * g n b - d n b * g n a) atTop (𝓝 0) := by
        have hsub := ((h a).mul (hg b)).sub ((h b).mul (hg a))
        simp only [zero_mul, sub_zero] at hsub
        refine hsub.congr' (Eventually.of_forall fun n => ?_)
        dsimp [d, g]
        ring
      exact sub_eq_zero.mp (tendsto_nhds_unique
        (((hd a).mul (hg b)).sub ((hd b).mul (hg a))) ht)
    · intro hz a
      have inv : E 1 * E (-1) = 1 := by rw [← hadd, add_neg_cancel, h0]
      have hsum : (∑ i, (E 1 * E (-1)) i a) = 0 := by
        simp_rw [Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hz, zero_mul, Finset.sum_const_zero]
      simp [inv, Matrix.one_apply] at hsum
  · rintro ⟨c, h⟩
    refine ⟨fun _ => c, fun a => ?_⟩
    have ht := evolution_limit E h0 hadd hc c a
    rw [sub_eq_zero.mpr (h a)] at ht
    exact ht

open scoped Matrix.Norms.Operator in
/-- Take B = −β H′ in a finite basis. At c = 1 the limit is minus the
off-diagonal column sum. By uniqueness of limits, some fixed c gives
zero limiting error at every endpoint iff the limiting vectors satisfy scale_iff. -/
theorem exponential_limit (B : Matrix S S ℂ) (c : ℂ) (a : S) :
    let E := fun t : ℝ => NormedSpace.exp (t • B)
    Tendsto (fun n => (step E n ^ (n+1)) a a -
      c * slices 1 (step E n) (fun _ => 1) n a)
      atTop (𝓝 (NormedSpace.exp B a a - c * ∑ z, NormedSpace.exp B z a)) := by
  let E := fun t : ℝ => NormedSpace.exp (t • B)
  have h0 : E 0 = 1 := by simp [E]
  have ha (s t : ℝ) : E (s+t) = E s * E t := by
    unfold E
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl B).smul_left s).smul_right t)]
  have hc : Continuous E := NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  simpa only [E, one_smul] using evolution_limit E h0 ha hc c a

/-- Symmetric example I + (exp t − 1) vvᵀ/5 with v = (1,2). -/
def exampleFlow (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let q : ℂ := (↑(Real.exp t) - 1) / 5
  !![1 + q, 2*q; 2*q, 1 + 4*q]

theorem example_evolution :
    exampleFlow 0 = 1 ∧
    (∀ s t, exampleFlow (s+t) = exampleFlow s * exampleFlow t) ∧
    Continuous exampleFlow := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [exampleFlow, Matrix.one_apply]
  · intro s t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleFlow, Real.exp_add, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [exampleFlow] <;> fun_prop

/-- Even after taking the limit no common normalization works in this example. -/
theorem persistent_failure :
    ¬ ∃ c : ℂ, ∀ a, Tendsto (fun n => (step exampleFlow n ^ (n+1)) a a -
      c * slices 1 (step exampleFlow n) (fun _ => 1) n a) atTop (𝓝 0) := by
  rintro ⟨c, h⟩
  obtain ⟨h0, ha, hc⟩ := example_evolution
  have he (a : Fin 2) : exampleFlow 1 a a = c * ∑ z, exampleFlow 1 z a :=
    sub_eq_zero.mp (tendsto_nhds_unique (evolution_limit _ h0 ha hc c a) (h a))
  have hm := ((scale_iff _ _).mp ⟨c, he⟩).1 0 1
  have hn : (↑(Real.exp 1) : ℂ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (Real.one_lt_exp_iff.mpr zero_lt_one).ne')
  simp [exampleFlow, Fin.sum_univ_two] at hm
  apply (pow_ne_zero 2 hn)
  rw [Complex.ofReal_exp, Complex.ofReal_one]
  linear_combination (-25 / 6 : ℂ) * hm

/-- The same failure persists for every sequence of normalizations. -/
theorem varying_failure :
    ¬ ∃ c : ℕ → ℂ, ∀ a, Tendsto (fun n => (step exampleFlow n ^ (n+1)) a a -
      c n * slices 1 (step exampleFlow n) (fun _ => 1) n a) atTop (𝓝 0) := by
  intro h
  obtain ⟨h0, ha, hc⟩ := example_evolution
  obtain ⟨c, he⟩ := (evolution_scale_iff _ h0 ha hc).mp h
  apply persistent_failure
  refine ⟨c, fun a => ?_⟩
  have ht := evolution_limit _ h0 ha hc c a
  rw [sub_eq_zero.mpr (he a)] at ht
  exact ht

/-- Without a time law the error need not converge. Even the one-state
kernel −1 gives alternating values −2 and 2 as n runs from zero. -/
theorem oscillation (n : ℕ) (a : S) :
    let K := Matrix.diagonal (fun _ : S => (-1 : ℂ))
    (K ^ (n+1)) a a - slices 1 K (fun _ => 1) n a = -2 * (-1 : ℂ) ^ n := by
  dsimp only
  rw [(diagonal_case _ n a).1, (diagonal_case _ n a).2, pow_succ]
  ring

def printed_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-33"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_197.printed"
  kind := .equation
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 946, lineEnd := 952,
              latexLabel := some "eq:Amplitude0" }
  assumptions := ["Ai:2024vfa#ASSUMP-22"]
  signedBy := { github := "philip-soerensen-physics", model := "GPT-6.3-Astra",
                reasoningEffort := .ultra }

def weighted_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-36"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_197.weighted"
  kind := .equation
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 964, lineEnd := 977,
              latexLabel := some "eq:Amplitudefinal" }
  assumptions := ["Ai:2024vfa#ASSUMP-21", "Ai:2024vfa#ASSUMP-22", "Ai:2024vfa#ASSUMP-23"]
  signedBy := { github := "philip-soerensen-physics", model := "GPT-6.3-Astra",
                reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_197
