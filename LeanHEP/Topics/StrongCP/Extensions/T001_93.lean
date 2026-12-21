import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_27
import LeanHEP.Topics.StrongCP.Extensions.T001_60
import LeanHEP.Topics.StrongCP.Extensions.T001_81
import LeanHEP.Topics.StrongCP.Audits.R001_42
import LeanHEP.Topics.StrongCP.Audits.ANOM_001_10
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Chernoff Bessel tail bound, `C = 0` counterexample, and exact Neumann scaling (T001-93)

This file treats the Bessel sums in ANOM-001-12. In `Ai:2020ptm`
(`arXiv:2001.07152v5`, `CPlimits.tex`), see lines 1999–2026 (`#EQ-16`),
2050–2079 (`#EQ-17`) and 2069–2070 (`#LIMIT-04`). The registry labels
`eq:approx0` and `eq:Ocluster_fixed_sector` appear at lines 2008 and 2072.
The fixed-argument asymptotic at line 2016 alone gives no uniform estimate
as the argument and order grow together. The theorem here supplies an upper bound.
A matching asymptotic for the logarithm of the tail lies outside its scope.

## Working-copy corrections

In `CPlimits.tex` replace lines 2020–2027 with the following estimate
for the unshifted tail. For an integer shift m one can reindex first,
using the new lower index M+m when it is nonnegative.

```latex
For $x=\kappa\Omega_1>0$, any integer $M\geq 0$ and $A=M/x$,
the exponential generating sum gives
\begin{align}
  \sum_{k=M}^{\infty} I_k(2x)
  &< \exp\!\left[x\left(\sqrt{A^2+4}
             - A\operatorname{arsinh}(A/2)\right)\right].
  \label{est:sum:Omega1}
\end{align}
```

Lines 2029–2045 and 2048–2069 use a split at |k| ≤ M. At line 2061 the
minus sign fails even at d = M = 1, k = −1. The uniform estimate comes
from |d − k| ≤ |d| + M. The leading coefficient sum can vanish, so
a relative estimate for each summand need not give a relative estimate
for their sum. For finitely many fixed shifts, replace lines 2029–2071
with the exact evaluation below. It uses the two Bessel expansions at
lines 1982–1995 and also avoids the separate scaling argument at line 2069.

```latex
Put $d=\Delta n$, $X=\kappa(\Omega_1+\Omega_2)>0$ and
$c=\exp(\mathrm{i}\bar\alpha)$. For a finite family of fixed
coefficients $B_r$ and integer shifts $m_r$, the Bessel addition
formula applied to the full inner sector sums gives
\begin{align}
 \langle{\cal O}_1\rangle_{\Delta n\,\Omega}
 &=\sum_r B_r c^{m_r}\frac{I_{d+m_r}(2X)}{I_d(2X)}.
 \label{eq:O1Omega:cutoff}
\end{align}
The denominator is positive. Along sequences with $X\to\infty$
and $|d|/X\to0$, every fixed-shift ratio tends to one.
Thus the local ratio tends to $\sum_r B_r c^{m_r}$, including
when this sum is zero. In the next display $\approx$ means that
the difference is $o(1)$ in this regime.
```

Using `LeanHEP.Topics.StrongCP.AnalyticInsertion.besselI` (from `T001_27.lean`),
`R001_42.besselI_add`, `SmallVolumeConverse.besselI_natCast_eq_tsum` (from `T001_60.lean`),
and `T001_81.besselI_succ_lt` (plus `ANOM_001_10.order_positive`,
`AnalyticInsertion.coeff_recurrence`, `AnalyticInsertion.all_corrections`,
`AnalyticInsertion.kernel_cont`, `SmallVolumeConverse.besselI_neg`,
`SmallVolumeConverse.besselI_natAbs`, and `R001_42.besselI_summable`), we prove in Lean 4:

1. **Generating function and Chernoff tail bound:** For all `x, s : ℝ`,
   `HasSum (fun k : ℤ => exp (s * k) * besselI k (2 * x)) (exp (2 * x * cosh s))`, giving
   for all `M : ℕ` and `x > 0` the rigorous bound
   `∑' k : ℕ, besselI (M + k) (2 * x) < exp (x * debyeRate (M / x))`,
   where `debyeRate A = √(A² + 4) - A arsinh (A / 2)`.
2. **Comparison with the printed rate `naiveRate A = A (1 - log A)`:**
   `naiveRate A < debyeRate A` strictly for every `A > 0`, and `debyeRate` has a unique
   positive root `Astar` satisfying `exp 1 < Astar`, `3 < Astar`, and `Astar < 3.05`
   by `debyeRate_root_bracket`. For every `A ∈ (exp 1, Astar)` we have
   `naiveRate A < 0 < debyeRate A`.
3. **Exact Neumann-addition evaluation & `C = 0` counterexample:**
   For any finite sum of operator terms `(B_r, m_r)` and `c : ℂ`,
   `localRatio s B m c d x1 x2 = ∑ r ∈ s, B_r c^(m_r) I_{d + m_r}(2(x1 + x2)) / I_d(2(x1 + x2))`
   for all real `x1, x2` and integer `d`. At `c = 0`, the weight `c^(m_r)` is one for
   `m_r = 0` and zero for every nonzero integer shift. If `I_d(2(x1 + x2)) ≠ 0`, the
   quotient at `c = 0` therefore equals the sum of the coefficients `B_r` with `m_r = 0`
   (`Audits.R001_93.localRatio_zero_base`). If the denominator vanishes, Lean's division
   convention gives a quotient of zero for every `c`.
   For `B = ![1, -1]`, `m = ![1, 0]`, `c = 1`, `d = 0`, we have `C = 0`, the real value
   `Q_real = I_1(2(x1 + x2)) / I_0(2(x1 + x2)) - 1` satisfies `-1 < Q_real < 0` for all
   `x1, x2 : ℝ` with `0 < x1 + x2`, and `4 * X * (I_1(2X) / I_0(2X) - 1) → -1` as `X → +∞`.
4. **Sharp linear scaling equivalence:**
   Two-sided elementary bounds on `I_{d+1}(x) / I_d(x)` and `I_{d+m}(x) / I_d(x)` valid for
   all `d, m : ℤ` and `x > 0`, yielding the exact equivalence for sequences `X_n > 0`, `d_n : ℤ`:
   `(∀ m : ℤ, I_{d_n + m}(2 X_n) / I_{d_n}(2 X_n) → 1) ↔ (X_n → ∞ ∧ |d_n| / X_n → 0)`,
   and consequently `localRatio s B m c (d_n) (x1_n) (x2_n) → ∑ r ∈ s, B_r c^(m_r)` for
   sequences with `X_n := x1_n + x2_n` satisfying `∀ n, 0 < X_n`, `X_n → +∞`, and
   `|d_n| / X_n → 0`. The equivalence quantifies over every fixed shift.
   Convergence of one finite combination alone need not imply these conditions.

Signed-By: @Jorge-Alda | model: gemini-4-helium | effort: xhigh
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_93

noncomputable section

open Real Filter Topology Set
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.SmallVolumeConverse
open LeanHEP.Topics.StrongCP.Audits.R001_42
open LeanHEP.Topics.StrongCP.Audits.ANOM_001_10
open LeanHEP.Topics.StrongCP.Extensions.T001_81

/-! ## Basic positivity and recurrence helpers -/

lemma besselI_pos_int (d : ℤ) {x : ℝ} (hx : 0 < x) : 0 < besselI d x := by
  rw [← besselI_natAbs d x]
  exact order_positive d.natAbs hx

lemma besselI_recurrence_int (d : ℤ) {x : ℝ} (hx : 0 < x) :
    besselI (d - 1) x - besselI (d + 1) x = 2 * (d : ℝ) / x * besselI d x := by
  have h := coeff_recurrence d x
  unfold besselI
  field_simp [hx.ne', pi_ne_zero]
  linarith

/-! ## Real generating function and Chernoff tail bound -/

/-- Inverse map from `ℤ × ℕ` to `ℕ × ℕ` sending `(k, j)` to a pair `(p, q)` with
`p - q = k` and `min p q = j`. -/
def pairOfIntNat (z : ℤ × ℕ) : ℕ × ℕ :=
  if 0 ≤ z.1 then (z.1.toNat + z.2, z.2) else (z.2, (-z.1).toNat + z.2)

def intNatOfPair (p : ℕ × ℕ) : ℤ × ℕ :=
  ((p.1 : ℤ) - (p.2 : ℤ), min p.1 p.2)

/-- Bijection between `ℕ × ℕ` and `ℤ × ℕ` grouping pairs `(p, q)` by `p - q = k`. -/
def pairEquivIntNat : ℕ × ℕ ≃ ℤ × ℕ where
  toFun := intNatOfPair
  invFun := pairOfIntNat
  left_inv p := by
    unfold pairOfIntNat intNatOfPair
    by_cases h : p.2 ≤ p.1
    · have hsub : 0 ≤ (p.1 : ℤ) - (p.2 : ℤ) := by omega
      simp only [hsub, ↓reduceIte, min_eq_right h]
      exact Prod.ext (by omega) rfl
    · have hsub : ¬ (0 ≤ (p.1 : ℤ) - (p.2 : ℤ)) := by omega
      simp only [hsub, ↓reduceIte, min_eq_left (by omega : p.1 ≤ p.2)]
      exact Prod.ext rfl (by omega)
  right_inv z := by
    unfold pairOfIntNat intNatOfPair
    by_cases h : 0 ≤ z.1
    · simp only [h, ↓reduceIte]
      exact Prod.ext (by omega) (by omega)
    · simp only [h, ↓reduceIte]
      exact Prod.ext (by omega) (by omega)

lemma hasSum_exp_bessel_fiber (x s : ℝ) (k : ℤ) :
    HasSum (fun j : ℕ =>
      (x * exp s) ^ (pairOfIntNat (k, j)).1 / ((pairOfIntNat (k, j)).1.factorial : ℝ) *
        ((x * exp (-s)) ^ (pairOfIntNat (k, j)).2 / ((pairOfIntNat (k, j)).2.factorial : ℝ)))
      (exp (s * (k : ℝ)) * besselI k (2 * x)) := by
  have hb : HasSum (fun j : ℕ =>
      ((2 * x) / 2) ^ (k.natAbs + j) / ((k.natAbs + j).factorial : ℝ) *
        (((2 * x) / 2) ^ j / (j.factorial : ℝ))) (besselI k (2 * x)) := by
    rw [← besselI_natAbs k (2 * x)]
    have heq := besselI_natCast_eq_tsum (2 * x) k.natAbs
    have hsum : Summable (fun j : ℕ =>
        ((2 * x) / 2) ^ (k.natAbs + j) / ((k.natAbs + j).factorial : ℝ) *
          (((2 * x) / 2) ^ j / (j.factorial : ℝ))) := by
      have hbound : Summable (fun j : ℕ =>
          (|x| ^ k.natAbs * exp |x|) * (|x| ^ j / (j.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial |x|).mul_left (|x| ^ k.natAbs * exp |x|)
      refine Summable.of_norm_bounded hbound fun j => ?_
      rw [show (2 * x) / 2 = x by ring, Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_pow, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (k.natAbs + j).factorial),
        abs_of_pos (by positivity : (0 : ℝ) < j.factorial)]
      have hfac : (j.factorial : ℝ) ≤ ((k.natAbs + j).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_add_left j k.natAbs)
      have hpow : |x| ^ j / ((k.natAbs + j).factorial : ℝ) ≤ |x| ^ j / (j.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      have hexp : |x| ^ j / (j.factorial : ℝ) ≤ exp |x| := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact (Real.summable_pow_div_factorial |x|).le_tsum j (fun r _ => by positivity)
      calc
        |x| ^ (k.natAbs + j) / ((k.natAbs + j).factorial : ℝ) * (|x| ^ j / (j.factorial : ℝ))
          = |x| ^ k.natAbs * (|x| ^ j / ((k.natAbs + j).factorial : ℝ)) *
              (|x| ^ j / (j.factorial : ℝ)) := by rw [pow_add]; ring
        _ ≤ |x| ^ k.natAbs * exp |x| * (|x| ^ j / (j.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow.trans hexp) (by positivity)) (by positivity)
    rw [heq]
    exact hsum.hasSum
  refine (hb.mul_left (exp (s * (k : ℝ)))).congr_fun fun j => ?_
  rw [show (2 * x) / 2 = x by ring]
  dsimp only [pairOfIntNat]
  split_ifs with hk
  · have hm : k.natAbs = k.toNat := by omega
    have hk_cast : (k : ℝ) = ((k.toNat : ℕ) : ℝ) := by exact_mod_cast (show k = k.toNat by omega)
    rw [hm, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, hk_cast]
    have hexp_eq2 : exp (↑(k.toNat + j) * s) * exp (↑j * (-s)) = exp (s * ↑k.toNat) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc
      x ^ (k.toNat + j) * exp (↑(k.toNat + j) * s) / ↑(k.toNat + j).factorial *
          (x ^ j * exp (↑j * -s) / ↑j.factorial)
        = (exp (↑(k.toNat + j) * s) * exp (↑j * (-s))) *
            (x ^ (k.toNat + j) / ↑(k.toNat + j).factorial * (x ^ j / ↑j.factorial)) := by ring
      _ = exp (s * ↑k.toNat) *
            (x ^ (k.toNat + j) / ↑(k.toNat + j).factorial * (x ^ j / ↑j.factorial)) := by
          rw [hexp_eq2]
  · have hm : k.natAbs = (-k).toNat := by omega
    have hk_cast : (k : ℝ) = -(((-k).toNat : ℕ) : ℝ) := by
      exact_mod_cast (show k = -((-k).toNat : ℤ) by omega)
    rw [hm, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, hk_cast]
    have hexp_eq2 : exp (↑j * s) * exp (↑((-k).toNat + j) * (-s)) = exp (s * -↑(-k).toNat) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc
      x ^ j * exp (↑j * s) / ↑j.factorial *
          (x ^ ((-k).toNat + j) * exp (↑((-k).toNat + j) * -s) / ↑((-k).toNat + j).factorial)
        = (exp (↑j * s) * exp (↑((-k).toNat + j) * (-s))) *
            (x ^ ((-k).toNat + j) / ↑((-k).toNat + j).factorial * (x ^ j / ↑j.factorial)) := by ring
      _ = exp (s * -↑(-k).toNat) *
            (x ^ ((-k).toNat + j) / ↑((-k).toNat + j).factorial * (x ^ j / ↑j.factorial)) := by
          rw [hexp_eq2]

/-- Product term for the bilateral Bessel generating function. -/
def besselProdTerm (x s : ℝ) (p : ℕ × ℕ) : ℝ :=
  (x * exp s) ^ p.1 / (p.1.factorial : ℝ) * ((x * exp (-s)) ^ p.2 / (p.2.factorial : ℝ))

lemma besselI_zero_pos (x : ℝ) : 0 < besselI 0 x := by
  unfold besselI coeff kernel
  apply div_pos _ pi_pos
  refine intervalIntegral.integral_pos pi_pos ?_ ?_ ?_
  · exact (kernel_cont 0 x).continuousOn
  · intro t _
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
    exact (exp_pos _).le
  · refine ⟨0, ⟨le_rfl, pi_pos.le⟩, ?_⟩
    simp [exp_pos]

lemma summable_prod_of_summable_norm {f g : ℕ → ℝ}
    (hf : Summable fun n => ‖f n‖) (hg : Summable fun m => ‖g m‖) :
    Summable fun p : ℕ × ℕ => ‖f p.1 * g p.2‖ := by
  refine summable_of_sum_le (fun _ => norm_nonneg _) (c := (∑' n, ‖f n‖) * (∑' m, ‖g m‖)) fun F => ?_
  calc
    ∑ p ∈ F, ‖f p.1 * g p.2‖
      ≤ ∑ p ∈ (F.image Prod.fst) ×ˢ (F.image Prod.snd), ‖f p.1 * g p.2‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    _ = ∑ n ∈ F.image Prod.fst, ∑ m ∈ F.image Prod.snd, ‖f n‖ * ‖g m‖ := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => norm_mul (f n) (g m)
    _ = (∑ n ∈ F.image Prod.fst, ‖f n‖) * (∑ m ∈ F.image Prod.snd, ‖g m‖) := by
        rw [Finset.sum_mul_sum]
    _ ≤ (∑' n, ‖f n‖) * (∑' m, ‖g m‖) :=
        mul_le_mul (hf.sum_le_tsum _ fun _ _ => norm_nonneg _)
          (hg.sum_le_tsum _ fun _ _ => norm_nonneg _)
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (tsum_nonneg fun _ => norm_nonneg _)

lemma tsum_pow_div_fact (y : ℝ) : ∑' n : ℕ, y ^ n / (n.factorial : ℝ) = exp y := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma hasSum_besselProdTerm (x s : ℝ) :
    HasSum (besselProdTerm x s) (exp (2 * x * Real.cosh s)) := by
  let a : ℕ → ℝ := fun n => (x * exp s) ^ n / (n.factorial : ℝ)
  let b : ℕ → ℝ := fun m => (x * exp (-s)) ^ m / (m.factorial : ℝ)
  have ha : Summable a := Real.summable_pow_div_factorial (x * exp s)
  have hb : Summable b := Real.summable_pow_div_factorial (x * exp (-s))
  have hf_norm : Summable fun p : ℕ × ℕ => ‖a p.1 * b p.2‖ :=
    summable_prod_of_summable_norm ha.norm hb.norm
  have hf_sum : Summable (besselProdTerm x s) := hf_norm.of_norm
  have h1 : ∑' n : ℕ, a n = exp (x * exp s) := tsum_pow_div_fact (x * exp s)
  have h2 : ∑' m : ℕ, b m = exp (x * exp (-s)) := tsum_pow_div_fact (x * exp (-s))
  have hmul : ∑' p : ℕ × ℕ, besselProdTerm x s p = exp (x * exp s) * exp (x * exp (-s)) := by
    calc
      ∑' p : ℕ × ℕ, besselProdTerm x s p
        = ∑' p : ℕ × ℕ, a p.1 * b p.2 := rfl
      _ = ∑' n : ℕ, ∑' m : ℕ, a n * b m := hf_sum.tsum_prod' fun n => hb.mul_left (a n)
      _ = ∑' n : ℕ, a n * (∑' m : ℕ, b m) := tsum_congr fun n => tsum_mul_left
      _ = (∑' n : ℕ, a n) * (∑' m : ℕ, b m) := tsum_mul_right
      _ = exp (x * exp s) * exp (x * exp (-s)) := by rw [h1, h2]
  have hexp : exp (x * exp s) * exp (x * exp (-s)) = exp (2 * x * Real.cosh s) := by
    rw [← Real.exp_add, Real.cosh_eq]
    congr 1; ring
  rw [← hexp, ← hmul]
  exact hf_sum.hasSum

lemma hasSum_fiber_of_summable_norm {g : ℤ × ℕ → ℝ} {b : ℤ → ℝ} {S : ℝ}
    (hg : HasSum g S) (hg_norm : Summable fun z => ‖g z‖)
    (hrow : ∀ k : ℤ, HasSum (fun j : ℕ => g (k, j)) (b k)) :
    HasSum b S := by
  have hrow_norm : ∀ k : ℤ, Summable (fun j : ℕ => ‖g (k, j)‖) :=
    fun k => hg_norm.comp_injective fun a c h => by simpa using h
  have hk_norm_le : ∀ F : Finset ℤ,
      ∑ k ∈ F, ∑' j : ℕ, ‖g (k, j)‖ ≤ ∑' z : ℤ × ℕ, ‖g z‖ := by
    intro F
    rw [← Summable.tsum_finsetSum (fun k _ => hrow_norm k)]
    refine Real.tsum_le_of_sum_le (fun j => Finset.sum_nonneg fun k _ => norm_nonneg _) fun G => ?_
    calc
      ∑ j ∈ G, ∑ k ∈ F, ‖g (k, j)‖
        = ∑ z ∈ F ×ˢ G, ‖g z‖ := by rw [Finset.sum_comm, Finset.sum_product]
      _ ≤ ∑' z : ℤ × ℕ, ‖g z‖ := hg_norm.sum_le_tsum (F ×ˢ G) fun _ _ => norm_nonneg _
  have hk_norm_sum : Summable (fun k : ℤ => ∑' j : ℕ, ‖g (k, j)‖) :=
    summable_of_sum_le (fun k => tsum_nonneg fun _ => norm_nonneg _) hk_norm_le
  have hb_sum : Summable b := by
    refine Summable.of_norm_bounded hk_norm_sum fun k => ?_
    rw [← (hrow k).tsum_eq]
    exact norm_tsum_le_tsum_norm (hrow_norm k)
  have htsum_eq : ∑' k : ℤ, b k = S := by
    rw [← hg.tsum_eq]
    calc
      ∑' k : ℤ, b k = ∑' k : ℤ, ∑' j : ℕ, g (k, j) := tsum_congr fun k => (hrow k).tsum_eq.symm
      _ = ∑' z : ℤ × ℕ, g z := (hg.summable.tsum_prod' fun k => (hrow k).summable).symm
  rw [← htsum_eq]
  exact hb_sum.hasSum

lemma pairEquivIntNat_symm_apply (z : ℤ × ℕ) : pairEquivIntNat.symm z = pairOfIntNat z := rfl

lemma hasSum_besselProdTerm_intNat (x s : ℝ) :
    HasSum (fun z : ℤ × ℕ => besselProdTerm x s (pairOfIntNat z))
      (exp (2 * x * Real.cosh s)) := by
  have h := (pairEquivIntNat.symm.hasSum_iff (f := besselProdTerm x s)).mpr
    (hasSum_besselProdTerm x s)
  exact h.congr_fun fun z => congrArg (besselProdTerm x s) (pairEquivIntNat_symm_apply z)

lemma summable_norm_besselProdTerm_intNat (x s : ℝ) :
    Summable (fun z : ℤ × ℕ => ‖besselProdTerm x s (pairOfIntNat z)‖) := by
  let a : ℕ → ℝ := fun n => (x * exp s) ^ n / (n.factorial : ℝ)
  let b : ℕ → ℝ := fun m => (x * exp (-s)) ^ m / (m.factorial : ℝ)
  have hf_norm : Summable (fun p : ℕ × ℕ => ‖besselProdTerm x s p‖) :=
    summable_prod_of_summable_norm (f := a) (g := b)
      (Real.summable_pow_div_factorial (x * exp s)).norm
      (Real.summable_pow_div_factorial (x * exp (-s))).norm
  have h := (pairEquivIntNat.symm.summable_iff (f := fun p => ‖besselProdTerm x s p‖)).mpr hf_norm
  exact h.congr fun z => congrArg (fun p => ‖besselProdTerm x s p‖) (pairEquivIntNat_symm_apply z)

lemma hasSum_bessel_fiber_term (x s : ℝ) (k : ℤ) :
    HasSum (fun j : ℕ => besselProdTerm x s (pairOfIntNat (k, j)))
      (exp (s * (k : ℝ)) * besselI k (2 * x)) := by
  unfold besselProdTerm
  exact hasSum_exp_bessel_fiber x s k

/-- Real bilateral generating function: `∑_{k ∈ ℤ} e^{sk} I_k(2x) = e^{2x cosh s}`. -/
theorem hasSum_bessel_genFun (x s : ℝ) :
    HasSum (fun k : ℤ => exp (s * (k : ℝ)) * besselI k (2 * x)) (exp (2 * x * Real.cosh s)) :=
  hasSum_fiber_of_summable_norm
    (hasSum_besselProdTerm_intNat x s)
    (summable_norm_besselProdTerm_intNat x s)
    (hasSum_bessel_fiber_term x s)

/-- Debye exponent in the Chernoff upper bound `ψ(A) = √(A² + 4) - A arsinh(A / 2)`. -/
def debyeRate (A : ℝ) : ℝ := √(A ^ 2 + 4) - A * Real.arsinh (A / 2)

/-- Naive large-order exponential rate `A (1 - log A)` from `Ai:2020ptm#EQ-16` (`est:sum:Omega1`). -/
def naiveRate (A : ℝ) : ℝ := A * (1 - Real.log A)

/-- Rigorous Chernoff upper bound valid for **all** `M : ℕ` and `x > 0`:
`∑_{k ≥ M} I_k(2x) < exp(x · debyeRate(M / x))`. -/
theorem bessel_chernoff_tail (M : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑' k : ℕ, besselI ((M + k : ℕ) : ℤ) (2 * x) < exp (x * debyeRate ((M : ℝ) / x)) := by
  set A : ℝ := (M : ℝ) / x
  set s : ℝ := Real.arsinh (A / 2)
  have hA_nn : 0 ≤ A := by positivity
  have hs_nn : 0 ≤ s := Real.arsinh_nonneg_iff.mpr (by positivity)
  have hgen := hasSum_bessel_genFun x s
  have hterm_pos : ∀ k : ℤ, 0 < exp (s * (k : ℝ)) * besselI k (2 * x) := fun k =>
    mul_pos (exp_pos _) (besselI_pos_int k (by linarith))
  have hinj : Function.Injective (fun k : ℕ => ((M + k : ℕ) : ℤ)) := fun a b h => by
    simp only [Nat.cast_add, add_right_inj, Nat.cast_inj] at h; exact h
  have htail_le : ∑' k : ℕ, exp (s * (((M + k : ℕ) : ℤ) : ℝ)) *
      besselI ((M + k : ℕ) : ℤ) (2 * x) +
      exp (s * ((-1 : ℤ) : ℝ)) * besselI (-1) (2 * x) ≤ exp (2 * x * Real.cosh s) := by
    have hfin : ∀ F : Finset ℕ,
        ∑ k ∈ F, exp (s * (((M + k : ℕ) : ℤ) : ℝ)) * besselI ((M + k : ℕ) : ℤ) (2 * x) ≤
          exp (2 * x * Real.cosh s) - exp (s * ((-1 : ℤ) : ℝ)) * besselI (-1) (2 * x) := by
      intro F
      let G : Finset ℤ := insert (-1) (F.image fun k : ℕ => ((M + k : ℕ) : ℤ))
      have hnotmem : (-1 : ℤ) ∉ F.image fun k : ℕ => ((M + k : ℕ) : ℤ) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro k _ hk; omega
      have hsumG : ∑ z ∈ G, exp (s * (z : ℝ)) * besselI z (2 * x) ≤ exp (2 * x * Real.cosh s) := by
        rw [← hgen.tsum_eq]
        exact hgen.summable.sum_le_tsum G (fun z _ => (hterm_pos z).le)
      rw [Finset.sum_insert hnotmem, Finset.sum_image (fun a _ b _ h => hinj h)] at hsumG
      linarith
    have hle := Real.tsum_le_of_sum_le (fun k => (hterm_pos _).le) hfin
    linarith
  have htail_lt : ∑' k : ℕ, exp (s * (((M + k : ℕ) : ℤ) : ℝ)) *
      besselI ((M + k : ℕ) : ℤ) (2 * x) < exp (2 * x * Real.cosh s) := by
    linarith [hterm_pos (-1), htail_le]
  have hmul_le : exp (s * (M : ℝ)) * ∑' k : ℕ, besselI ((M + k : ℕ) : ℤ) (2 * x) ≤
      ∑' k : ℕ, exp (s * (((M + k : ℕ) : ℤ) : ℝ)) * besselI ((M + k : ℕ) : ℤ) (2 * x) := by
    have hsub : Summable (fun k : ℕ =>
        exp (s * (((M + k : ℕ) : ℤ) : ℝ)) * besselI ((M + k : ℕ) : ℤ) (2 * x)) :=
      hgen.summable.comp_injective hinj
    have hpt : ∀ k : ℕ, exp (s * (M : ℝ)) * besselI ((M + k : ℕ) : ℤ) (2 * x) ≤
        exp (s * (((M + k : ℕ) : ℤ) : ℝ)) * besselI ((M + k : ℕ) : ℤ) (2 * x) := fun k =>
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by
          push_cast
          nlinarith [hs_nn, Nat.cast_nonneg (α := ℝ) k]))
        (besselI_pos_int _ (by linarith)).le
    have hsmall : Summable (fun k : ℕ => exp (s * (M : ℝ)) * besselI ((M + k : ℕ) : ℤ) (2 * x)) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg (exp_pos _).le (besselI_pos_int _ (by linarith)).le) hpt hsub
    rw [← tsum_mul_left]
    exact hsmall.tsum_le_tsum hpt hsub
  have hsqrt4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp_eq : 2 * x * Real.cosh s - s * (M : ℝ) = x * debyeRate A := by
    have hcosh : Real.cosh s = √(A ^ 2 + 4) / 2 := by
      dsimp [s]
      rw [Real.cosh_arsinh, show 1 + (A / 2) ^ 2 = (A ^ 2 + 4) / 4 by ring,
        Real.sqrt_div (by positivity), hsqrt4]
    rw [hcosh]
    dsimp [debyeRate, s, A]
    field_simp [hx.ne']
  have hlt : exp (s * (M : ℝ)) * ∑' k : ℕ, besselI ((M + k : ℕ) : ℤ) (2 * x) <
      exp (2 * x * Real.cosh s) := lt_of_le_of_lt hmul_le htail_lt
  have hdiv : ∑' k : ℕ, besselI ((M + k : ℕ) : ℤ) (2 * x) <
      exp (2 * x * Real.cosh s) / exp (s * (M : ℝ)) :=
    (lt_div_iff₀' (exp_pos _)).mpr hlt
  rwa [← Real.exp_sub, hexp_eq] at hdiv

/-- Strict inequality: `naiveRate A < debyeRate A` for every `A > 0`. -/
theorem debyeRate_gt_naiveRate {A : ℝ} (hA : 0 < A) : naiveRate A < debyeRate A := by
  have hsqrt4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set u : ℝ := (√(A ^ 2 + 4) - A) / (2 * A)
  have hsqrt_gt : A < √(A ^ 2 + 4) := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg A) (show A ^ 2 < A ^ 2 + 4 by linarith)
    rwa [Real.sqrt_sq hA.le] at h
  have hu : 0 < u := div_pos (by linarith) (by positivity)
  have harg : (A / 2 + √(1 + (A / 2) ^ 2)) / A = 1 + u := by
    have hsq : √(1 + (A / 2) ^ 2) = √(A ^ 2 + 4) / 2 := by
      rw [show 1 + (A / 2) ^ 2 = (A ^ 2 + 4) / 4 by ring, Real.sqrt_div (by positivity), hsqrt4]
    rw [hsq]
    dsimp [u]
    field_simp [hA.ne']
    ring
  have harsinh : Real.arsinh (A / 2) = Real.log A + Real.log (1 + u) := by
    rw [Real.arsinh, ← Real.log_mul hA.ne' (by linarith : 1 + u ≠ 0)]
    congr 1
    rw [← harg]
    field_simp [hA.ne']
  have hlog_lt : Real.log (1 + u) < u := by
    have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + u) (by linarith : 1 + u ≠ 1)
    linarith
  have hdiff : debyeRate A - naiveRate A = A * (2 * u - Real.log (1 + u)) := by
    unfold debyeRate naiveRate
    rw [harsinh]
    dsimp [u]
    field_simp [hA.ne']
    ring
  nlinarith [hdiff, hlog_lt, hu, hA]

/-- Strict decrease of `debyeRate` on `[0, ∞)`. -/
theorem debyeRate_strictAntiOn : StrictAntiOn debyeRate (Ici 0) := by
  have hd : ∀ A : ℝ, HasDerivAt debyeRate (-Real.arsinh (A / 2)) A := by
    intro A
    have hsqrt4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpos : 0 < A ^ 2 + 4 := by positivity
    have hsq : HasDerivAt (fun x : ℝ => √(x ^ 2 + 4)) (A / √(A ^ 2 + 4)) A := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2 + 4) (2 * A) A := by
        convert (hasDerivAt_pow 2 A).add_const 4 using 1; ring
      convert hp.sqrt hpos.ne' using 1; field_simp
    have hars : HasDerivAt (fun x : ℝ => Real.arsinh (x / 2)) (1 / √(A ^ 2 + 4)) A := by
      have hdiv : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) A := by
        simpa using (hasDerivAt_id A).div_const (2 : ℝ)
      have hp1 : HasDerivAt (fun x : ℝ => 1 + (x / 2) ^ 2) (A / 2) A := by
        have hq := (hdiv.pow 2).const_add 1
        convert hq using 1; ring
      have hsq1_pos : 0 < 1 + (A / 2) ^ 2 := by positivity
      have hsqrt_arg : HasDerivAt (fun x : ℝ => √(1 + (x / 2) ^ 2))
          ((A / 2) / (2 * √(1 + (A / 2) ^ 2))) A := hp1.sqrt hsq1_pos.ne'
      have harg_pos : 0 < A / 2 + √(1 + (A / 2) ^ 2) := by
        have h1 : |A / 2| < √(1 + (A / 2) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        linarith [neg_abs_le (A / 2)]
      have hlog := (hdiv.add hsqrt_arg).log harg_pos.ne'
      have hsq_eq : √(1 + (A / 2) ^ 2) = √(A ^ 2 + 4) / 2 := by
        rw [show 1 + (A / 2) ^ 2 = (A ^ 2 + 4) / 4 by ring, Real.sqrt_div (by positivity), hsqrt4]
      convert hlog using 1
      · funext x; rw [Real.arsinh]; simp only [Pi.add_apply]
      · simp only [Pi.add_apply]
        rw [hsq_eq]
        have hsA : √(A ^ 2 + 4) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have harg' : A / 2 + √(A ^ 2 + 4) / 2 ≠ 0 := by
          rw [← hsq_eq]; exact harg_pos.ne'
        field_simp [hsA, harg']
        rw [add_comm (√(A ^ 2 + 4)) A, div_self (by linarith)]
    have hsub := hsq.sub ((hasDerivAt_id A).mul hars)
    convert hsub using 1
    · funext x; unfold debyeRate; simp
    · simp only [id_eq]; field_simp [(Real.sqrt_pos.mpr hpos).ne']; ring
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun A _ => (hd A).continuousAt.continuousWithinAt) fun A hA => ?_
  rw [interior_Ici, mem_Ioi] at hA
  rw [(hd A).deriv]
  exact neg_neg_of_pos (Real.arsinh_pos_iff.mpr (by linarith))

/-- The positive zero of `debyeRate` is unique. The separate theorem
`debyeRate_root_bracket` places it strictly between 3 and 3.05 and above exp 1. -/
theorem debyeRate_existsUnique_zero :
    ∃! A : ℝ, 0 < A ∧ debyeRate A = 0 := by
  have hcont : Continuous debyeRate := by
    unfold debyeRate
    have h1 : Continuous (fun A : ℝ => √(A ^ 2 + 4)) := by fun_prop
    have h2 : Continuous (fun A : ℝ => Real.arsinh (A / 2)) :=
      Real.continuous_arsinh.comp (continuous_id.div_const 2)
    exact h1.sub (continuous_id.mul h2)
  have h0 : 0 < debyeRate 0 := by simp [debyeRate]
  have h4 : debyeRate 4 < 0 := by
    unfold debyeRate
    rw [Real.arsinh]
    have hsq : √((4 : ℝ) ^ 2 + 4) = 2 * √5 := by
      rw [show (4 : ℝ) ^ 2 + 4 = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have harg : (4 : ℝ) / 2 + √(1 + ((4 : ℝ) / 2) ^ 2) = 2 + √5 := by
      norm_num
    rw [hsq, harg]
    have hlog_ge : √5 / 2 < Real.log (2 + √5) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have hsqrt5_lt : √(5 : ℝ) < 2.24 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hsqrt5_gt : (2.23 : ℝ) < √(5 : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hexp12 : exp (1.2 : ℝ) < 4 := by
        have h1 : exp (1 : ℝ) < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : exp (0.2 : ℝ) < 1.25 := by
          have hb := Real.exp_bound (x := (0.2 : ℝ)) (n := 4) (by norm_num) (by norm_num)
          norm_num [Finset.sum_range_succ, Nat.factorial] at hb
          linarith [(abs_le.mp hb).2]
        calc
          exp (1.2 : ℝ) = exp 1 * exp (0.2 : ℝ) := by rw [← Real.exp_add]; norm_num
          _ < 2.72 * 1.25 := by nlinarith [exp_pos (1 : ℝ), exp_pos (0.2 : ℝ)]
          _ = 3.4 := by norm_num
          _ < 4 := by norm_num
      have hle : exp (√(5 : ℝ) / 2) ≤ exp (1.2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      linarith
    linarith
  obtain ⟨A, hA, hAeq⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 4)
    hcont.continuousOn (show (0 : ℝ) ∈ Ioo (debyeRate 4) (debyeRate 0) from ⟨h4, h0⟩)
  exact ⟨A, ⟨hA.1, hAeq⟩, fun y hy =>
    debyeRate_strictAntiOn.injOn hy.1.le hA.1.le (hy.2.trans hAeq.symm)⟩

/-- For every `A ∈ (exp 1, Astar)`, the printed rate `naiveRate A` is strictly negative while the
Debye exponent `debyeRate A` in the upper bound is strictly positive. -/
theorem naiveRate_neg_debyeRate_pos {Astar A : ℝ}
    (hstar : 0 < Astar ∧ debyeRate Astar = 0)
    (hlo : Real.exp 1 < A) (hhi : A < Astar) :
    naiveRate A < 0 ∧ 0 < debyeRate A := by
  constructor
  · unfold naiveRate
    have hlog : 1 < Real.log A := by
      have := Real.log_lt_log (exp_pos 1) hlo
      rwa [Real.log_exp] at this
    exact mul_neg_of_pos_of_neg (lt_trans (exp_pos 1) hlo) (by linarith)
  · rw [← hstar.2]
    exact debyeRate_strictAntiOn (le_trans (exp_pos 1).le hlo.le) hstar.1.le hhi

/-- Quantitative bracket for the root of `debyeRate`: `exp 1 < Astar`, `3 < Astar`, `Astar < 3.05`. -/
theorem debyeRate_root_bracket {Astar : ℝ} (hpos : 0 < Astar) (hzero : debyeRate Astar = 0) :
    Real.exp 1 < Astar ∧ 3 < Astar ∧ Astar < 3.05 := by
  have he : Real.exp 1 < Astar := by
    by_contra hle
    push Not at hle
    have h1 := debyeRate_strictAntiOn.antitoneOn hpos.le (exp_pos 1).le hle
    have h2 : 0 < debyeRate (Real.exp 1) := by
      have := debyeRate_gt_naiveRate (exp_pos 1)
      simpa [naiveRate, Real.log_exp] using this
    linarith
  have hsqrt4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3_pos : 0 < debyeRate 3 := by
    unfold debyeRate
    rw [Real.arsinh]
    have hsq : √(1 + ((3 : ℝ) / 2) ^ 2) = √(13 : ℝ) / 2 := by
      rw [show 1 + ((3 : ℝ) / 2) ^ 2 = (13 : ℝ) / 4 by norm_num, Real.sqrt_div (by norm_num), hsqrt4]
    rw [show (3 : ℝ) ^ 2 + 4 = 13 by norm_num, hsq]
    have hlt : Real.log (3 / 2 + √(13 : ℝ) / 2) < √(13 : ℝ) / 3 := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      have h13_gt : (3.605 : ℝ) < √(13 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have h13_lt : √(13 : ℝ) < (3.606 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hge := Real.sum_le_exp_of_nonneg (x := (1.2016 : ℝ)) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at hge
      have hmono : exp (1.2016 : ℝ) ≤ exp (√(13 : ℝ) / 3) := Real.exp_le_exp.mpr (by linarith)
      linarith
    linarith
  have h305_neg : debyeRate 3.05 < 0 := by
    unfold debyeRate
    rw [Real.arsinh]
    have hsq1 : (3.05 : ℝ) = (305 : ℝ) / 100 := by norm_num
    rw [hsq1]
    have hsq : √(1 + ((305 : ℝ) / 100 / 2) ^ 2) = √((133025 : ℝ) / 10000) / 2 := by
      rw [show 1 + ((305 : ℝ) / 100 / 2) ^ 2 = ((133025 : ℝ) / 10000) / 4 by norm_num,
        Real.sqrt_div (by norm_num), hsqrt4]
    rw [show ((305 : ℝ) / 100) ^ 2 + 4 = (133025 : ℝ) / 10000 by norm_num, hsq]
    have hgt : √((133025 : ℝ) / 10000) / ((305 : ℝ) / 100) <
        Real.log ((305 : ℝ) / 100 / 2 + √((133025 : ℝ) / 10000) / 2) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have h13_gt : (3647 : ℝ) / 1000 < √((133025 : ℝ) / 10000) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have h13_lt : √((133025 : ℝ) / 10000) < (3648 : ℝ) / 1000 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h1 : exp (1 : ℝ) < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : exp ((1961 : ℝ) / 10000) < 1.22 := by
        have hb := Real.exp_bound (x := (1961 : ℝ) / 10000) (n := 5) (by norm_num) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb
        linarith [(abs_le.mp hb).2]
      have hexp_lt : exp ((11961 : ℝ) / 10000) < 3.32 := by
        calc
          exp ((11961 : ℝ) / 10000) = exp 1 * exp ((1961 : ℝ) / 10000) := by
            rw [← Real.exp_add]; norm_num
          _ < 2.7183 * 1.22 := by nlinarith [exp_pos (1 : ℝ), exp_pos ((1961 : ℝ) / 10000)]
          _ < 3.32 := by norm_num
      have hmono : exp (√((133025 : ℝ) / 10000) / ((305 : ℝ) / 100)) ≤ exp ((11961 : ℝ) / 10000) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hmul := mul_lt_mul_of_pos_left hgt (by norm_num : (0 : ℝ) < (305 : ℝ) / 100)
    have hcancel : (305 : ℝ) / 100 * (√((133025 : ℝ) / 10000) / ((305 : ℝ) / 100)) =
        √((133025 : ℝ) / 10000) := by field_simp
    linarith
  have hgt3 : 3 < Astar := by
    by_contra hle; push Not at hle
    have := debyeRate_strictAntiOn.antitoneOn hpos.le (by norm_num : (0 : ℝ) ≤ 3) hle
    linarith
  have hlt305 : Astar < 3.05 := by
    by_contra hge; push Not at hge
    have := debyeRate_strictAntiOn.antitoneOn (by norm_num : (0 : ℝ) ≤ 3.05) hpos.le hge
    linarith
  exact ⟨he, hgt3, hlt305⟩

/-! ## Exact Neumann-addition evaluation and `C = 0` counterexample -/

/-- Exact fixed-sector local expectation ratio `Q(d; x1, x2)` across a finite set of operator
terms `(B_r, m_r)` with any complex base c. This definition uses totalized division. -/
def localRatio {ι : Type*} (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) (c : ℂ)
    (d : ℤ) (x1 x2 : ℝ) : ℂ :=
  (∑' k : ℤ, ∑ r ∈ s, B r * c ^ m r * (besselI (d - k) (2 * x2) : ℂ) *
      (besselI (k + m r) (2 * x1) : ℂ)) /
    (∑' k : ℤ, (besselI (d - k) (2 * x2) : ℂ) * (besselI k (2 * x1) : ℂ))

lemma tsum_bessel_conv (d m : ℤ) (x1 x2 : ℝ) :
    ∑' k : ℤ, (besselI (d - k) (2 * x2) : ℂ) * (besselI (k + m) (2 * x1) : ℂ) =
      (besselI (d + m) (2 * (x1 + x2)) : ℂ) := by
  have hreal : ∑' k : ℤ, besselI (d - k) (2 * x2) * besselI (k + m) (2 * x1) =
      besselI (d + m) (2 * (x1 + x2)) := by
    have hshift := (Equiv.addRight m).tsum_eq
      (fun j : ℤ => besselI j (2 * x1) * besselI (d + m - j) (2 * x2))
    rw [besselI_add (2 * x1) (2 * x2) (d + m)] at hshift
    rw [show 2 * (x1 + x2) = 2 * x1 + 2 * x2 by ring, ← hshift]
    refine tsum_congr fun k => ?_
    change besselI (d - k) (2 * x2) * besselI (k + m) (2 * x1) =
      besselI (k + m) (2 * x1) * besselI (d + m - (k + m)) (2 * x2)
    rw [show d + m - (k + m) = d - k by omega, mul_comm]
  rw [← hreal, Complex.ofReal_tsum]
  refine tsum_congr fun k => by push_cast; rfl

lemma summable_bessel_conv_complex (d m : ℤ) (x1 x2 : ℝ) :
    Summable (fun k : ℤ => (besselI (d - k) (2 * x2) : ℂ) * (besselI (k + m) (2 * x1) : ℂ)) := by
  have h1 : Summable (fun k : ℤ => ‖besselI (k + m) (2 * x1)‖) :=
    (besselI_summable (2 * x1)).comp_injective fun a b h => by omega
  have h2 : Summable (fun k : ℤ => ‖besselI (d - k) (2 * x2)‖) :=
    (besselI_summable (2 * x2)).comp_injective fun a b h => by omega
  let B : ℝ := ∑' k : ℤ, ‖besselI (d - k) (2 * x2)‖
  have hB : ∀ k : ℤ, ‖besselI (d - k) (2 * x2)‖ ≤ B := fun k =>
    h2.le_tsum k fun _ _ => norm_nonneg _
  refine Summable.of_norm_bounded (h1.mul_left B) fun k => ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _)

/-- The Neumann addition formula reduces `localRatio` to a finite sum that depends on
`x1` and `x2` only through `x1 + x2`. At `c = 0`, the zero-shift terms each contribute
`B r` when the denominator is nonzero, since `0 ^ (0 : ℤ) = 1`. Every nonzero shift
contributes zero, including negative shifts under Lean's convention `0⁻¹ = 0`.
If the Bessel denominator vanishes, both sides equal zero for every `c`. -/
theorem localRatio_eq_neumann {ι : Type*} (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) (c : ℂ)
    (d : ℤ) (x1 x2 : ℝ) :
    localRatio s B m c d x1 x2 =
      ∑ r ∈ s, B r * c ^ m r *
        ((besselI (d + m r) (2 * (x1 + x2)) / besselI d (2 * (x1 + x2)) : ℝ) : ℂ) := by
  unfold localRatio
  have hnum : (∑' k : ℤ, ∑ r ∈ s, B r * c ^ m r * (besselI (d - k) (2 * x2) : ℂ) *
      (besselI (k + m r) (2 * x1) : ℂ)) =
      ∑ r ∈ s, B r * c ^ m r * (besselI (d + m r) (2 * (x1 + x2)) : ℂ) := by
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [show (fun k : ℤ => B r * c ^ m r * (besselI (d - k) (2 * x2) : ℂ) *
          (besselI (k + m r) (2 * x1) : ℂ)) =
          fun k : ℤ => (B r * c ^ m r) * ((besselI (d - k) (2 * x2) : ℂ) *
            (besselI (k + m r) (2 * x1) : ℂ)) by funext k; ring,
        tsum_mul_left, tsum_bessel_conv]
    · intro r _
      have hs := (summable_bessel_conv_complex d (m r) x1 x2).mul_left (B r * c ^ m r)
      simpa [mul_assoc] using hs
  have hden : (∑' k : ℤ, (besselI (d - k) (2 * x2) : ℂ) * (besselI k (2 * x1) : ℂ)) =
      (besselI d (2 * (x1 + x2)) : ℂ) := by
    simpa using tsum_bessel_conv d 0 x1 x2
  rw [hnum, hden, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  ring

/-- Counterexample with `C = ∑ r, B_r c^{m_r} = 0` (`B = ![1, -1]`, `m = ![1, 0]`, `c = 1`, `d = 0`):
the exact ratio equals the complex cast of `I_1(2(x1+x2)) / I_0(2(x1+x2)) - 1` for all
`x1, x2 : ℝ`, that real value lies strictly in `(-1, 0)` for all `x1, x2 : ℝ` with
`0 < x1 + x2`, and `4 * X * (I_1(2X) / I_0(2X) - 1) → -1` as `X → +∞` (i.e.,
`Q ~ -1 / (4(x1 + x2))` as `x1 + x2 → +∞`, hence algebraic rather than exponential decay). -/
theorem c_zero_counterexample :
    let s : Finset (Fin 2) := Finset.univ
    let B : Fin 2 → ℂ := ![1, -1]
    let m : Fin 2 → ℤ := ![1, 0]
    (∑ r ∈ s, B r * (1 : ℂ) ^ m r = 0) ∧
    (∀ x1 x2 : ℝ,
      localRatio s B m 1 0 x1 x2 =
        ((besselI 1 (2 * (x1 + x2)) / besselI 0 (2 * (x1 + x2)) - 1 : ℝ) : ℂ)) ∧
    (∀ x1 x2 : ℝ, 0 < x1 + x2 →
      -1 < besselI 1 (2 * (x1 + x2)) / besselI 0 (2 * (x1 + x2)) - 1 ∧
        besselI 1 (2 * (x1 + x2)) / besselI 0 (2 * (x1 + x2)) - 1 < 0) ∧
    Tendsto (fun X : ℝ => 4 * X * (besselI 1 (2 * X) / besselI 0 (2 * X) - 1)) atTop (𝓝 (-1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · intro x1 x2
    rw [localRatio_eq_neumann]
    have h0ne : (besselI 0 (2 * (x1 + x2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (besselI_zero_pos _).ne'
    simp [Fin.sum_univ_two]
    field_simp [h0ne]
    ring
  · intro x1 x2 hX
    have h2X : 0 < 2 * (x1 + x2) := by linarith
    have h0 : 0 < besselI 0 (2 * (x1 + x2)) := besselI_pos_int 0 h2X
    have h1 : 0 < besselI 1 (2 * (x1 + x2)) := besselI_pos_int 1 h2X
    have hlt : besselI 1 (2 * (x1 + x2)) < besselI 0 (2 * (x1 + x2)) := by
      simpa using besselI_succ_lt 0 h2X
    exact ⟨by linarith [div_pos h1 h0], by linarith [(div_lt_one h0).mpr hlt]⟩
  · have hc := all_corrections 1
    unfold correction at hc
    have hcomp := (hc.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul 2
    refine (hcomp.congr fun X => ?_).trans (by norm_num)
    simp only [Function.comp_apply, id_eq, besselI, div_div_div_cancel_right₀ pi_ne_zero]
    ring

/-! ## Elementary two-sided ratio bounds and sharp linear scaling theorem -/

/-- Unified two-sided bound on `I_{d+1}(x) / I_d(x)` valid for all `d ∈ ℤ` and `x > 0`. -/
theorem besselI_succ_div_bounds (d : ℤ) {x : ℝ} (hx : 0 < x) :
    x / (x + 2 * max ((d : ℝ) + 1) 0) < besselI (d + 1) x / besselI d x ∧
    besselI (d + 1) x / besselI d x < 1 + 2 * max (-(d : ℝ)) 0 / x := by
  by_cases hd : 0 ≤ d
  · set k : ℕ := d.toNat
    have hdk : d = (k : ℤ) := by omega
    rw [hdk]
    have hmax1 : max (((k : ℤ) : ℝ) + 1) 0 = (k : ℝ) + 1 := by
      have hnn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      simpa using max_eq_left hnn
    have hmax2 : max (-((k : ℤ) : ℝ)) 0 = 0 := by
      have hnp : -(k : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      simp [hnp]
    rw [hmax1, hmax2]
    have hIk : 0 < besselI (k : ℤ) x := besselI_pos_int _ hx
    have hIk1 : 0 < besselI ((k + 1 : ℕ) : ℤ) x := besselI_pos_int _ hx
    have hIk2 : 0 < besselI ((k + 2 : ℕ) : ℤ) x := besselI_pos_int _ hx
    have hlt1 : besselI ((k + 1 : ℕ) : ℤ) x < besselI (k : ℤ) x := besselI_succ_lt k hx
    have hlt2 : besselI ((k + 2 : ℕ) : ℤ) x < besselI ((k + 1 : ℕ) : ℤ) x := besselI_succ_lt (k + 1) hx
    have hrec := besselI_recurrence_int ((k + 1 : ℕ) : ℤ) hx
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
      show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega] at hrec
    have hbound : besselI (k : ℤ) x < (1 + 2 * ((k : ℝ) + 1) / x) * besselI ((k + 1 : ℕ) : ℤ) x := by
      have hlt2' : besselI ((k : ℤ) + 2) x < besselI ((k : ℤ) + 1) x := by simpa [Nat.cast_add] using hlt2
      have hrec' : besselI (k : ℤ) x - besselI ((k : ℤ) + 2) x =
          2 * ((k : ℝ) + 1) / x * besselI ((k : ℤ) + 1) x := by
        simpa [Nat.cast_add] using hrec
      have : besselI ((k + 1 : ℕ) : ℤ) x = besselI ((k : ℤ) + 1) x := by congr 1
      rw [this]; linarith
    constructor
    · rw [div_lt_div_iff₀ (by positivity) hIk]
      have heq : x * besselI (k : ℤ) x < (x + 2 * ((k : ℝ) + 1)) * besselI ((k + 1 : ℕ) : ℤ) x := by
        have := mul_lt_mul_of_pos_left hbound hx
        have hrew : x * ((1 + 2 * ((k : ℝ) + 1) / x) * besselI ((k + 1 : ℕ) : ℤ) x) =
            (x + 2 * ((k : ℝ) + 1)) * besselI ((k + 1 : ℕ) : ℤ) x := by
          field_simp [hx.ne']
        linarith
      have hmul : (x + 2 * ((k : ℝ) + 1)) * besselI ((k + 1 : ℕ) : ℤ) x =
          besselI ((k : ℤ) + 1) x * (x + 2 * ((k : ℝ) + 1)) := by
        rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]; ring
      linarith
    · simpa [Nat.cast_add] using (div_lt_one hIk).mpr hlt1
  · set k : ℕ := (-d - 1).toNat
    have hdk : d = -((k + 1 : ℕ) : ℤ) := by omega
    have hdk1 : d + 1 = -(k : ℤ) := by omega
    rw [hdk1, hdk, besselI_neg, besselI_neg]
    push_cast
    have hmax1 : max (-((k : ℝ) + 1) + 1) 0 = 0 :=
      max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hmax2 : max (-(-((k : ℝ) + 1))) 0 = (k : ℝ) + 1 := by
      rw [neg_neg]; exact max_eq_left (by positivity)
    rw [hmax1, hmax2]
    have hIk : 0 < besselI (k : ℤ) x := besselI_pos_int _ hx
    have hIk1 : 0 < besselI ((k + 1 : ℕ) : ℤ) x := besselI_pos_int _ hx
    have hIk2 : 0 < besselI ((k + 2 : ℕ) : ℤ) x := besselI_pos_int _ hx
    have hlt1 : besselI ((k + 1 : ℕ) : ℤ) x < besselI (k : ℤ) x := besselI_succ_lt k hx
    have hlt2 : besselI ((k + 2 : ℕ) : ℤ) x < besselI ((k + 1 : ℕ) : ℤ) x := besselI_succ_lt (k + 1) hx
    have hrec := besselI_recurrence_int ((k + 1 : ℕ) : ℤ) hx
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
      show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega] at hrec
    have hbound : besselI (k : ℤ) x < (1 + 2 * ((k : ℝ) + 1) / x) * besselI ((k + 1 : ℕ) : ℤ) x := by
      have hlt2' : besselI ((k : ℤ) + 2) x < besselI ((k : ℤ) + 1) x := by simpa [Nat.cast_add] using hlt2
      have hrec' : besselI (k : ℤ) x - besselI ((k : ℤ) + 2) x =
          2 * ((k : ℝ) + 1) / x * besselI ((k : ℤ) + 1) x := by
        simpa [Nat.cast_add] using hrec
      have : besselI ((k + 1 : ℕ) : ℤ) x = besselI ((k : ℤ) + 1) x := by congr 1
      rw [this]; linarith
    constructor
    · rw [mul_zero, add_zero, div_self hx.ne']
      exact (one_lt_div hIk1).mpr hlt1
    · exact (div_lt_iff₀ hIk1).mpr hbound

/-- Telescoping bound valid for **all** `d, m : ℤ` and `x > 0`. -/
theorem besselI_shift_div_bounds (d m : ℤ) {x : ℝ} (hx : 0 < x) :
    ((1 + 2 * (((|d| + |m| : ℤ) : ℝ) / x)) ^ m.natAbs)⁻¹ ≤ besselI (d + m) x / besselI d x ∧
    besselI (d + m) x / besselI d x ≤ (1 + 2 * (((|d| + |m| : ℤ) : ℝ) / x)) ^ m.natAbs := by
  have hstep : ∀ (j : ℤ),
      (1 + 2 * (((|j| + 1 : ℤ) : ℝ) / x))⁻¹ ≤ besselI (j + 1) x / besselI j x ∧
      besselI (j + 1) x / besselI j x ≤ 1 + 2 * (((|j| + 1 : ℤ) : ℝ) / x) := by
    intro j
    obtain ⟨hlo, hhi⟩ := besselI_succ_div_bounds j hx
    have h1 : max ((j : ℝ) + 1) 0 ≤ ((|j| + 1 : ℤ) : ℝ) := by
      push_cast
      exact max_le (by linarith [le_abs_self (j : ℝ)]) (by positivity)
    have h2 : max (-(j : ℝ)) 0 ≤ ((|j| + 1 : ℤ) : ℝ) := by
      push_cast
      exact max_le (by linarith [neg_le_abs (j : ℝ)]) (by positivity)
    constructor
    · have hinv : (1 + 2 * (((|j| + 1 : ℤ) : ℝ) / x))⁻¹ =
          x / (x + 2 * ((|j| + 1 : ℤ) : ℝ)) := by
        field_simp [hx.ne']
      rw [hinv]
      exact (div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)).trans hlo.le
    · refine hhi.le.trans ?_
      have : 2 * max (-(j : ℝ)) 0 / x ≤ 2 * (((|j| + 1 : ℤ) : ℝ) / x) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hx.le) (by norm_num)
      linarith
  have hnat : ∀ (n : ℕ) (a : ℤ),
      ((1 + 2 * (((|a| + (n : ℤ) : ℤ) : ℝ) / x)) ^ n)⁻¹ ≤ besselI (a + n) x / besselI a x ∧
      besselI (a + n) x / besselI a x ≤ (1 + 2 * (((|a| + (n : ℤ) : ℤ) : ℝ) / x)) ^ n := by
    intro n
    induction n with
    | zero => intro a; simp [div_self (besselI_pos_int a hx).ne']
    | succ n ih =>
      intro a
      obtain ⟨hlo0, hhi0⟩ := ih a
      obtain ⟨hlo1, hhi1⟩ := hstep (a + n)
      have hfactor : |a + (n : ℤ)| + 1 ≤ |a| + ((n + 1 : ℕ) : ℤ) := by
        have := abs_add_le a (n : ℤ)
        rw [abs_of_nonneg (Int.natCast_nonneg n)] at this
        omega
      set B : ℝ := 1 + 2 * (((|a| + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) / x)
      set B0 : ℝ := 1 + 2 * (((|a| + (n : ℤ) : ℤ) : ℝ) / x)
      set B1 : ℝ := 1 + 2 * (((|a + (n : ℤ)| + 1 : ℤ) : ℝ) / x)
      have hB_pos : 0 < B := by positivity
      have hB0_pos : 0 < B0 := by positivity
      have hB1_pos : 0 < B1 := by positivity
      have hB0_le : B0 ≤ B := by
        dsimp [B0, B]
        have hle : (((|a| + (n : ℤ) : ℤ) : ℝ)) ≤ ((|a| + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast (show |a| + (n : ℤ) ≤ |a| + ((n + 1 : ℕ) : ℤ) by omega)
        have hdiv := div_le_div_of_nonneg_right hle hx.le
        push_cast at hdiv ⊢
        linarith
      have hB1_le : B1 ≤ B := by
        dsimp [B1, B]
        have hle : (((|a + (n : ℤ)| + 1 : ℤ) : ℝ)) ≤ ((|a| + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hfactor
        have hdiv := div_le_div_of_nonneg_right hle hx.le
        push_cast at hdiv ⊢
        linarith
      have hsplit : besselI (a + ((n + 1 : ℕ) : ℤ)) x / besselI a x =
          (besselI (a + (n : ℤ) + 1) x / besselI (a + (n : ℤ)) x) *
            (besselI (a + (n : ℤ)) x / besselI a x) := by
        rw [show a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 by omega]
        field_simp [(besselI_pos_int (a + (n : ℤ)) hx).ne', (besselI_pos_int a hx).ne']
      rw [hsplit, pow_succ', mul_inv]
      have hinv0_nn : 0 ≤ (B0 ^ n)⁻¹ := inv_nonneg.mpr (pow_pos hB0_pos n).le
      have hinv1_nn : 0 ≤ B1⁻¹ := inv_nonneg.mpr hB1_pos.le
      constructor
      · exact mul_le_mul ((inv_anti₀ hB1_pos hB1_le).trans hlo1)
          ((inv_anti₀ (pow_pos hB0_pos n) (pow_le_pow_left₀ hB0_pos.le hB0_le n)).trans hlo0)
          (inv_nonneg.mpr (pow_pos hB_pos n).le)
          (div_pos (besselI_pos_int _ hx) (besselI_pos_int _ hx)).le
      · exact mul_le_mul (hhi1.trans hB1_le)
          (hhi0.trans (pow_le_pow_left₀ hB0_pos.le hB0_le n))
          (div_pos (besselI_pos_int _ hx) (besselI_pos_int _ hx)).le hB_pos.le
  by_cases hm : 0 ≤ m
  · have h := hnat m.natAbs d
    have h_eq1 : d + (m.natAbs : ℤ) = d + m := by omega
    have h_eq2 : (m.natAbs : ℤ) = |m| := (Int.abs_eq_natAbs m).symm
    have h_eq3 : |d| + (m.natAbs : ℤ) = |d| + |m| := by rw [h_eq2]
    rw [h_eq1, h_eq3] at h
    exact h
  · have hsym : besselI (d + m) x / besselI d x = besselI (-d + (-m)) x / besselI (-d) x := by
      rw [show -d + (-m) = -(d + m) by omega, besselI_neg, besselI_neg]
    rw [hsym]
    have h2 := hnat (-m).natAbs (-d)
    have h_eq1 : -d + ((-m).natAbs : ℤ) = -d + (-m) := by omega
    have h_eq2 : ((-m).natAbs : ℤ) = |m| := by
      rw [abs_of_neg (by omega)]; omega
    have h_eq3 : |-d| + ((-m).natAbs : ℤ) = |d| + |m| := by rw [abs_neg, h_eq2]
    have h_eq4 : (-m).natAbs = m.natAbs := Int.natAbs_neg m
    rw [h_eq1, h_eq3, h_eq4] at h2
    exact h2

/-- **Exact linear scaling theorem:** for any sequences `X_n > 0` and `d_n ∈ ℤ`,
`I_{d_n + m}(2 X_n) / I_{d_n}(2 X_n) → 1` for every fixed `m ∈ ℤ` **if and only if**
`X_n → +∞` and `|d_n| / X_n → 0` (no `X_n ≫ d_n²` condition is needed). -/
theorem linear_scaling_iff {X : ℕ → ℝ} {d : ℕ → ℤ} (hX : ∀ n, 0 < X n) :
    (∀ m : ℤ, Tendsto (fun n => besselI (d n + m) (2 * X n) / besselI (d n) (2 * X n))
      atTop (𝓝 1)) ↔
    (Tendsto X atTop atTop ∧ Tendsto (fun n => (|d n| : ℝ) / X n) atTop (𝓝 0)) := by
  constructor
  · intro hall
    have hrec_lim : Tendsto (fun n => (d n : ℝ) / X n) atTop (𝓝 0) := by
      have hsub := (hall (-1)).sub (hall 1)
      rw [sub_self] at hsub
      refine hsub.congr fun n => ?_
      have h := besselI_recurrence_int (d n) (by linarith [hX n] : 0 < 2 * X n)
      have hne := (besselI_pos_int (d n) (by linarith [hX n] : 0 < 2 * X n)).ne'
      rw [show d n + (-1 : ℤ) = d n - 1 by omega, ← sub_div, h]
      field_simp [hne, (hX n).ne']
    have habs_lim : Tendsto (fun n => (|d n| : ℝ) / X n) atTop (𝓝 0) := by
      have := hrec_lim.abs
      rw [abs_zero] at this
      exact this.congr fun n => by rw [abs_div, abs_of_pos (hX n)]
    have hX_top : Tendsto X atTop atTop := by
      by_contra hnot
      rw [Filter.tendsto_atTop_atTop] at hnot
      push Not at hnot
      obtain ⟨M0, hM0⟩ := hnot
      have hM0_pos : 0 < max M0 1 := by positivity
      set M : ℝ := max M0 1
      have hfreq : ∃ᶠ n in atTop, X n < M := by
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨n, hn, hlt⟩ := hM0 N
        exact ⟨n, hn, lt_of_lt_of_le hlt (le_max_left _ _)⟩
      have hev_d : ∀ᶠ n in atTop, (|d n| : ℝ) / X n < 1 / M :=
        habs_lim.eventually (gt_mem_nhds (by positivity))
      have hev_q : ∀ᶠ n in atTop, 1 - exp (-4 * M) < besselI (d n + 1) (2 * X n) / besselI (d n) (2 * X n) :=
        (hall 1).eventually (lt_mem_nhds (by linarith [exp_pos (-4 * M)]))
      obtain ⟨n, hXn, hdn, hqn⟩ := (hfreq.and_eventually (hev_d.and hev_q)).exists
      have hdn_lt_one : (|d n| : ℝ) < 1 := by
        have := (div_lt_div_iff₀ (hX n) hM0_pos).mp hdn
        nlinarith [hXn, hM0_pos]
      have hd0 : d n = 0 := by
        have hlt1 : (|(d n : ℤ)| : ℝ) < 1 := by simpa [Int.cast_abs] using hdn_lt_one
        have : |d n| < 1 := by exact_mod_cast hlt1
        rw [abs_lt] at this; omega
      rw [hd0, zero_add] at hqn
      have h2X : 0 < 2 * X n := by linarith [hX n]
      have hdiff_ge : exp (-2 * M) ≤ besselI 0 (2 * X n) - besselI 1 (2 * X n) := by
        unfold besselI
        rw [← sub_div]
        have hsub_int : coeff 0 (2 * X n) - coeff 1 (2 * X n) =
            ∫ t in (0 : ℝ)..π,
              (exp (2 * X n * cos t) * cos (((0 : ℤ) : ℝ) * t) -
                exp (2 * X n * cos t) * cos (((1 : ℤ) : ℝ) * t)) := by
          unfold coeff
          rw [← intervalIntegral.integral_sub
            ((kernel_cont 0 (2 * X n)).intervalIntegrable _ _)
            ((kernel_cont 1 (2 * X n)).intervalIntegrable _ _)]
          rfl
        rw [hsub_int]
        have hpt : ∀ t ∈ Icc (0 : ℝ) π,
            exp (-2 * M) * (1 - cos t) ≤
              exp (2 * X n * cos t) * cos (((0 : ℤ) : ℝ) * t) -
                exp (2 * X n * cos t) * cos (((1 : ℤ) : ℝ) * t) := by
          intro t _
          simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one, Int.cast_one, one_mul]
          have hcos : -1 ≤ cos t := Real.neg_one_le_cos t
          have h1 : -2 * M ≤ 2 * X n * cos t := by nlinarith [hX n, hXn, hcos]
          have h2 : 0 ≤ 1 - cos t := by linarith [Real.cos_le_one t]
          nlinarith [Real.exp_le_exp.mpr h1, h2]
        have hint : exp (-2 * M) * π ≤
            ∫ t in (0 : ℝ)..π,
              (exp (2 * X n * cos t) * cos (((0 : ℤ) : ℝ) * t) -
                exp (2 * X n * cos t) * cos (((1 : ℤ) : ℝ) * t)) := by
          have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) pi_pos.le
            ((by fun_prop : Continuous fun t : ℝ => exp (-2 * M) * (1 - cos t)).intervalIntegrable
              (μ := MeasureTheory.volume) 0 π)
            (((kernel_cont 0 (2 * X n)).sub (kernel_cont 1 (2 * X n))).intervalIntegrable
              (μ := MeasureTheory.volume) 0 π) hpt
          change ∫ t in (0 : ℝ)..π, exp (-2 * M) * (1 - cos t) ≤
            ∫ t in (0 : ℝ)..π,
              (exp (2 * X n * cos t) * cos (((0 : ℤ) : ℝ) * t) -
                exp (2 * X n * cos t) * cos (((1 : ℤ) : ℝ) * t)) at hle
          have heval : ∫ t in (0 : ℝ)..π, exp (-2 * M) * (1 - cos t) = exp (-2 * M) * π := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_sub
                ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := MeasureTheory.volume) 0 π)
                (continuous_cos.intervalIntegrable (μ := MeasureTheory.volume) 0 π),
              intervalIntegral.integral_const, integral_cos]
            simp
          linarith
        exact (le_div_iff₀ pi_pos).mpr hint
      have h0_le : besselI 0 (2 * X n) ≤ exp (2 * M) := by
        have hraw : ∫ t in (0 : ℝ)..π, kernel 0 (2 * X n) t ≤ exp (2 * M) * π := by
          have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) pi_pos.le
            ((kernel_cont 0 (2 * X n)).intervalIntegrable (μ := MeasureTheory.volume) 0 π)
            ((continuous_const (y := exp (2 * M))).intervalIntegrable (μ := MeasureTheory.volume) 0 π)
            (fun t _ => by
              dsimp only [kernel]
              simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
              exact Real.exp_le_exp.mpr (by nlinarith [hX n, hXn, Real.cos_le_one t]))
          have hconst : ∫ _ in (0 : ℝ)..π, exp (2 * M) = exp (2 * M) * π := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
          linarith
        unfold besselI coeff
        exact (div_le_iff₀ pi_pos).mpr hraw
      have h0_pos : 0 < besselI 0 (2 * X n) := besselI_pos_int 0 h2X
      have hfrac : exp (-4 * M) ≤ (besselI 0 (2 * X n) - besselI 1 (2 * X n)) / besselI 0 (2 * X n) := by
        rw [le_div_iff₀ h0_pos]
        have hmul : exp (-4 * M) * exp (2 * M) = exp (-2 * M) := by rw [← Real.exp_add]; ring_nf
        nlinarith [exp_pos (-4 * M), h0_le, hdiff_ge, hmul]
      have : besselI 1 (2 * X n) / besselI 0 (2 * X n) ≤ 1 - exp (-4 * M) := by
        rw [sub_div, div_self h0_pos.ne'] at hfrac; linarith
      linarith
    exact ⟨hX_top, habs_lim⟩
  · rintro ⟨hX_top, habs_lim⟩ m
    have hbase : Tendsto (fun n => 1 + 2 * (((|d n| + |m| : ℤ) : ℝ) / (2 * X n))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n => (|d n| : ℝ) / X n + (|m| : ℝ) / X n) atTop (𝓝 0) := by
        simpa using habs_lim.add ((tendsto_const_nhds (x := (|m| : ℝ))).div_atTop hX_top)
      have h2 := h1.const_add 1
      rw [add_zero] at h2
      refine h2.congr fun n => ?_
      push_cast
      field_simp [(hX n).ne']
    have hhi : Tendsto (fun n => (1 + 2 * (((|d n| + |m| : ℤ) : ℝ) / (2 * X n))) ^ m.natAbs)
        atTop (𝓝 1) := by simpa using hbase.pow m.natAbs
    have hlo : Tendsto (fun n => ((1 + 2 * (((|d n| + |m| : ℤ) : ℝ) / (2 * X n))) ^ m.natAbs)⁻¹)
        atTop (𝓝 1) := by simpa using hhi.inv₀ one_ne_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (Eventually.of_forall fun n => (besselI_shift_div_bounds (d n) m (by linarith [hX n])).1)
      (Eventually.of_forall fun n => (besselI_shift_div_bounds (d n) m (by linarith [hX n])).2)

/-- For sequences with `∀ n, 0 < x1 n + x2 n`, `x1 n + x2 n → +∞`, and
`|d n| / (x1 n + x2 n) → 0`, `localRatio` converges to `C = ∑ r ∈ s, B r * c ^ m r` for each
fixed finite operator sum by `linear_scaling_iff`. A physical phase is nonzero. The
Lean theorem also permits zero as a base, using totalized negative powers. -/
theorem localRatio_tendsto_C {ι : Type*} (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) (c : ℂ)
    {x1 x2 : ℕ → ℝ} {d : ℕ → ℤ}
    (hXpos : ∀ n, 0 < x1 n + x2 n)
    (hXtop : Tendsto (fun n => x1 n + x2 n) atTop atTop)
    (hd : Tendsto (fun n => (|d n| : ℝ) / (x1 n + x2 n)) atTop (𝓝 0)) :
    Tendsto (fun n => localRatio s B m c (d n) (x1 n) (x2 n))
      atTop (𝓝 (∑ r ∈ s, B r * c ^ m r)) := by
  have hall := (linear_scaling_iff hXpos).mpr ⟨hXtop, hd⟩
  have hsum : Tendsto (fun n => ∑ r ∈ s, B r * c ^ m r *
      ((besselI (d n + m r) (2 * (x1 n + x2 n)) /
        besselI (d n) (2 * (x1 n + x2 n)) : ℝ) : ℂ))
      atTop (𝓝 (∑ r ∈ s, B r * c ^ m r)) := by
    refine tendsto_finsetSum s fun r _ => ?_
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp (hall (m r))).const_mul
      (B r * c ^ m r)
  exact hsum.congr fun n => (localRatio_eq_neumann s B m c (d n) (x1 n) (x2 n)).symm

/-! ## Provenance records -/

def bessel_chernoff_tail_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-16"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_93.bessel_chernoff_tail"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1999
    lineEnd := 2026
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-helium"
    reasoningEffort := .xhigh
  }

def linear_scaling_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_93.linear_scaling_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-helium"
    reasoningEffort := .xhigh
  }

def c_zero_counterexample_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_93.c_zero_counterexample"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2050
    lineEnd := 2079
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-helium"
    reasoningEffort := .xhigh
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_93
