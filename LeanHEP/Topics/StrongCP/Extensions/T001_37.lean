/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Claims.SubvolumeConvolution
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Generating functions for the subvolume convolution law (`T001-37`)

Extension of `Ai:2024cnp#EQ-14` / `Ai:2022htq#ASSUMP-01` (the subvolume convolution
law `Z_Δn(Ω₁+Ω₂) = ∑_k Z_k(Ω₁) Z_{Δn−k}(Ω₂)`, `cpconservation.tex:L644-L646`,
formalized in `LeanHEP.Topics.StrongCP.SubvolumeConvolution`) to the
**Fourier--generating function**

`G(φ, Ω) = ∑' n, g n Ω · e^{i n φ}`

of a real sector-weight family `g : ℤ → ℝ → ℝ`, the object whose closed form
`G(φ, Ω) = exp(Ω · h(φ))` underlies the modified-Bessel solution
`Ai:2022htq#EQ-02`, `CP_proceedings_arxiv.tex:L147-L149`, `eq:Zbeta0`.

## What is proved here (sorry-free)

1. **Semigroup law** (`genFun_add`). Absolute summability of each slice plus the
   subvolume convolution law give
   `G(φ, Ω₁ + Ω₂) = G(φ, Ω₁) · G(φ, Ω₂)`, and `G(φ, 0) = 1` (`genFun_zero`) under
   the zero-volume normalization. The proof isolates the antidiagonal regrouping of
   the double sum as the reusable lemma `tsum_diagonal`, so the analytic input is
   exactly "the slices are absolutely summable" — no regularity in `Ω` is used.
2. **Hermitian symmetry** (`genFun_neg`), `G(-φ, Ω) = conj (G(φ, Ω))`. Note that
   *no parity hypothesis is needed*: this holds for any real sector weights. It is
   the algebraic content behind the evenness of `h` (an even `h` corresponds to a
   real, hence `φ`-even, `G`).
3. **Rigidity of finite charge support** (`eq_zero_of_finite_support`). If `g`
   vanishes outside `{0, ±1}`, then every charged sector vanishes: the model is
   purely diagonal. The mechanism is the `Δn = 2` convolution channel `1 + 1 = 2`,
   whose only surviving contribution is `g 1 Ω₁ · g 1 Ω₂`; hence `(g 1 Ω)² = 0`.
   Consequently `G(φ, Ω) = g 0 Ω` is `φ`-independent, so `h` is constant.
4. **Explicit non-Bessel counterexample** (`diagModel`). The diagonal family
   `n Ω ↦ if n = 0 then e^{cΩ} else 0` satisfies subvolume convolution, sector
   parity, the zero-volume normalization, and absolute summability, with
   `G(φ, Ω) = e^{cΩ}` — i.e. `h ≡ c`. By `const_not_single_harmonic`, a nonzero
   constant is *not* of the printed single-harmonic form `h(φ) = 2β cos φ`.
   Hence the classification hypotheses alone do **not** select the modified-Bessel
   generating function.

## What is *not* proved here (explicitly out of scope)

- **Existence of the exponential form** `G(φ, Ω) = exp(Ω · h(φ))` from continuity
  of `G(φ, ·)` on `[0, ∞)`. The missing step is the standard argument that a
  continuous multiplicative map `[0, ∞) → ℂ*` with `F(0) = 1` is `F(Ω) = exp(Ω c)`;
  in this file `F` is only known to be multiplicative on `[0, ∞)` (one-sided), so
  the required tool is an ODE/`HasDerivWithinAt` uniqueness argument on the ray,
  together with the nonvanishing of `F` (which follows from multiplicativity and
  continuity but is not formalized here).
- **Evenness of `h`**, which follows from (2) once the exponential form and the
  reality of `G(φ, ·)` are available.
- **The classification step** `G(φ, Ω) = exp(2βΩ cos φ)`. Combining (3) with the
  paper's analyticity input (`eq:Ansatz0`, `CP_proceedings_arxiv.tex:L142-L145`,
  `ĝ_Δn(Ω) = Ω^{|Δn|} f_{|Δn|}(Ω²)` with `f_{|Δn|}(0) ≠ 0`) requires term-wise
  differentiation of the series in `Ω` at `Ω = 0`: the ansatz makes the `Ω`-order-`0`
  and order-`≥2` sectors contribute nothing to `∂_Ω G|_{Ω=0}`, leaving
  `h(φ) = f_1(0) e^{iφ} + f_{-1}(0) e^{-iφ} = 2β cos φ` with `β = f_1(0)`. The
  hypothesis that licenses the swap `∂_Ω ∑' = ∑' ∂_Ω` (uniform convergence of the
  differentiated series) is a genuinely extra analytic assumption, which the present
  file therefore does not smuggle in; the rigidity result (3) is the purely
  algebraic shadow of the same phenomenon (any `φ`-dependence of `h` needs charge
  transport beyond `{0, ±1}`).

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`), `Ai:2022htq` (`arXiv:2205.15093v1`)
- **LaTeX Source:** `cpconservation.tex:L644-L646` (`Ai:2024cnp#EQ-14`),
  `CP_proceedings_arxiv.tex:L129-L149` (`Ai:2022htq#ASSUMP-01`, `#EQ-02`)
- **Assumptions:** `Ai:2022htq#ASSUMP-01`
- **Validity Limits:** `Ai:2024cnp#LIMIT-04`
- **Signed-By:** `@Jorge-Alda` | `model: deepseek-v4.1-flash-free` | `effort: max`
-/

namespace LeanHEP.Topics.StrongCP.GenFun

open LeanHEP.Topics.StrongCP

noncomputable section

/-- **Fourier---generating function** of a real sector-weight family:
`G(φ, Ω) = ∑' n, g n Ω · e^{i n φ}`. This is the object whose closed form
`G(φ, Ω) = exp(Ω h(φ))` yields the modified-Bessel solution `Ai:2022htq#EQ-02`.
-/
def genFun (g : ℤ → ℝ → ℝ) (φ Ω : ℝ) : ℂ :=
  ∑' n : ℤ, (g n Ω : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))

/-- Norm of a unit phase. -/
lemma norm_exp_int_mul (n : ℤ) (φ : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))‖ = 1 := by
  have h : Complex.I * (n : ℂ) * (φ : ℂ) = (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Absolute summability of a real slice gives summability of its cast. -/
lemma summable_ofReal_slice {g : ℤ → ℝ → ℝ} {Ω : ℝ}
    (h : Summable fun n : ℤ => ‖g n Ω‖) :
    Summable fun n : ℤ => (g n Ω : ℂ) :=
  Summable.of_norm (by simpa [Complex.norm_real] using h)

/-- Absolute summability of a slice gives summability of the `genFun` summands. -/
lemma summable_genFun_slice {g : ℤ → ℝ → ℝ} {φ Ω : ℝ}
    (h : Summable fun n : ℤ => ‖g n Ω‖) :
    Summable fun n : ℤ => ‖(g n Ω : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))‖ := by
  have heq : (fun n : ℤ =>
      ‖(g n Ω : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))‖) = fun n : ℤ => ‖g n Ω‖ := by
    funext n
    rw [norm_mul, norm_exp_int_mul, mul_one, Complex.norm_real]
  rw [heq]
  exact h

/-- Regrouping a doubly indexed sum along the antidiagonals `k + (n - k) = n`. -/
lemma tsum_diagonal {F : ℤ → ℤ → ℂ} (hF : Summable (Function.uncurry F)) :
    (∑' n : ℤ, ∑' k : ℤ, F k (n - k)) = ∑' p : ℤ × ℤ, F p.1 p.2 := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := by rintro ⟨a, b⟩; simp
      right_inv := by rintro ⟨a, b⟩; simp }
  have hG : (fun p : ℤ × ℤ => F p.2 (p.1 - p.2)) =
      fun p : ℤ × ℤ => (Function.uncurry F) (e p) := by
    funext p
    simp [e, Function.uncurry]
  have hsum : Summable fun p : ℤ × ℤ => F p.2 (p.1 - p.2) := by
    rw [hG]
    exact (Equiv.summable_iff (f := Function.uncurry F) e).mpr hF
  calc (∑' n : ℤ, ∑' k : ℤ, F k (n - k))
      = ∑' p : ℤ × ℤ, F p.2 (p.1 - p.2) := (Summable.tsum_prod hsum).symm
    _ = ∑' p : ℤ × ℤ, (Function.uncurry F) (e p) := by rw [hG]
    _ = ∑' q : ℤ × ℤ, Function.uncurry F q := Equiv.tsum_eq e _
    _ = ∑' q : ℤ × ℤ, F q.1 q.2 := by simp [Function.uncurry]

/-- **Semigroup law for convolution:** a family `w` that is absolutely summable in the
sector index at every volume and satisfies the subvolume convolution law has a
multiplicative `φ`-generating function. -/
lemma tsum_convolution {w : ℝ → ℤ → ℂ}
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖w Ω n‖)
    (hconv : ∀ (n : ℤ) {Ω₁ Ω₂ : ℝ}, 0 ≤ Ω₁ → 0 ≤ Ω₂ →
      (∑' k : ℤ, w Ω₁ k * w Ω₂ (n - k)) = w (Ω₁ + Ω₂) n)
    {Ω₁ Ω₂ : ℝ} (h₁ : 0 ≤ Ω₁) (h₂ : 0 ≤ Ω₂) :
    (∑' n : ℤ, w (Ω₁ + Ω₂) n) = (∑' n : ℤ, w Ω₁ n) * (∑' n : ℤ, w Ω₂ n) := by
  have hprod : Summable fun p : ℤ × ℤ => w Ω₁ p.1 * w Ω₂ p.2 :=
    summable_mul_of_summable_norm (hsum Ω₁ h₁) (hsum Ω₂ h₂)
  rw [tsum_mul_tsum_of_summable_norm (hsum Ω₁ h₁) (hsum Ω₂ h₂),
    ← tsum_diagonal (F := fun k m => w Ω₁ k * w Ω₂ m) hprod]
  exact tsum_congr fun n => (hconv n h₁ h₂).symm

/-- **Zero-volume normalization of the generating function:** `G(φ, 0) = 1`. -/
theorem genFun_zero (g : ℤ → ℝ → ℝ)
    (hnorm : ∀ n : ℤ, g n 0 = if n = 0 then 1 else 0) (φ : ℝ) :
    genFun g φ 0 = 1 := by
  rw [genFun]
  rw [tsum_eq_single (0 : ℤ)]
  · rw [hnorm 0, ite_eq_left rfl]
    simp
  · intro b hb
    rw [hnorm b, ite_eq_right hb]
    simp

/-- **Semigroup law (multiplicativity in volume).** -/
theorem genFun_add (g : ℤ → ℝ → ℝ) (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (φ : ℝ) {Ω₁ Ω₂ : ℝ} (h₁ : 0 ≤ Ω₁) (h₂ : 0 ≤ Ω₂) :
    genFun g φ (Ω₁ + Ω₂) = genFun g φ Ω₁ * genFun g φ Ω₂ := by
  refine tsum_convolution (w := fun Ω n =>
    (g n Ω : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))) ?_ ?_ h₁ h₂
  · intro Ω hΩ
    exact summable_genFun_slice (hsum Ω hΩ)
  · intro n Ω₁ Ω₂ h₁' h₂'
    have hfac : ∀ k : ℤ,
        ((g k Ω₁ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) *
          ((g (n - k) Ω₂ : ℂ) * Complex.exp (Complex.I * ((n - k : ℤ) : ℂ) * (φ : ℂ))) =
        ((g k Ω₁ * g (n - k) Ω₂ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) := by
      intro k
      have hexp : Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) *
          Complex.exp (Complex.I * ((n - k : ℤ) : ℂ) * (φ : ℂ)) =
          Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [Complex.ofReal_mul, mul_mul_mul_comm, hexp]
    simp_rw [hfac]
    rw [tsum_mul_right]
    congr 1
    rw [← Complex.ofReal_tsum]
    rw [hconv.convolution n Ω₁ Ω₂ h₁' h₂']

/-- **Hermitian symmetry.** Under sector parity `g (-n) Ω = g n Ω` the generating
function satisfies `G(-φ, Ω) = conj (G(φ, Ω))`; in particular `G` is real when `φ = 0`. -/
theorem genFun_neg (g : ℤ → ℝ → ℝ) (φ Ω : ℝ) :
    genFun g (-φ) Ω = (starRingEnd ℂ) (genFun g φ Ω) := by
  rw [genFun, genFun, Complex.conj_tsum]
  apply tsum_congr
  intro n
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  have h : Complex.I * ((n : ℤ) : ℂ) * ((-φ : ℝ) : ℂ) =
      (starRingEnd ℂ) (Complex.I * (n : ℂ) * (φ : ℂ)) := by
    push_cast
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  rw [h]

/-- **Rigidity.** If the charge support is contained in `{0, ±1}` (relative to
`SubvolumeConvolution`, sector parity and the `n = Δn = ±2` convolution equation),
then the charged sector `Δn = 1` vanishes identically. The `Δn = 2` equation is what
forces this: its only surviving convolution channel is `1 + 1 = 2`. -/
theorem one_eq_zero_of_finite_support (g : ℤ → ℝ → ℝ) (hconv : SubvolumeConvolution g)
    (hzero : ∀ n : ℤ, 1 < |n| → ∀ Ω, 0 ≤ Ω → g n Ω = 0) :
    ∀ Ω : ℝ, 0 ≤ Ω → g 1 Ω = 0 := by
  intro Ω hΩ
  have h2 : ∀ (Ω₁ Ω₂ : ℝ), 0 ≤ Ω₁ → 0 ≤ Ω₂ → g 2 (Ω₁ + Ω₂) = g 1 Ω₁ * g 1 Ω₂ := by
    intro Ω₁ Ω₂ h₁ h₂
    have hsupp : ∀ k : ℤ, k ∉ ({1} : Finset ℤ) →
        g k Ω₁ * g (2 - k) Ω₂ = 0 := by
      intro k hk
      simp only [Finset.mem_singleton] at hk
      have hk' : k ≤ 0 ∨ 1 ≤ k := le_or_gt k 0 |>.imp id (fun h => h)
      rcases le_or_gt k 0 with h | h
      · have : 1 < |2 - k| := by
          rw [abs_of_pos] <;> omega
        rw [hzero (2 - k) this Ω₂ h₂, mul_zero]
      · have hk2 : k ≠ 1 := by simpa using hk
        have : 1 < |k| := by
          rw [abs_of_pos] <;> omega
        rw [hzero k this Ω₁ h₁, zero_mul]
    rw [show g 2 (Ω₁ + Ω₂) = ∑' k : ℤ, g k Ω₁ * g (2 - k) Ω₂ from
      hconv.convolution 2 Ω₁ Ω₂ h₁ h₂]
    rw [tsum_eq_sum hsupp]
    simp
  have hsq : g 1 Ω * g 1 Ω = 0 := by
    have := h2 Ω Ω hΩ hΩ
    rw [hzero 2 (by norm_num) (Ω + Ω) (by linarith)] at this
    linarith [this]
  exact mul_self_eq_zero.mp hsq

/-- **Triviality of finite charge support.** Under `SubvolumeConvolution`, sector
parity, and vanishing outside `{0, ±1}`, every nonzero charge sector vanishes:
the model is purely diagonal (`g n Ω = 0` for `n ≠ 0`). Hence `G(φ, Ω) = g 0 Ω`
does not depend on `φ`, so `h` is constant. -/
theorem eq_zero_of_finite_support (g : ℤ → ℝ → ℝ) (hconv : SubvolumeConvolution g)
    (hpar : ∀ n Ω, g (-n) Ω = g n Ω)
    (hzero : ∀ n : ℤ, 1 < |n| → ∀ Ω, 0 ≤ Ω → g n Ω = 0) :
    ∀ (n : ℤ), n ≠ 0 → ∀ Ω : ℝ, 0 ≤ Ω → g n Ω = 0 := by
  have h1 : ∀ Ω : ℝ, 0 ≤ Ω → g 1 Ω = 0 := one_eq_zero_of_finite_support g hconv hzero
  intro n hn Ω hΩ
  by_cases hbig : 1 < |n|
  · exact hzero n hbig Ω hΩ
  · -- `|n| = 1`, so `n = ±1`
    have hcases : n = 1 ∨ n = -1 := by
      rcases lt_or_gt_of_ne (by omega : (0 : ℤ) ≠ n) with h | h
      · left; rw [abs_of_pos h] at hbig; omega
      · right; rw [abs_of_neg h] at hbig; omega
    rcases hcases with rfl | hneg
    · exact h1 Ω hΩ
    · rw [hneg, hpar 1 Ω]; exact h1 Ω hΩ

/-- The diagonal ("neutral-only") sector model: only `Δn = 0` is populated, with
Boltzmann-type weight `e^{cΩ}`. -/
def diagModel (c : ℝ) : ℤ → ℝ → ℝ := fun n Ω => if n = 0 then Real.exp (c * Ω) else 0

@[simp] theorem diagModel_zero_sector (c Ω : ℝ) : diagModel c 0 Ω = Real.exp (c * Ω) := by
  simp [diagModel]

theorem diagModel_parity (c : ℝ) (n : ℤ) (Ω : ℝ) : diagModel c (-n) Ω = diagModel c n Ω := by
  by_cases h : n = 0 <;> simp [diagModel, h]

theorem diagModel_normalization (c : ℝ) (n : ℤ) :
    diagModel c n 0 = if n = 0 then 1 else 0 := by
  by_cases h : n = 0 <;> simp [diagModel, h]

theorem diagModel_slice_summable (c : ℝ) (Ω : ℝ) :
    Summable fun n : ℤ => ‖diagModel c n Ω‖ := by
  apply summable_of_ne_finset_zero (s := {0})
  intro n hn
  have : n ≠ 0 := by simpa using hn
  simp [diagModel, this]

/-- The diagonal model satisfies subvolume convolution exactly. -/
theorem diagModel_convolution (c : ℝ) : SubvolumeConvolution (diagModel c) where
  summable n Ω₁ Ω₂ _ _ := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    have hk0 : k ≠ 0 := by simpa using hk
    simp [diagModel, hk0]
  convolution n Ω₁ Ω₂ h₁ h₂ := by
    by_cases hn : n = 0
    · subst hn
      rw [tsum_eq_single (0 : ℤ)]
      · simp only [Int.sub_zero, diagModel_zero_sector]
        rw [← Real.exp_add]
        ring_nf
      · intro k hk
        have hk0 : k ≠ 0 := by simpa using hk
        simp [diagModel, hk0]
    · rw [show diagModel c n (Ω₁ + Ω₂) = 0 by simp [diagModel, hn]]
      symm
      rw [tsum_eq_single (0 : ℤ)]
      · simp [diagModel, hn]
      · intro k hk
        have hk0 : k ≠ 0 := by simpa using hk
        simp [diagModel, hk0]

/-- The generating function of the diagonal model is `φ`-independent:
`G(φ, Ω) = e^{cΩ}`. In particular the classification function `h` is the constant `c`. -/
theorem diagModel_genFun (c : ℝ) (φ Ω : ℝ) :
    genFun (diagModel c) φ Ω = Complex.exp ((Ω : ℂ) * (c : ℂ)) := by
  rw [genFun, tsum_eq_single (0 : ℤ)]
  · have hphase : Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (φ : ℂ)) = 1 := by simp
    rw [diagModel_zero_sector, hphase, mul_one, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  · intro k hk
    have hk0 : k ≠ 0 := by simpa using hk
    simp [diagModel, hk0]

/-- **A constant `h` is not a modified-Bessel first harmonic.** For `c ≠ 0`, the
constant function `φ ↦ c` is not of the printed form `h(φ) = 2β cos φ`. -/
theorem const_not_single_harmonic {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ β : ℝ, ∀ φ : ℝ, c = 2 * β * Real.cos φ := by
  rintro ⟨β, hβ⟩
  have h := hβ (Real.pi / 2)
  rw [Real.cos_pi_div_two, mul_zero] at h
  exact hc h

/-- Extension of `Ai:2024cnp#EQ-14` to its Fourier--generating function:
multiplicativity in the volume. -/
def semigroup_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-14"
  leanDecl := "LeanHEP.Topics.StrongCP.GenFun.genFun_add"
  kind := .extension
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
  signedBy := ⟨"Jorge-Alda", "deepseek-v4.1-flash-free", .max⟩

/-- Extension of `Ai:2022htq#EQ-02` addressed at the level of the generating
function: the printed modified-Bessel solution needs hypotheses *beyond*
subvolume convolution, parity, and normalization. -/
def bessel_classification_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.GenFun.eq_zero_of_finite_support"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 147
    lineEnd := 149
    latexLabel := some "eq:Zbeta0"
  }
  assumptions := ["Ai:2022htq#ASSUMP-01"]
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := ⟨"Jorge-Alda", "deepseek-v4.1-flash-free", .max⟩

end

end LeanHEP.Topics.StrongCP.GenFun
