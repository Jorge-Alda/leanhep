/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Claims.SubvolumeConvolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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
   `G(φ, Ω₁ + Ω₂) = G(φ, Ω₁) · G(φ, Ω₂)`. The proof isolates the antidiagonal
   regrouping of the double sum as the reusable lemma `tsum_diagonal`, so the
   analytic input is exactly "the slices are absolutely summable" — no regularity
   in `Ω` is used. **Multiplicativity alone does not give `G(φ, 0) = 1`**: the zero
   family satisfies convolution *and* absolute summability but has `G(φ, 0) = 0`
   (`genFun_zero_needs_normalization`). The initial condition
   `g(n, 0) = δ_{n0}` is a genuinely independent hypothesis, and it is what
   `genFun_zero` assumes in order to conclude `G(φ, 0) = 1`.
2. **Hermitian symmetry** (`genFun_neg`), `G(-φ, Ω) = conj (G(φ, Ω))`. Note that
   *no parity hypothesis is needed*: this holds for any real sector weights.
3. **Exponential form** (`genFun_exp_form`). Assume convolution, absolute slice
   summability, the zero-volume normalization and differentiability of
   `Ω ↦ G(φ, Ω)` within the ray `Ω ≥ 0`. Then `G(φ, Ω) = exp(Ω · h(φ))` on
   that ray, with `h(φ) := ∂_Ω G(φ, Ω)|_{Ω=0}` the one-sided volume derivative
   (`genFunH`).
   The proof is the one-sided ODE-uniqueness argument isolated as the general
   lemma `eq_exp_of_mul`: for differentiable multiplicative `F` on the ray with
   `F 0 = 1`, the function `Ω ↦ F(Ω) exp(-Ω F'(0))` has vanishing derivative on
   `[0, ∞)`, hence is constant by the mean value theorem.
4. **Evenness and reality of `h`.** Sector parity allows the Fourier series to be
   reindexed by `n ↦ -n`, so `G(-φ, Ω) = G(φ, Ω)` (`genFun_even_of_parity`) and
   `G(φ, Ω)` is fixed by complex conjugation (`genFun_im_eq_zero_of_parity`).
   Consequently `h(-φ) = h(φ)`: the classification function is **even**
   (`genFunH_even_of_parity`), with no differentiability hypothesis needed. If in
   addition `Ω ↦ G(φ, Ω)` is right-differentiable at `Ω = 0`, then `h(φ)` is
   **real**, `conj (h φ) = h φ` (`genFunH_im_eq_zero_of_parity`,
   `genFunH_conj_eq_self`): composing the derivative with `Complex.imCLM` and using
   the pointwise reality of `G` gives a function with vanishing derivative on the ray.
5. **Rigidity of finite charge support** (`eq_zero_of_finite_support`). Under
   convolution and sector parity, if `g` vanishes outside `{0, ±1}` for all
   `Ω ≥ 0`, then every charged sector vanishes on that ray. The mechanism is the
   `Δn = 2` convolution channel `1 + 1 = 2`,
   whose only surviving contribution is `g 1 Ω₁ · g 1 Ω₂`; hence `(g 1 Ω)² = 0`.
   Consequently `G(φ, Ω) = g 0 Ω` is `φ`-independent for `Ω ≥ 0`.
6. **Explicit non-Bessel counterexample** (`diagModel`). The diagonal family
   `n Ω ↦ if n = 0 then e^{cΩ} else 0` satisfies subvolume convolution, sector
   parity, the zero-volume normalization, and absolute summability, with
   `G(φ, Ω) = e^{cΩ}` (`diagModel_genFun`) — i.e. `h ≡ c`. By
   `const_not_single_harmonic`, a nonzero constant is *not* of the printed
   single-harmonic form `h(φ) = 2β cos φ`. Hence the classification hypotheses
   alone do **not** select the modified-Bessel generating function.
   Note the division of labour: the support bound gives only *diagonality*
   (`eq_zero_of_finite_support`); the exponential `e^{cΩ}` comes from *choosing*
   the neutral weight. It is not forced — the pulse family
   `support_bound_not_exponential` meets convolution, parity, normalization, the
   same support bound and absolute summability, yet has `G(φ, 1) = 0`, so it equals
   `exp c` for no `c : ℂ`.
7. **First-harmonic classification** (`first_harmonic_eq_two_beta_cos`). A function
   of the shape `h(φ) = A e^{iφ} + B e^{-iφ}` that is real and even is necessarily
   of the printed single-harmonic form `h(φ) = 2β cos φ` with `β = Re A`.
   The assumed representation has only the modes `±1`. It excludes the
   constant term as well as all modes of order `≥ 2`.
8. **Sufficient condition for the cosine generating function** (`genFun_exp_form_cos`).
   Combining (3), (4) and (7) uses subvolume convolution, absolute slice
   summability, zero-volume normalization, sector parity, differentiability within
   the nonnegative volume ray, and the **pure first-harmonic hypothesis**
   `h(φ) = A e^{iφ} + B e^{-iφ}`. Under these hypotheses there is a real `β`
   with `G(φ, Ω) = exp(2 β Ω cos φ)` for every `φ` and every `Ω ≥ 0`. This is the
   generating function whose Bessel coefficients reproduce `Ai:2022htq#EQ-02`.

## What is *not* proved here (explicitly out of scope)

- **Derivation of the first-harmonic shape** `h(φ) = A e^{iφ} + B e^{-iφ}` from the
  paper's analyticity input (`eq:Ansatz0`, `CP_proceedings_arxiv.tex:L142-L145`,
  `ĝ_Δn(Ω) = Ω^{|Δn|} f_{|Δn|}(Ω²)` with `f_{|Δn|}(0) ≠ 0`). This requires
  term-wise differentiation of the series in `Ω` at `Ω = 0`: the ansatz makes the
  `Ω`-order-`0` and order-`≥2` sectors contribute nothing to `∂_Ω G|_{Ω=0}`,
  leaving `h(φ) = f_1(0) e^{iφ} + f_1(0) e^{-iφ}`. The interchange of
  differentiation and summation requires separate justification. The theorem
  `genFun_exp_form_cos` assumes the resulting two-term representation of `h`.
  Combined with (7), that step completes the derivation of `h(φ) = 2β cos φ` with
  `β = f_1(0)`.
- **The Bessel identity itself**, `Z_Δn(Ω) = I_Δn(2 β Ω) e^{i θ̄ Δn}`: the module
  modifies the exponential into `exp(2 β Ω cos φ)`, whose Fourier coefficients are
  the modified Bessel functions, but no Bessel function is introduced here.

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

/-- **Exponential form of a multiplicative function on the ray.** If `F : ℝ → ℂ` is
multiplicative on `Ω ≥ 0`, normalized by `F 0 = 1`, and right-differentiable on the
ray, then `F Ω = exp(Ω c)` with `c = ∂_Ω F|_{Ω=0}`. The proof differentiates the
multiplicativity relation to get the ODE `F' = c F` on the ray, shows that
`Ω ↦ F Ω · exp(-Ω c)` has vanishing right derivative, and concludes by the mean
value theorem on the convex set `[0, ∞)`. -/
theorem eq_exp_of_mul {F : ℝ → ℂ}
    (hmul : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → F (a + b) = F a * F b)
    (hF0 : F 0 = 1)
    (hdiff : ∀ x : ℝ, 0 ≤ x → DifferentiableWithinAt ℝ F (Set.Ici 0) x) :
    ∀ Ω : ℝ, 0 ≤ Ω → F Ω = Complex.exp ((Ω : ℂ) * derivWithin F (Set.Ici 0) 0) := by
  intro Ω hΩ
  set c : ℂ := derivWithin F (Set.Ici 0) 0 with hc
  have hxs : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 :=
    uniqueDiffOn_Ici 0 0 Set.self_mem_Ici
  -- Step 1: the right derivative of `F` at `x ≥ 0` is `F x * c`.
  have hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt F (F x * c) (Set.Ici 0) x := by
    intro x hx
    have hcomp : HasDerivWithinAt (fun t : ℝ => F (x + t)) (derivWithin F (Set.Ici 0) x)
        (Set.Ici 0) 0 := by
      have hinner : HasDerivWithinAt (fun t : ℝ => x + t) 1 (Set.Ici 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add x |>.hasDerivWithinAt
      have hst : Set.MapsTo (fun t : ℝ => x + t) (Set.Ici 0) (Set.Ici 0) :=
        fun t ht => add_nonneg hx ht
      have h := (hdiff x hx).hasDerivWithinAt.scomp_of_eq 0 (y := x) hinner hst (by simp)
      rw [one_smul] at h
      exact h
    have hconst : HasDerivWithinAt (fun t : ℝ => F x * F t) (F x * c) (Set.Ici 0) 0 := by
      have h0 : HasDerivWithinAt F c (Set.Ici 0) 0 := by
        simpa [hc] using (hdiff 0 le_rfl).hasDerivWithinAt
      simpa using h0.const_mul (F x)
    have hcongr : derivWithin (fun t : ℝ => F (x + t)) (Set.Ici 0) 0 =
        derivWithin (fun t : ℝ => F x * F t) (Set.Ici 0) 0 :=
      derivWithin_congr (fun t ht => hmul x t hx ht) (by rw [add_zero, hF0, mul_one])
    have h1 : derivWithin (fun t : ℝ => F (x + t)) (Set.Ici 0) 0 =
        derivWithin F (Set.Ici 0) x := hcomp.derivWithin hxs
    have h2 : derivWithin (fun t : ℝ => F x * F t) (Set.Ici 0) 0 = F x * c :=
      hconst.derivWithin hxs
    have hval : derivWithin F (Set.Ici 0) x = F x * c := by
      rw [← h1, hcongr, h2]
    simpa [hval] using (hdiff x hx).hasDerivWithinAt
  -- Step 2: `P Ω = F Ω * exp (Ω * (-c))` has vanishing right derivative.
  set P : ℝ → ℂ := F * fun Ω : ℝ => Complex.exp ((Ω : ℂ) * (-c)) with hPdef
  have hP : ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt P 0 (Set.Ici 0) x := by
    intro x hx
    have hE : HasDerivWithinAt (fun Ω : ℝ => Complex.exp ((Ω : ℂ) * (-c)))
        (Complex.exp ((x : ℂ) * (-c)) * (-c)) (Set.Ici 0) x := by
      have hinner : HasDerivAt (fun Ω : ℝ => (Ω : ℂ) * (-c)) (-c) x := by
        have := (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (-c)
        simpa using this
      exact ((Complex.hasDerivAt_exp ((x : ℂ) * (-c))).comp x hinner).hasDerivWithinAt
    have h := (hderiv x hx).mul hE
    have hzero : (F x * c) * Complex.exp ((x : ℂ) * (-c)) +
        F x * (Complex.exp ((x : ℂ) * (-c)) * (-c)) = 0 := by ring
    rw [hzero] at h
    simpa [hPdef] using h
  -- Step 3: `P` is constant on the ray by the mean value theorem.
  have hPconst : P Ω = 1 := by
    have hdiffP : DifferentiableOn ℝ P (Set.Ici 0) := fun x hx => (hP x hx).differentiableWithinAt
    have hzeroP : ∀ x ∈ Set.Ici (0 : ℝ), fderivWithin ℝ P (Set.Ici 0) x = 0 := by
      intro x hx
      have hd : derivWithin P (Set.Ici 0) x = 0 :=
        (hP x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)
      rw [← toSpanSingleton_derivWithin, hd]
      exact ContinuousLinearMap.toSpanSingleton_zero ℝ
    have h := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      hdiffP hzeroP hΩ Set.self_mem_Ici
    rw [h]
    simp [hPdef, hF0]
  -- Step 4: solve for `F Ω`.
  have hPΩ : F Ω * Complex.exp ((Ω : ℂ) * (-c)) = 1 := by
    simpa [hPdef, Pi.mul_apply] using hPconst
  have hexp : Complex.exp ((Ω : ℂ) * (-c)) * Complex.exp ((Ω : ℂ) * c) = 1 := by
    rw [← Complex.exp_add]
    have : (Ω : ℂ) * (-c) + (Ω : ℂ) * c = 0 := by ring
    rw [this, Complex.exp_zero]
  calc F Ω = F Ω * (Complex.exp ((Ω : ℂ) * (-c)) * Complex.exp ((Ω : ℂ) * c)) := by
        rw [hexp, mul_one]
    _ = (F Ω * Complex.exp ((Ω : ℂ) * (-c))) * Complex.exp ((Ω : ℂ) * c) := by ring
    _ = 1 * Complex.exp ((Ω : ℂ) * c) := by rw [hPΩ]
    _ = Complex.exp ((Ω : ℂ) * c) := one_mul _

/-- **Zero-volume normalization of the generating function.** Assuming the initial
condition `g(n, 0) = δ_{n0}` — which is *not* implied by subvolume convolution plus
absolute summability, see `genFun_zero_needs_normalization` — the generating function
takes the value `G(φ, 0) = 1`. -/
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

/-- The **classification function** `h(φ)` of the Fourier generating function: the
one-sided volume derivative `∂_Ω G(φ, Ω)` at `Ω = 0`. This is the object that
`genFun_exp_form` identifies as the exponent of `G`, and `genFunH_even_of_parity`
shows to be even in `φ`. -/
noncomputable def genFunH (g : ℤ → ℝ → ℝ) (φ : ℝ) : ℂ :=
  derivWithin (fun Ω : ℝ => genFun g φ Ω) (Set.Ici 0) 0

/-- **Exponential form of the generating function.** If `Ω ↦ G(φ, Ω)` is
differentiable on the ray `Ω ≥ 0`, then `G(φ, Ω) = exp(Ω h(φ))` with
`h(φ) = ∂_Ω G(φ, Ω)|_{Ω=0}`. This is the closed form whose modified-Bessel
specialization is `Ai:2022htq#EQ-02`. -/
theorem genFun_exp_form (g : ℤ → ℝ → ℝ) (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hnorm : ∀ n : ℤ, g n 0 = if n = 0 then 1 else 0) (φ : ℝ)
    (hreg : ∀ Ω : ℝ, 0 ≤ Ω →
      DifferentiableWithinAt ℝ (fun Ω : ℝ => genFun g φ Ω) (Set.Ici 0) Ω)
    {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    genFun g φ Ω = Complex.exp ((Ω : ℂ) * genFunH g φ) :=
  eq_exp_of_mul (F := fun Ω : ℝ => genFun g φ Ω)
    (fun a b ha hb => genFun_add (Ω₁ := a) (Ω₂ := b) g hconv hsum φ ha hb)
    (genFun_zero g hnorm φ) hreg Ω hΩ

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

/-- **Evenness of the generating function in `φ` under sector parity.** Parity lets
the Fourier series be reindexed by `n ↦ -n`, so `G(-φ, Ω) = G(φ, Ω)`. -/
theorem genFun_even_of_parity (g : ℤ → ℝ → ℝ) (hpar : ∀ n Ω, g (-n) Ω = g n Ω)
    (φ Ω : ℝ) : genFun g (-φ) Ω = genFun g φ Ω := by
  rw [genFun]
  rw [← Equiv.tsum_eq (Equiv.neg ℤ) (fun n : ℤ =>
    (g n Ω : ℂ) * Complex.exp (Complex.I * (n : ℂ) * ((-φ : ℝ) : ℂ)))]
  rw [genFun]
  apply tsum_congr
  intro n
  simp only [Equiv.neg_apply, hpar n Ω]
  congr 2
  push_cast
  ring

/-- **Reality of the generating function under sector parity.** Combining
`genFun_neg` with `genFun_even_of_parity` shows that `G(φ, Ω)` is fixed by complex
conjugation, i.e. the `φ`-Fourier series is a cosine series. -/
theorem genFun_im_eq_zero_of_parity (g : ℤ → ℝ → ℝ) (hpar : ∀ n Ω, g (-n) Ω = g n Ω)
    (φ Ω : ℝ) : (genFun g φ Ω).im = 0 := by
  have h1 : genFun g φ Ω = (starRingEnd ℂ) (genFun g φ Ω) := by
    rw [← genFun_neg g φ Ω, genFun_even_of_parity g hpar]
  have := congrArg Complex.im h1
  simp only [Complex.conj_im] at this
  linarith

/-- **Evenness of the classification function `h`.** Under sector parity,
`h(-φ) = h(φ)`: the exponent of the generating function is an even function of the
phase. No differentiability hypothesis is needed, since the generating functions
themselves agree. -/
theorem genFunH_even_of_parity (g : ℤ → ℝ → ℝ) (hpar : ∀ n Ω, g (-n) Ω = g n Ω) (φ : ℝ) :
    genFunH g (-φ) = genFunH g φ := by
  rw [genFunH, genFunH]
  rw [show (fun Ω : ℝ => genFun g (-φ) Ω) = (fun Ω : ℝ => genFun g φ Ω) from
    funext (genFun_even_of_parity g hpar φ)]

/-- **Reality of the classification function `h`.** Under sector parity and
right-differentiability of `Ω ↦ G(φ, Ω)` at `Ω = 0`, the exponent `h(φ)` is real
(its imaginary part vanishes). The proof composes the derivative with the real
linear functional `Complex.imCLM` and uses the pointwise reality of `G`
(`genFun_im_eq_zero_of_parity`): the composed function is identically zero on the
ray, so its derivative vanishes. -/
theorem genFunH_im_eq_zero_of_parity (g : ℤ → ℝ → ℝ) (hpar : ∀ n Ω, g (-n) Ω = g n Ω)
    (φ : ℝ)
    (hreg : DifferentiableWithinAt ℝ (fun Ω : ℝ => genFun g φ Ω) (Set.Ici 0) 0) :
    (genFunH g φ).im = 0 := by
  have hxs : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 :=
    uniqueDiffOn_Ici 0 0 Set.self_mem_Ici
  have hcomp : HasDerivWithinAt (fun Ω : ℝ => (genFun g φ Ω).im) (genFunH g φ).im
      (Set.Ici 0) 0 := by
    have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt (x := 0)
      hreg.hasDerivWithinAt
    convert h2 using 1
    · funext Ω
      rfl
    · rw [Complex.imCLM_apply, genFunH]
  have hd0 : derivWithin (fun Ω : ℝ => (genFun g φ Ω).im) (Set.Ici 0) 0 = 0 := by
    have hcongr : derivWithin (fun Ω : ℝ => (genFun g φ Ω).im) (Set.Ici 0) 0 =
        derivWithin (fun _ : ℝ => (0 : ℝ)) (Set.Ici 0) 0 :=
      derivWithin_congr (fun Ω _ => genFun_im_eq_zero_of_parity g hpar φ Ω)
        (genFun_im_eq_zero_of_parity g hpar φ 0)
    rw [hcongr]
    simp
  rw [← hcomp.derivWithin hxs]
  exact hd0

/-- **Hermitian reality of `h`.** The classification function is fixed by complex
conjugation under sector parity, i.e. `conj (h φ) = h φ`. -/
theorem genFunH_conj_eq_self (g : ℤ → ℝ → ℝ) (hpar : ∀ n Ω, g (-n) Ω = g n Ω) (φ : ℝ)
    (hreg : DifferentiableWithinAt ℝ (fun Ω : ℝ => genFun g φ Ω) (Set.Ici 0) 0) :
    (starRingEnd ℂ) (genFunH g φ) = genFunH g φ := by
  have him := genFunH_im_eq_zero_of_parity g hpar φ hreg
  apply Complex.ext
  · simp
  · simp [Complex.conj_im, him]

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

/-- The identically-zero sector family. It satisfies the subvolume convolution law and has
absolutely summable slices, but it violates the zero-volume normalization and therefore has
`G(φ, 0) = 0`. This is the witness that the normalization is an **independent** hypothesis of
`genFun_zero`, not a consequence of convolution plus absolute summability. -/
def zeroModel : ℤ → ℝ → ℝ := fun _ _ => 0

/-- The zero family satisfies subvolume convolution. -/
theorem zeroModel_convolution : SubvolumeConvolution zeroModel where
  summable _ _ _ _ _ := by simp [zeroModel]
  convolution _ _ _ _ _ := by simp [zeroModel]

/-- **The volume-zero value is an extra hypothesis.** Convolution plus absolute slice
summability do *not* give `G(φ, 0) = 1`: `zeroModel` satisfies both yet has `G(0, 0) = 0`.
What `genFun_zero` assumes is the initial condition `g(n, 0) = δ_{n0}`. -/
theorem genFun_zero_needs_normalization :
    SubvolumeConvolution zeroModel ∧
      (∀ Ω : ℝ, Summable fun n : ℤ => ‖zeroModel n Ω‖) ∧
      genFun zeroModel 0 0 ≠ 1 := by
  refine ⟨zeroModel_convolution, fun Ω => ?_, ?_⟩
  · simp [zeroModel]
  · simp [genFun, zeroModel]

/-- A "pulse" sector family: all of the weight is concentrated at zero volume. -/
def pulse (n : ℤ) (Ω : ℝ) : ℝ := if Ω = 0 then (if n = 0 then 1 else 0) else 0

/-- The pulse family satisfies subvolume convolution. -/
theorem pulse_convolution : SubvolumeConvolution pulse where
  summable n s t _ _ := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    have hk' : k ≠ 0 := by simpa using hk
    simp [pulse, hk']
  convolution n s t hs ht := by
    rw [tsum_eq_single (0 : ℤ)]
    · by_cases hs' : s = 0 <;> by_cases ht' : t = 0 <;>
        simp [pulse, add_eq_zero_iff_of_nonneg hs ht, hs', ht']
    · intro k hk
      simp [pulse, hk]

/-- **The support bound gives diagonality, not an exponential neutral weight.** The pulse
family satisfies subvolume convolution, sector parity, the zero-volume normalization, the
support bound `1 < |n| → g n Ω = 0`, and absolute slice summability — yet at volume `1` its
generating function vanishes, so it is `exp c` for no `c : ℂ`. Hence the constant-exponent
form of `diagModel_genFun` comes from *choosing* the neutral weight `g 0 Ω = e^{cΩ}`, not
from the rigidity theorem `eq_zero_of_finite_support`. -/
theorem support_bound_not_exponential :
    SubvolumeConvolution pulse ∧
      (∀ n : ℤ, pulse n 0 = if n = 0 then 1 else 0) ∧
      (∀ (n : ℤ) (Ω : ℝ), pulse (-n) Ω = pulse n Ω) ∧
      (∀ (n : ℤ) (Ω : ℝ), 1 < |n| → pulse n Ω = 0) ∧
      (∀ Ω : ℝ, Summable fun n : ℤ => ‖pulse n Ω‖) ∧
      (∀ c : ℂ, genFun pulse 0 1 ≠ Complex.exp c) := by
  refine ⟨pulse_convolution, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; simp [pulse]
  · intro n Ω; simp [pulse]
  · intro n Ω hn
    have hn' : n ≠ 0 := by
      intro h; rw [h] at hn; simp at hn
    simp [pulse, hn']
  · intro Ω
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn' : n ≠ 0 := by simpa using hn
    simp [pulse, hn']
  · intro c
    simpa [genFun, pulse] using (Complex.exp_ne_zero c).symm

/-- `exp (i π/2) = i`. -/
lemma exp_I_mul_pi_div_two : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring

/-- `exp (-i π/2) = -i`. -/
lemma exp_I_mul_neg_pi_div_two :
    Complex.exp (Complex.I * (-((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
  have h : Complex.I * (-((Real.pi / 2 : ℝ) : ℂ)) =
      -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by ring
  rw [h, Complex.exp_neg, exp_I_mul_pi_div_two, Complex.inv_I]

/-- `exp (i φ) + exp (-i φ) = 2 cos φ` for real `φ`. -/
lemma exp_add_exp_neg (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (Complex.I * (-(φ : ℂ))) =
      2 * (Real.cos φ : ℂ) := by
  rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I from mul_comm _ _]
  rw [show Complex.I * (-(φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- **First-harmonic classification.** A function of the shape
`h φ = A e^{iφ} + B e^{-iφ}` that is real and even is necessarily of the printed
single-harmonic form `h φ = 2β cos φ` with `β = Re A`. The two-mode
representation is a hypothesis here. Applying this lemma to the generator
gives the cosine exponent in `genFun_exp_form_cos`. Recovering the sector
coefficients of `Ai:2022htq#EQ-02` requires a separate Fourier inversion. -/
theorem first_harmonic_eq_two_beta_cos (h : ℝ → ℂ) (A B : ℂ)
    (hform : ∀ φ : ℝ, h φ = A * Complex.exp (Complex.I * (φ : ℂ)) +
      B * Complex.exp (Complex.I * (-(φ : ℂ))))
    (hreal : ∀ φ : ℝ, (starRingEnd ℂ) (h φ) = h φ)
    (heven : ∀ φ : ℝ, h (-φ) = h φ) :
    ∃ β : ℝ, ∀ φ : ℝ, h φ = 2 * (β : ℂ) * (Real.cos φ : ℂ) := by
  -- Evenness forces `A = B`.
  have hAB : A = B := by
    have e1 := hform (Real.pi / 2)
    have e2 := hform (-(Real.pi / 2))
    have ee := heven (Real.pi / 2)
    simp only [Complex.ofReal_neg, neg_neg] at e1 e2
    rw [e1, e2, exp_I_mul_pi_div_two, exp_I_mul_neg_pi_div_two] at ee
    have hkey : (A - B) * (2 * Complex.I) = 0 := by linear_combination -ee
    have hI : (2 * Complex.I : ℂ) ≠ 0 := by
      simp [Complex.ext_iff]
    have hzero : A - B = 0 := by
      rcases mul_eq_zero.mp hkey with h | h
      · exact h
      · exact absurd h hI
    exact sub_eq_zero.mp hzero
  -- Reality forces `A` to be real.
  have hAconj : (starRingEnd ℂ) A = A := by
    have hr : (starRingEnd ℂ) B = B := by
      have h0 := hform 0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_zero] at h0
      have hr := hreal 0
      rw [h0, hAB] at hr
      rw [map_add] at hr
      have h2 : (2 : ℂ) * (starRingEnd ℂ) B = 2 * B := by
        rw [two_mul, two_mul]; exact hr
      exact mul_left_cancel₀ two_ne_zero h2
    rw [hAB]
    exact hr
  have hAre : A = (A.re : ℂ) := (Complex.conj_eq_iff_re.mp hAconj).symm
  refine ⟨A.re, fun φ => ?_⟩
  have hB : B = (A.re : ℂ) := by
    rw [← hAB]
    exact hAre
  rw [hform φ, hAre, hB]
  simp only [Complex.ofReal_re]
  linear_combination (↑A.re) * exp_add_exp_neg φ

/-- **Sufficient condition for the cosine generating function.** Assume
(i) subvolume convolution, absolute slice summability,
the zero-volume normalization and sector parity, (ii) differentiability of
`Ω ↦ G(φ, Ω)` within the nonnegative ray at every point for every phase `φ`
(the right derivative at zero), and (iii) that the volume derivative
`h(φ) = ∂_Ω G(φ, Ω)|_{Ω=0}` is a **pure first harmonic**,
`h(φ) = A e^{iφ} + B e^{-iφ}`. Then there is a real `β` with
`G(φ, Ω) = exp(2 β Ω cos φ)` for all `Ω ≥ 0` — i.e. the generating function is the
one whose Bessel expansion reproduces `Ai:2022htq#EQ-02`.

The theorem takes hypothesis (iii) as input. The paper's `eq:Ansatz0`
(`ĝ_Δn(Ω) = Ω^{|Δn|} f_{|Δn|}(Ω²)`, `f_{|Δn|}(0) ≠ 0`) combined with term-wise
differentiation in `Ω` at `Ω = 0` produces it, with both coefficients equal to
`f_1(0)` in the paper's notation.
Hypothesis (iii) already excludes a constant offset and higher modes.
The lemma `first_harmonic_eq_two_beta_cos` uses reality and evenness to
identify the two coefficients with the same real number. -/
theorem genFun_exp_form_cos (g : ℤ → ℝ → ℝ) (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hnorm : ∀ n : ℤ, g n 0 = if n = 0 then 1 else 0)
    (hpar : ∀ n Ω, g (-n) Ω = g n Ω)
    (hreg : ∀ (φ Ω : ℝ), 0 ≤ Ω →
      DifferentiableWithinAt ℝ (fun Ω : ℝ => genFun g φ Ω) (Set.Ici 0) Ω)
    (A B : ℂ)
    (hform : ∀ φ : ℝ, genFunH g φ = A * Complex.exp (Complex.I * (φ : ℂ)) +
      B * Complex.exp (Complex.I * (-(φ : ℂ)))) :
    ∃ β : ℝ, ∀ (φ Ω : ℝ), 0 ≤ Ω →
      genFun g φ Ω = Complex.exp ((Ω : ℂ) * 2 * (β : ℂ) * (Real.cos φ : ℂ)) := by
  have hreal : ∀ φ : ℝ, (starRingEnd ℂ) (genFunH g φ) = genFunH g φ :=
    fun φ => genFunH_conj_eq_self g hpar φ (hreg φ 0 le_rfl)
  have heven : ∀ φ : ℝ, genFunH g (-φ) = genFunH g φ := genFunH_even_of_parity g hpar
  obtain ⟨β, hβ⟩ := first_harmonic_eq_two_beta_cos (fun φ => genFunH g φ) A B hform
    hreal heven
  refine ⟨β, fun φ Ω hΩ => ?_⟩
  rw [genFun_exp_form g hconv hsum hnorm φ (fun Ω hΩ => hreg φ Ω hΩ) hΩ, hβ φ]
  ring_nf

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
