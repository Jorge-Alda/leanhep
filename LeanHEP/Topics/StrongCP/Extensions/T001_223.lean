/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Arsinh
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_206

/-!
# Kinetic Gaussian on a periodic lattice

In a real orthonormal basis of the periodic Laplacian, write `a = λ + m²`.
A mode of the unrestricted flux has coupling `b = g`; the constrained
constant flux coordinate is removed. The other modes agree. The two real
coordinates in a conjugate Fourier pair have the same eigenvalue. With the
unitary Fourier convention their variance is the covariance of opposite
momenta. Unit lattice spacing is used for the nearest-neighbour boxes. In dimension
`d+1`, the axial separation is held fixed while all periods grow together.
The exponential rate of the limiting scalar covariance is then obtained by
sending the axial separation to infinity. For a general periodic geometry
the scalar multiplier depends on its actual Laplacian eigenvalues.

For nonzero bare mass, the restriction adds the constant
`g²/[V m²(m²+g²)]` to the scalar covariance. Subtracting the uniform flux
mode changes the susceptibility of a nonempty window by
`−(|W|/V) m²/(m²+g²)`, with both insertions summed. The unrestricted
window itself depends on its geometry. For `m²+g² > 0` its large-window limit equals the
zero-momentum response when its indicator has vanishing Dirichlet energy
per window site. The constrained local limit additionally uses a vanishing
occupied volume fraction. At zero bare mass the constrained constant scalar
has no normalized expectation; the unrestricted scalar with nonzero coupling
has a well-defined flux-first integral.

The source comparison is with Ai:2024cnp (arXiv:2404.16026v2),
cpconservation.tex L1044, L1104. This extension concerns a finite Gaussian
lattice model. The continuum QCD mass and Ward identities require additional input.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_223

noncomputable section

open MeasureTheory Filter Topology
open Complex (I)
open LeanHEP.Topics.StrongCP.Extensions.T001_206

/-- Laplace transform in one real normal coordinate of each field. The inner
flux integral is taken first, including when the bare uniform scalar is flat. -/
def modeZ (a b : ℝ) (s t : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(a : ℂ) / 2 * (x : ℂ)^2 + s * x) *
    ∫ y : ℝ, Complex.exp (-(1/2 : ℂ) * (y : ℂ)^2 + (t - I * b * x) * y)

/-- The Gaussian integral with arbitrary complex sources. This also applies
when `a = 0` and `b ≠ 0` with the stated order of integration. -/
theorem modeZ_eval (a b : ℝ) (h : 0 < a + b^2) (s t : ℂ) :
    modeZ a b s t =
      (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi / (a + b^2)) : ℝ) *
      Complex.exp (t^2/2 + (s - I*b*t)^2/(2*(a+b^2))) := by
  let c : ℂ := Real.sqrt (2 * Real.pi)
  have hy (x : ℝ) :
      (∫ y : ℝ, Complex.exp (-(1/2 : ℂ) * (y : ℂ)^2 + (t - I * b * x) * y)) =
        c * Complex.exp ((t - I*b*x)^2/2) := by
    convert integral_cexp_neg_real_mul_sq_add (by norm_num : (0:ℝ) < 1/2) (t-I*b*x) using 1 <;>
      norm_num [c, div_eq_mul_inv, mul_comm]
  have hx (x : ℝ) :
      Complex.exp (-(a : ℂ)/2 * (x:ℂ)^2 + s*x) *
        (c * Complex.exp ((t-I*b*x)^2/2)) =
      (c * Complex.exp (t^2/2)) *
        Complex.exp (-(((a+b^2)/2 : ℝ):ℂ) * (x:ℂ)^2 + (s-I*b*t)*x) := by
    rw [mul_left_comm, ← Complex.exp_add, mul_assoc c, ← Complex.exp_add]
    congr 2
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  unfold modeZ
  simp_rw [hy, hx]
  rw [integral_const_mul, integral_cexp_neg_real_mul_sq_add (half_pos h)]
  have hp : Real.pi / ((a+b^2)/2) = 2*Real.pi/(a+b^2) := by field_simp [h.ne']
  rw [hp, Complex.exp_add]
  push_cast
  dsimp [c]
  have hc : (4 : ℂ) * (((a:ℂ)+b^2)/2) = 2*((a:ℂ)+b^2) := by ring
  rw [hc]
  ring

/-- For `a+b² > 0`, this quadratic form gives the second cumulant in
the source direction `(s,t)`. Its matrix contains the scalar and flux
propagators on the diagonal and the mixed covariance off diagonal. The
coefficient of `z²` in the logarithm of the normalized transform is half this form. -/
def quadraticResponse (a b : ℝ) (s t : ℂ) : ℂ :=
  (s^2 - 2*I*b*s*t + a*t^2)/(a+b^2)

/-- The normalized source transform generates the connected two-point
functions. The partition function is nonzero throughout this domain. -/
theorem mode_response (a b : ℝ) (h : 0 < a + b^2) (s t z : ℂ) :
    modeZ a b 0 0 ≠ 0 ∧
    modeZ a b (z*s) (z*t) / modeZ a b 0 0 =
      Complex.exp (z^2/2 * quadraticResponse a b s t) := by
  have hc : (a:ℂ) + b^2 ≠ 0 := by exact_mod_cast h.ne'
  have hn : (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi / (a+b^2)) : ℝ) ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))).ne'
  rw [modeZ_eval a b h 0 0, modeZ_eval a b h]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_div, add_zero,
    Complex.exp_zero, mul_one]
  have hn' := Complex.ofReal_ne_zero.mpr hn
  refine ⟨hn', ?_⟩
  rw [mul_div_cancel_left₀ _ hn']
  congr 1
  unfold quadraticResponse
  field_simp [hc]
  ring_nf
  simp [Complex.I_sq]

/-- Second derivative at zero of the normalized one-mode source transform.
The first derivative vanishes by parity. -/
theorem mode_second_cumulant (a b : ℝ) (h : 0 < a+b^2) (s t : ℂ) :
    let F := fun z : ℂ => modeZ a b (z*s) (z*t) / modeZ a b 0 0
    deriv F 0 = 0 ∧ deriv (deriv F) 0 = quadraticResponse a b s t := by
  let C := quadraticResponse a b s t
  have e : (fun z : ℂ => modeZ a b (z*s) (z*t) / modeZ a b 0 0) =
      fun z => Complex.exp (z^2/2*C) := funext fun z => (mode_response a b h s t z).2
  have d (z : ℂ) : HasDerivAt (fun u : ℂ => Complex.exp (u^2/2*C))
      (Complex.exp (z^2/2*C) * (2*z/2*C)) z := by
    simpa using ((((hasDerivAt_id z).pow 2).div_const 2).mul_const C).cexp
  dsimp only
  rw [e, d 0 |>.deriv, funext fun z => (d z).deriv]
  constructor
  · simp
  · have hlin := (((hasDerivAt_id (0:ℂ)).const_mul 2).div_const 2).mul_const C
    simpa [C, Pi.mul_def] using ((d 0).mul hlin).deriv


/-- For an allowed flux mode the responses are read off from the normalized
Gaussian source transform. A missing flux coordinate amounts to setting both
its coupling and its source to zero; its dummy Gaussian factor cancels. -/
theorem fourier_propagators (a g : ℝ) (s t : ℂ) (ha : 0 < a) :
    quadraticResponse a g s t =
      (1/((a:ℂ)+g^2))*s^2 + 2*(-I*g/((a:ℂ)+g^2))*s*t +
        (1-(g:ℂ)^2/(a+g^2))*t^2 ∧
    quadraticResponse a 0 s 0 = (1/(a:ℂ))*s^2 := by
  have hag : 0 < a+g^2 := by positivity
  have hc : (a:ℂ)+g^2 ≠ 0 := by exact_mod_cast hag.ne'
  constructor
  · unfold quadraticResponse
    field_simp [hc]
    ring
  · simp [quadraticResponse, div_eq_mul_inv, mul_comm]

/-- A massless constrained uniform scalar has a constant marginal, which cannot
be normalized on the real line. The unrestricted mode at nonzero coupling
has a nonzero flux-first partition function. For `m = g = 0` both are flat. -/
theorem uniform_massless (g : ℝ) (hg : g ≠ 0) :
    modeZ 0 g 0 0 ≠ 0 ∧ ¬ Integrable (fun _ : ℝ => (1 : ℝ)) volume := by
  constructor
  · exact (mode_response 0 g (by simpa using sq_pos_of_ne_zero hg) 0 0 0).1
  · simp [integrable_const_iff, not_isFiniteMeasure_iff]

/-- At zero bare mass the uniform mode of the unrestricted action is not
absolutely integrable as a joint complex density, for any real coupling.
The nonzero flux-first normalization for nonzero coupling is an iterated integral. -/
theorem massless_joint (g : ℝ) :
    ¬ Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-((p.2:ℂ)^2)/2 - I*g*p.1*p.2)) (volume.prod volume) := by
  intro hi
  have H := ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).2
  have e (x y : ℝ) :
      ‖Complex.exp (-((y:ℂ)^2)/2-I*g*x*y)‖ = Real.exp (-(1/2:ℝ)*y^2) := by
    rw [Complex.norm_exp]
    congr 1
    have rr : -(y:ℂ)^2/2 = ((-(1/2:ℝ)*y^2 : ℝ) : ℂ) := by push_cast; ring
    rw [rr]
    simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow]
  simp_rw [e, integral_gaussian] at H
  have hpos : 0 < Real.sqrt (Real.pi/(1/2:ℝ)) := Real.sqrt_pos.mpr (by positivity)
  exact (not_isFiniteMeasure_iff.mpr Real.volume_univ)
    ((integrable_const_iff_isFiniteMeasure hpos.ne').mp H)

/-- Real orthonormal eigenbasis on a nonempty finite lattice. The normalized
constant column corresponds to the uniform momentum; a complex conjugate pair
can be written as two real standing waves. `kinetic` uses the nonnegative
Laplacian convention. -/
structure Modes (V : ℕ) where
  zero : Fin V
  U : Fin V → Fin V → ℝ
  lam : Fin V → ℝ
  kinetic : Fin V → Fin V → ℝ
  nonneg : ∀ k, 0 ≤ lam k
  zero_eigenvalue : lam zero = 0
  uniform : ∀ x, U x zero = (Real.sqrt V)⁻¹
  orthogonal : ∀ x y, ∑ k, U x k * U y k = if x=y then 1 else 0
  orthogonal_cols : ∀ k l, ∑ x, U x k * U x l = if k=l then 1 else 0
  eigen : ∀ x k, ∑ y, kinetic x y * U y k = lam k * U x k

namespace Modes

variable {V : ℕ} (B : Modes V)

include B in
theorem volume_pos : (0:ℝ) < V := by exact_mod_cast Nat.zero_lt_of_lt B.zero.isLt

/-- Kernel of a scalar Fourier multiplier in this orthonormal basis. -/
def kernel (f : Fin V → ℝ) (x y : Fin V) : ℝ := ∑ k, B.U x k * B.U y k * f k

theorem kernel_sub (f h : Fin V → ℝ) (x y : Fin V) :
    B.kernel f x y - B.kernel h x y = B.kernel (fun k => f k - h k) x y := by
  simp [kernel, mul_sub, Finset.sum_sub_distrib]

/-- Changing only the normalized constant eigenvalue adds the same entry
at every pair of sites. -/
theorem zero_mode_correction (f : Fin V → ℝ) (c : ℝ) (x y : Fin V) :
    B.kernel (fun k => if k = B.zero then c else f k) x y =
      B.kernel f x y + (c - f B.zero)/V := by
  apply sub_eq_iff_eq_add'.mp
  rw [B.kernel_sub]
  have term (k : Fin V) : B.U x k * B.U y k *
      ((if k=B.zero then c else f k) - f k) =
        if k=B.zero then B.U x B.zero * B.U y B.zero * (c-f B.zero) else 0 := by
    split_ifs with h
    · subst k; rfl
    · ring
  simp only [kernel, term, Finset.sum_ite_eq', Finset.mem_univ, ite_true, B.uniform]
  rw [← mul_inv_rev, Real.mul_self_sqrt B.volume_pos.le]
  ring

/-- Scalar and flux multipliers on an unrestricted mode with `ell+m²+g² > 0`. The scalar `m`
is the bare mass; `ell` is the lattice Laplacian eigenvalue. -/
def scalar (m g ell : ℝ) := 1/(ell+m^2+g^2)
def flux (m g ell : ℝ) := (ell+m^2)/(ell+m^2+g^2)

/-- For `m ≠ 0` the restricted scalar propagator is `1/m²` on the uniform momentum and
unchanged elsewhere; the restricted flux propagator is zero there. These are
the inverse Fourier transforms, including the contact term in the flux. -/
theorem position_propagators (m g : ℝ) (hm : m ≠ 0) (x y : Fin V) :
    let G := B.kernel (fun k => scalar m g (B.lam k)) x y
    let Q := B.kernel (fun k => flux m g (B.lam k)) x y
    let M2 := m^2+g^2
    B.kernel (fun k => if k=B.zero then 1/m^2 else scalar m g (B.lam k)) x y =
      G + g^2/(V*m^2*M2) ∧
    Q = (if x=y then 1 else 0) - g^2*G ∧
    B.kernel (fun k => if k=B.zero then 0 else flux m g (B.lam k)) x y =
      Q - (m^2/M2)/V := by
  have hM : 0 < m^2+g^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hm) (sq_nonneg _)
  have hden (k : Fin V) : 0 < B.lam k + m^2+g^2 := by linarith [B.nonneg k]
  dsimp only
  constructor
  · rw [B.zero_mode_correction, B.zero_eigenvalue]
    unfold scalar
    rw [zero_add]
    field_simp [B.volume_pos.ne', pow_ne_zero 2 hm, hM.ne']
    ring
  constructor
  · rw [← B.orthogonal x y, kernel, kernel, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold scalar flux
    field_simp [(hden k).ne']
    ring
  · rw [B.zero_mode_correction, B.zero_eigenvalue]
    simp [flux, sub_eq_add_neg, neg_div]

/-- Nonempty window, with both insertions summed and divided by its site count. -/
def window (W : Finset (Fin V)) (K : Fin V → Fin V → ℝ) : ℝ :=
  (∑ x ∈ W, ∑ y ∈ W, K x y) / W.card

theorem window_add_const (W : Finset (Fin V)) (hW : W.Nonempty)
    (K : Fin V → Fin V → ℝ) (c : ℝ) :
    window W (fun x y => K x y + c) = window W K + W.card*c := by
  have hcard : (W.card:ℝ) ≠ 0 := by exact_mod_cast hW.card_ne_zero
  simp only [window, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard]

/-- For `m ≠ 0` and a nonempty window, the flux
restriction subtracts the zero-momentum susceptibility times `|W|/V`. -/
theorem window_susceptibility (m g : ℝ) (hm : m ≠ 0) (W : Finset (Fin V))
    (hW : W.Nonempty) :
    window W (B.kernel fun k => if k=B.zero then 0 else flux m g (B.lam k)) =
    window W (B.kernel fun k => flux m g (B.lam k)) -
      (W.card/V)*(m^2/(m^2+g^2)) := by
  have e := funext₂ fun x y => (B.position_propagators m g hm x y).2.2
  rw [e]
  simp only [sub_eq_add_neg, window_add_const W hW]
  ring

/-- Squared Fourier coefficients of the window indicator divided by its size. -/
def windowWeight (W : Finset (Fin V)) (k : Fin V) : ℝ :=
  (∑ x ∈ W, B.U x k)^2/W.card

theorem window_spectral (W : Finset (Fin V)) (f : Fin V → ℝ) :
    window W (B.kernel f) = ∑ k, B.windowWeight W k * f k := by
  let c := fun k => ∑ x ∈ W, B.U x k
  have row (x : Fin V) :
      ∑ y ∈ W, B.kernel f x y = ∑ k, B.U x k*c k*f k := by
    unfold kernel
    rw [Finset.sum_comm]
    simp [c, Finset.mul_sum, Finset.sum_mul]
  simp only [window, row]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [← Finset.sum_mul, windowWeight, c]
  ring

/-- The window spanning the whole lattice projects onto the normalized
constant eigenfunction. -/
theorem full_susceptibility (f : Fin V → ℝ) :
    window Finset.univ (B.kernel f) = f B.zero := by
  have hcol (k : Fin V) :
      ∑ x, B.U x k = (if k=B.zero then Real.sqrt V else 0) := by
    have hc := B.orthogonal_cols k B.zero
    simp_rw [B.uniform, ← Finset.sum_mul] at hc
    have hs := (Real.sqrt_pos.mpr B.volume_pos).ne'
    split_ifs at hc ⊢ with h
    · exact (eq_div_iff (inv_ne_zero hs)).mpr hc |>.trans (by simp)
    · exact (mul_eq_zero.mp hc).resolve_right (inv_ne_zero hs)
  rw [B.window_spectral]
  simp only [windowWeight, hcol, Finset.card_univ, Fintype.card_fin]
  simp [ite_pow, ite_div, ite_mul, Real.sq_sqrt B.volume_pos.le, B.volume_pos.ne']

end Modes


namespace Modes
variable {V : ℕ} (B : Modes V)

/-- For a nonempty window the normalized weights sum to one by completeness. -/
theorem sum_windowWeight (W : Finset (Fin V)) (hW : W.Nonempty) :
    ∑ k, B.windowWeight W k = 1 := by
  have hw : (W.card:ℝ) ≠ 0 := by exact_mod_cast hW.card_ne_zero
  have e := B.window_spectral W (fun _ => 1)
  simp only [mul_one] at e
  rw [← e]
  simp [window, kernel, B.orthogonal, hw]

/-- Spectral reconstruction of the Laplacian. Its window average is the
Dirichlet energy of the indicator per site (cut-edge count per site for a
unit nearest-neighbour graph). -/
theorem kernel_eigenvalues (x y : Fin V) : B.kernel B.lam x y = B.kinetic x y := by
  have term (k : Fin V) :
      B.U x k*B.U y k*B.lam k = ∑ z, B.kinetic x z*(B.U z k*B.U y k) := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, B.eigen]
    ring
  simp only [kernel, term]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, B.orthogonal, mul_ite]

/-- For `m²+g² > 0` the uniform flux susceptibility bounds the unrestricted
average of a nonempty window from below. Its boundary energy per site
controls the error. -/
theorem local_bounds (m g : ℝ) (hshift : 0 < m^2+g^2) (W : Finset (Fin V)) (hW : W.Nonempty) :
    let M2 := m^2+g^2
    let chi := window W (B.kernel fun k => flux m g (B.lam k))
    m^2/M2 ≤ chi ∧ chi ≤ m^2/M2 + (g^2/M2^2)*window W B.kinetic := by
  let A := m^2+g^2
  have hA : 0 < A := hshift
  have he (l : ℝ) (hl : 0 ≤ l) :
      flux m g l - m^2/A = (g^2/A)*(l/(l+A)) := by
    have hh : 0 < l+m^2+g^2 := by dsimp [A] at hA; linarith
    have hh' : 0 < l+A := by linarith
    unfold flux
    field_simp [hh.ne', hh'.ne', hA.ne']
    dsimp [A]
    ring
  have bounds (l : ℝ) (hl : 0 ≤ l) :
      m^2/A ≤ flux m g l ∧ flux m g l ≤ m^2/A+(g^2/A^2)*l := by
    have e := he l hl
    have q : 0 ≤ g^2/A := by positivity
    have p : 0 ≤ l/(l+A) := by positivity
    have d := div_le_div_of_nonneg_left hl hA (by linarith : A ≤ l+A)
    have u := mul_le_mul_of_nonneg_left d q
    constructor
    · linarith [mul_nonneg q p]
    · have hfac : g^2/A*(l/A) = g^2/A^2*l := by field_simp [hA.ne']
      linarith
  have lo (k : Fin V) := (bounds (B.lam k) (B.nonneg k)).1
  have hi (k : Fin V) := (bounds (B.lam k) (B.nonneg k)).2
  have w (k : Fin V) : 0 ≤ B.windowWeight W k := by unfold windowWeight; positivity
  have L := Finset.sum_le_sum (s := Finset.univ) fun k _ => mul_le_mul_of_nonneg_left (lo k) (w k)
  have H := Finset.sum_le_sum (s := Finset.univ) fun k _ => mul_le_mul_of_nonneg_left (hi k) (w k)
  have ener := B.window_spectral W B.lam
  rw [show B.kernel B.lam = B.kinetic from funext₂ B.kernel_eigenvalues] at ener
  have hw := B.sum_windowWeight W hW
  simp only [← Finset.sum_mul, hw, one_mul] at L
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul] at H
  dsimp only
  rw [B.window_spectral]
  refine ⟨L, H.trans_eq ?_⟩
  rw [ener, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- For `m²+g² > 0` the unrestricted susceptibility of nonempty windows
converges to `m²/(m²+g²)` when their boundary energy per window site tends
to zero. This includes zero bare mass under flux-first integration. -/
theorem unrestricted_local_limit (m g : ℝ) (h : 0 < m^2+g^2) (sizes : ℕ → ℕ)
    (D : ∀ n, Modes (sizes n)) (W : ∀ n, Finset (Fin (sizes n)))
    (hw : ∀ n, (W n).Nonempty)
    (hboundary : Tendsto (fun n => window (W n) (D n).kinetic) atTop (𝓝 0)) :
    Tendsto (fun n => window (W n) ((D n).kernel fun k => flux m g ((D n).lam k)))
      atTop (𝓝 (m^2/(m^2+g^2))) := by
  have b := fun n => (D n).local_bounds m g h (W n) (hw n)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun n => (b n).1)
    (fun n => (b n).2)
  simpa using (hboundary.const_mul (g^2/(m^2+g^2)^2)).const_add (m^2/(m^2+g^2))

/-- For `m ≠ 0`, both ensembles give the same local susceptibility for
nonempty windows with vanishing boundary energy per window site and vanishing
volume fraction. For the entire box the restricted sum vanishes at every size. -/
theorem local_limit (m g : ℝ) (hm : m ≠ 0) (sizes : ℕ → ℕ)
    (D : ∀ n, Modes (sizes n)) (W : ∀ n, Finset (Fin (sizes n)))
    (hw : ∀ n, (W n).Nonempty)
    (hboundary : Tendsto (fun n => window (W n) (D n).kinetic) atTop (𝓝 0))
    (hfraction : Tendsto (fun n => ((W n).card:ℝ)/(sizes n:ℝ)) atTop (𝓝 0)) :
    let chi := m^2/(m^2+g^2)
    let free := fun n => window (W n) ((D n).kernel fun k => flux m g ((D n).lam k))
    let fixed := fun n => window (W n) ((D n).kernel fun k =>
      if k=(D n).zero then 0 else flux m g ((D n).lam k))
    Tendsto free atTop (𝓝 chi) ∧ Tendsto fixed atTop (𝓝 chi) ∧
    ∀ n, window Finset.univ ((D n).kernel fun k => flux m g ((D n).lam k)) = chi ∧
      window Finset.univ ((D n).kernel fun k =>
        if k=(D n).zero then 0 else flux m g ((D n).lam k)) = 0 := by
  intro chi free fixed
  have hshift := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hm) (sq_nonneg g)
  have hfree : Tendsto free atTop (𝓝 chi) :=
    unrestricted_local_limit m g hshift sizes D W hw hboundary
  refine ⟨hfree, ?_, ?_⟩
  · have eqn : fixed = fun n => free n - ((W n).card/(sizes n):ℝ)*chi := by
      funext n
      exact (D n).window_susceptibility m g hm (W n) (hw n)
    rw [eqn]
    simpa using hfree.sub (hfraction.mul_const chi)
  · intro n
    simp [full_susceptibility, flux, (D n).zero_eigenvalue, chi]

end Modes


namespace Modes
variable {V : ℕ} (B : Modes V)

/-- Synthesis in the normal coordinates; the columns of the matrix give the
site-space fields associated with individual real Fourier coordinates. -/
def synth (u : Fin V → ℝ) (x : Fin V) : ℝ := ∑ k, B.U x k*u k

theorem mode_component (x : Fin V → ℝ) (k : Fin V) :
    ∑ i, B.U i k * B.synth x i = x k := by
  simp only [synth, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [← mul_assoc, ← Finset.sum_mul, B.orthogonal_cols, ite_mul]

theorem synth_dot (u v : Fin V → ℝ) :
    ∑ i, B.synth u i * B.synth v i = ∑ k, u k * v k := by
  change (∑ i, (∑ k, B.U i k*u k) * B.synth v i) = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← B.mode_component v k, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem kinetic_synth (v : Fin V → ℝ) (i : Fin V) :
    ∑ j, B.kinetic i j * B.synth v j = B.synth (fun k => B.lam k*v k) i := by
  simp only [synth, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, B.eigen]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem synth_sum_zero_iff (v : Fin V → ℝ) :
    ∑ i, B.synth v i = 0 ↔ v B.zero = 0 := by
  have hc := B.mode_component v B.zero
  simp_rw [B.uniform, ← Finset.mul_sum] at hc
  rw [← hc, mul_eq_zero]
  simp [(Real.sqrt_pos.mpr B.volume_pos).ne']

/-- In site variables this is twice the Euclidean action, with the imaginary
coupling written explicitly. In normal coordinates it is a sum of independent
quadratic expressions. Imposing zero total flux sets exactly one real normal
coordinate of the flux to zero. -/
theorem diagonal_action (m g : ℝ) (u v : Fin V → ℝ) :
    let x := B.synth u
    let y := B.synth v
    ((∑ i, x i * ∑ j, B.kinetic i j * x j : ℝ) : ℂ) +
      (m:ℂ)^2 * (∑ i, x i*x i : ℝ) + (∑ i, y i*y i : ℝ) +
      2*I*g*(∑ i, x i*y i : ℝ) =
    ∑ k, ((((B.lam k+m^2)*u k^2 + v k^2 : ℝ) : ℂ) + 2*I*g*u k*v k) := by
  dsimp only
  simp_rw [B.kinetic_synth, B.synth_dot]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

end Modes

/-- Finite product version of the flux-first partition function in the
normal coordinates. Constraining a mode sets its coupling and flux source to
zero. A dummy unit Gaussian for the absent coordinate cancels in normalization. -/
def latticeZ {V : ℕ} (a b : Fin V → ℝ) (s t : Fin V → ℂ) : ℂ :=
  ∫ x : Fin V → ℝ, (∏ k, Complex.exp (-(a k:ℂ)/2*(x k:ℂ)^2+s k*x k)) *
    ∫ y : Fin V → ℝ, ∏ k, Complex.exp (-(1/2:ℂ)*(y k:ℂ)^2+
      (t k-I*b k*x k)*y k)

/-- Fubini in each separate family of independent coordinates. The two
families are kept in the specified order. -/
theorem latticeZ_factor {V : ℕ} (a b : Fin V → ℝ) (s t : Fin V → ℂ) :
    latticeZ a b s t = ∏ k, modeZ (a k) (b k) (s k) (t k) := by
  let Y := fun (k : Fin V) (x y : ℝ) =>
    Complex.exp (-(1/2:ℂ)*(y:ℂ)^2+(t k-I*b k*x)*y)
  let X := fun (k : Fin V) (x : ℝ) => Complex.exp (-(a k:ℂ)/2*(x:ℂ)^2+s k*x)
  have hy (x : Fin V → ℝ) := integral_fin_nat_prod_volume_eq_prod (fun k => Y k (x k))
  change (∫ x : Fin V → ℝ, (∏ k, X k (x k))*(∫ y : Fin V → ℝ, ∏ k, Y k (x k) (y k))) = _
  simp_rw [hy, ← Finset.prod_mul_distrib]
  exact integral_fin_nat_prod_volume_eq_prod (fun k x => X k x * ∫ y, Y k x y)

/-- Joint normalized generating function across all modes, with no correlation
between distinct normal coordinates. -/
theorem lattice_response {V : ℕ} (a b : Fin V → ℝ) (h : ∀ k, 0 < a k + b k^2)
    (s t : Fin V → ℂ) (z : ℂ) :
    latticeZ a b 0 0 ≠ 0 ∧ latticeZ a b (fun k => z*s k) (fun k => z*t k) /
      latticeZ a b 0 0 = Complex.exp (z^2/2 * ∑ k, quadraticResponse (a k) (b k) (s k) (t k)) := by
  simp only [latticeZ_factor, Pi.zero_apply]
  constructor
  · exact Finset.prod_ne_zero_iff.mpr fun k _ => (mode_response _ _ (h k) 0 0 0).1
  · rw [← Finset.prod_div_distrib, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun k _ => (mode_response _ _ (h k) (s k) (t k) z).2


/-- For `a+b² > 0` this is the measured second cumulant in source direction
`(s,t)` in unit-normalized real normal coordinates. -/
def cumulant (a b : ℝ) (s t : ℂ) : ℂ :=
  deriv (deriv (fun z : ℂ => modeZ a b (z*s) (z*t) / modeZ a b 0 0)) 0

/-- At every momentum in either ensemble, the coefficients of `s²,2st,t²`
are respectively the scalar, mixed and flux covariances. The hypotheses
allow a vanishing bare mass on any unrestricted mode of positive shifted
precision. The constrained uniform scalar requires nonzero bare mass. -/
theorem momentum_two_point (ell m g : ℝ) (s t : ℂ) :
    (0 < ell+m^2+g^2 →
      cumulant (ell+m^2) g s t =
        (s^2-2*I*g*s*t+((ell:ℂ)+m^2)*t^2)/((ell:ℂ)+m^2+g^2)) ∧
    (m ≠ 0 → cumulant (m^2) 0 s 0 = s^2/(m:ℂ)^2) := by
  constructor
  · intro h
    simpa [cumulant, quadraticResponse] using (mode_second_cumulant _ _ h s t).2
  · intro hm
    have h : 0 < m^2 + (0:ℝ)^2 := by simpa using sq_pos_of_ne_zero hm
    simpa [cumulant, quadraticResponse] using (mode_second_cumulant _ _ h s 0).2

/-- For `m²+g² > 0`, the unrestricted flux multiplier tends to
`m²/(m²+g²)` as the Laplacian eigenvalue `ell` tends to zero. At `m=0`
and fixed `g ≠ 0`, this infrared limit is zero under flux-first integration. -/
theorem infrared_flux (m g : ℝ) (h : 0 < m^2+g^2) :
    Tendsto (Modes.flux m g) (𝓝 0) (𝓝 (m^2/(m^2+g^2))) := by
  have hc : ContinuousAt (Modes.flux m g) 0 := by
    change ContinuousAt (fun l : ℝ => (l+m^2)/(l+m^2+g^2)) 0
    exact (continuousAt_id.add continuousAt_const).div
      ((continuousAt_id.add continuousAt_const).add continuousAt_const) (by
        change (0:ℝ) + m^2+g^2 ≠ 0
        simpa using h.ne')
  simpa [Modes.flux] using hc.tendsto

namespace Modes
variable {V : ℕ} (B : Modes V)

/-- The factor multiplying `-i g` in the mixed covariance has its uniform
mode removed in the constrained ensemble. Consequently the mixed position
kernel acquires the constant `+i g/[V(m²+g²)]` when the bare mass is nonzero. -/
theorem mixed_position (m g : ℝ) (x y : Fin V) :
    B.kernel (fun k => if k=B.zero then 0 else scalar m g (B.lam k)) x y =
      B.kernel (fun k => scalar m g (B.lam k)) x y - (1/(m^2+g^2))/V := by
  rw [B.zero_mode_correction, B.zero_eigenvalue]
  simp [scalar, sub_eq_add_neg, neg_div]

/-- For fixed `m ≠ 0` and fixed coupling, the change in each scalar entry
tends to zero with volume. The same holds for the difference between the two
flux susceptibilities in a fixed nonempty window. The displayed limits of
rational expressions are algebraic for all real `m,g`. -/
theorem finite_size_limits (m g : ℝ) (w : ℕ) :
    Tendsto (fun V : ℕ => g^2/((V:ℝ)*m^2*(m^2+g^2))) atTop (𝓝 0) ∧
    Tendsto (fun V : ℕ => ((w:ℝ)/V)*(m^2/(m^2+g^2))) atTop (𝓝 0) := by
  constructor
  · have e (V : ℕ) : g^2/((V:ℝ)*m^2*(m^2+g^2)) = (g^2/(m^2*(m^2+g^2)))/V := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    simp_rw [e]
    exact tendsto_const_div_atTop_nhds_zero_nat _
  · simpa using (tendsto_const_div_atTop_nhds_zero_nat (w:ℝ)).mul_const (m^2/(m^2+g^2))

end Modes


/-! ## Periodic nearest-neighbour boxes and their thermodynamic limit -/

noncomputable section
namespace Box
open Complex (I)

variable {d L : ℕ} [NeZero L]

/-- Character at lattice momentum k on a periodic cubic box of side L. -/
def wave (k x : Fin d → ZMod L) : ℂ := ∏ i, ZMod.stdAddChar (x i*k i)

theorem wave_add (k x y : Fin d → ZMod L) : wave k (x+y) = wave k x * wave k y := by
  simp [wave, add_mul, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem wave_step (k : Fin d → ZMod L) (i : Fin d) (z : ZMod L) :
    wave k (Pi.single i z) = ZMod.stdAddChar (z*k i) := by
  unfold wave
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The reciprocal box has one character per site. The inverse Fourier transform
of the constant multiplier one is the position-space unit source. -/
theorem wave_sum (x : Fin d → ZMod L) :
    ∑ k, wave k x = if x=0 then (L:ℂ)^d else 0 := by
  have split := Fintype.prod_sum (fun i (k : ZMod L) => ZMod.stdAddChar (k*x i))
  have s (i : Fin d) := AddChar.sum_mulShift (x i) (ZMod.isPrimitive_stdAddChar L)
  simp_rw [s, ZMod.card] at split
  simp only [wave, mul_comm (x _) _]
  rw [← split]
  split_ifs with h
  · simp [h]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h0
      exact h (funext h0)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Positive unit-spacing nearest-neighbour Laplacian, with two oriented
shifts in each direction (also valid on sides of length one or two). -/
def laplacian (f : (Fin d → ZMod L) → ℂ) (x : Fin d → ZMod L) : ℂ :=
  ∑ i, (2*f x - f (x + Pi.single i 1) - f (x + Pi.single i (-1)))

def frequency (k : Fin d → ZMod L) (i : Fin d) : ℝ := ((k i).val:ℝ)/L

def symbol (k : Fin d → ZMod L) : ℝ := ∑ i, 2*(1-Real.cos (2*Real.pi*frequency k i))

omit [NeZero L] in
theorem symbol_nonneg (k : Fin d → ZMod L) : 0 ≤ symbol k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))

theorem wave_eigen (k x : Fin d → ZMod L) : laplacian (wave k) x = (symbol k:ℂ)*wave k x := by
  unfold laplacian symbol
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [wave_add, wave_step, one_mul, neg_one_mul]
  let a := 2*Real.pi*frequency k i
  have hplus : ZMod.stdAddChar (k i) = Complex.exp ((a:ℂ)*I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    dsimp [a, frequency]
    push_cast
    ring
  have hminus : ZMod.stdAddChar (-(k i)) = Complex.exp (-(a:ℂ)*I) := by
    rw [AddChar.map_neg_eq_inv, hplus, ← Complex.exp_neg]
    congr 1
    ring
  rw [hplus, hminus, show Complex.cos (2*Real.pi*↑(frequency k i)) = Complex.cos (a:ℂ) by
    dsimp [a]; push_cast; rfl]
  have hc := Complex.two_cos (a:ℂ)
  linear_combination (wave k x)*hc

/-- For mass squared `A > 0`, this finite inverse Fourier sum is the
unrestricted Green function. -/
def green (A : ℝ) (x : Fin d → ZMod L) : ℂ :=
  (∑ k, wave k x / ((A+symbol k : ℝ):ℂ)) / (L:ℂ)^d

theorem green_source (A : ℝ) (hA : 0 < A) (x : Fin d → ZMod L) :
    (A:ℂ)*green A x + laplacian (green A) x = if x=0 then 1 else 0 := by
  have hL : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hden (k : Fin d → ZMod L) : ((A+symbol k:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg hA (symbol_nonneg k)).ne'
  let H := fun k (x : Fin d → ZMod L) => wave k x / ((A+symbol k:ℝ):ℂ)
  have ex (i : Fin d) : 2*green A x - green A (x+Pi.single i 1) - green A (x+Pi.single i (-1)) =
      (∑ k, (2*H k x-H k (x+Pi.single i 1)-H k (x+Pi.single i (-1))))/(L:ℂ)^d := by
    simp only [green, H, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  unfold laplacian
  simp_rw [ex]
  rw [← Finset.sum_div, Finset.sum_comm]
  unfold green
  rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  have term (k : Fin d → ZMod L) :
      (A:ℂ)*(wave k x / ((A+symbol k:ℝ):ℂ)) +
      ∑ i, (2*H k x-H k (x+Pi.single i 1)-H k (x+Pi.single i (-1))) = wave k x := by
    simp only [H, ← mul_div_assoc, ← sub_div, ← Finset.sum_div, ← add_div]
    change ((A:ℂ)*wave k x + laplacian (wave k) x)/_ = _
    rw [wave_eigen, div_eq_iff (hden k)]
    push_cast
    ring
  simp_rw [term]
  rw [wave_sum]
  split_ifs <;> simp [hL]

end Box
end



namespace NearestNeighbour

noncomputable section

open Filter Topology

/-- Axial rate for the one-dimensional difference operator with mass squared `A > 0`. -/
def rate (A : ℝ) : ℝ := 2 * Real.arsinh (Real.sqrt A / 2)

/-- The characteristic root inside the unit disk when `A > 0`. -/
def root (A : ℝ) : ℝ := Real.exp (-rate A)

theorem rate_pos {A : ℝ} (hA : 0 < A) : 0 < rate A := by
  apply mul_pos (by norm_num : (0 : ℝ) < 2)
  exact Real.arsinh_pos_iff.mpr (div_pos (Real.sqrt_pos.2 hA) (by norm_num))

theorem root_pos (A : ℝ) : 0 < root A := Real.exp_pos _

theorem root_lt_one {A : ℝ} (hA : 0 < A) : root A < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (rate_pos hA))

theorem root_characteristic {A : ℝ} (hA : 0 ≤ A) :
    (A + 2) * root A = (root A)^2 + 1 := by
  have hc : 2 * Real.cosh (rate A) = A + 2 := by
    rw [rate, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh]
    nlinarith [Real.sq_sqrt hA]
  rw [Real.cosh_eq] at hc
  have he : Real.exp (rate A) * root A = 1 := by
    rw [root, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  dsimp only [root] at he ⊢
  linear_combination -(Real.exp (-rate A)) * hc + he

/-- Finite periodic column for `0 < q < 1` and `L > 0`, at indices from zero through the identified endpoint. -/
def periodic (q : ℝ) (L j : ℕ) : ℝ :=
  (q^j + q^(L-j)) * q / ((1-q^2) * (1-q^L))

theorem periodic_endpoint (q : ℝ) (L : ℕ) : periodic q L L = periodic q L 0 := by
  simp [periodic, add_comm]

theorem periodic_interior {A q : ℝ} (hc : (A+2)*q=q^2+1) (a b : ℕ) :
    (A+2)*periodic q (a+b+2) (a+1) - periodic q (a+b+2) (a+2) -
      periodic q (a+b+2) a = 0 := by
  unfold periodic
  rw [show a+b+2-(a+1)=b+1 by omega, show a+b+2-(a+2)=b by omega,
      show a+b+2-a=b+2 by omega]
  simp only [pow_succ]
  rw [← mul_div_assoc, ← sub_div, ← sub_div]
  have hn : (A + 2) * ((q ^ a * q + q ^ b * q) * q) -
      (q ^ a * q * q + q ^ b) * q - (q ^ a + q ^ b * q * q) * q = 0 := by
    linear_combination (q^a + q^b)*q*hc
  rw [hn, zero_div]

theorem periodic_source {A q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hc : (A+2)*q=q^2+1) (n : ℕ) :
    (A+2)*periodic q (n+1) 0 - periodic q (n+1) 1 - periodic q (n+1) n = 1 := by
  have h2 : 0 < 1-q^2 := sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by decide))
  have hn : 0 < 1-q^(n+1) := sub_pos.mpr (pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero n))
  unfold periodic
  simp only [Nat.sub_zero, Nat.add_sub_cancel, pow_zero, pow_one, Nat.add_sub_cancel_left]
  rw [← mul_div_assoc, ← sub_div, ← sub_div, div_eq_iff (mul_pos h2 hn).ne']
  simp only [pow_succ]
  linear_combination (1+q^n*q)*hc

/-- The two neighboring sites, including the wrap at either end of the cycle. -/
def nextSite {n : ℕ} (i : Fin (n+1)) : Fin (n+1) :=
  ⟨(i.val+1) % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩

def prevSite {n : ℕ} (i : Fin (n+1)) : Fin (n+1) :=
  ⟨if i.val = 0 then n else i.val-1, by split <;> omega⟩

/-- The massive periodic difference operator. -/
def cyclicOp {n : ℕ} (A : ℝ) (f : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ :=
  (A+2)*f i - f (nextSite i) - f (prevSite i)

/-- For `A > 0` the periodic formula gives the column sourced at the origin. -/
theorem cyclicOp_column {A : ℝ} (hA : 0 < A) (n : ℕ) (i : Fin (n+1)) :
    cyclicOp A (fun j => periodic (root A) (n+1) j.val) i = if i.val=0 then 1 else 0 := by
  let q := root A
  have hc := root_characteristic hA.le
  obtain ⟨j,hj⟩ := i
  change (A+2)*periodic q (n+1) j - periodic q (n+1) ((j+1) % (n+1)) -
    periodic q (n+1) (if j=0 then n else j-1) = if j=0 then 1 else 0
  have hwrap : periodic q (n+1) ((j+1) % (n+1)) = periodic q (n+1) (j+1) := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · change j + 1 = n + 1 at h
      rw [h, Nat.mod_self, periodic_endpoint]
  rw [hwrap]
  cases j with
  | zero =>
    simpa using periodic_source (root_pos A) (root_lt_one hA) hc n
  | succ a =>
    let b := n-(a+1)
    have hn : n+1=a+b+2 := by dsimp [b]; omega
    simpa [hn] using periodic_interior hc a b

/-- For `A > 0`, strict diagonal dominance makes the periodic difference operator injective. -/
theorem cyclicOp_injective {A : ℝ} (hA : 0 < A) (n : ℕ) :
    Function.Injective (cyclicOp (n := n) A) := by
  intro f g hfg
  let d := fun i => f i - g i
  have he (i : Fin (n+1)) : (A+2)*d i = d (nextSite i)+d (prevSite i) := by
    dsimp [d]
    have hi := congrFun hfg i
    unfold cyclicOp at hi
    linarith
  obtain ⟨i, _, hm⟩ := Finset.univ.exists_max_image (fun k : Fin (n+1) => |d k|)
    Finset.univ_nonempty
  have hle : (A+2)*|d i| ≤ |d i|+|d i| := calc
    (A+2)*|d i| = |(A+2)*d i| := by rw [abs_mul, abs_of_pos (by linarith : 0 < A+2)]
    _ = |d (nextSite i) + d (prevSite i)| := by rw [he]
    _ ≤ |d (nextSite i)| + |d (prevSite i)| := abs_add_le _ _
    _ ≤ _ := add_le_add (hm _ (Finset.mem_univ _)) (hm _ (Finset.mem_univ _))
  have hz : |d i| = 0 := by
    by_contra hn
    have := mul_pos hA (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn))
    linarith
  funext k
  have hk := hm k (Finset.mem_univ _)
  rw [hz] at hk
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hk (abs_nonneg _)))

theorem periodic_unique {A : ℝ} (hA : 0 < A) (n : ℕ) (f : Fin (n+1) → ℝ)
    (hf : ∀ i, cyclicOp A f i = if i.val=0 then 1 else 0) :
    f = fun j => periodic (root A) (n+1) j.val := by
  apply cyclicOp_injective hA n
  funext i
  rw [hf, cyclicOp_column hA]

/-- Infinite-volume column for a characteristic root `0 < q < 1`. -/
def infiniteColumn (q : ℝ) (j : ℕ) : ℝ := q^j * q / (1-q^2)

theorem periodic_tendsto {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (j : ℕ) :
    Tendsto (fun L : ℕ => periodic q L j) atTop (𝓝 (infiniteColumn q j)) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have hshift : Tendsto (fun L : ℕ => q^(L-j)) atTop (𝓝 0) :=
    hpow.comp (tendsto_atTop_atTop.2 (fun b => ⟨b+j, fun n hn => by omega⟩))
  have h2 : 0 < 1-q^2 := sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by decide))
  simpa [periodic, infiniteColumn, Pi.div_def] using
    (((tendsto_const_nhds (x := q^j)).add hshift).mul (tendsto_const_nhds (x := q)) |>.div
      ((tendsto_const_nhds (x := 1-q^2)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hpow))
      (by simpa using h2.ne'))

theorem infiniteColumn_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (j : ℕ) :
    0 < infiniteColumn q j := by
  apply div_pos (mul_pos (pow_pos hq _) hq)
  exact sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by decide))

theorem infiniteColumn_rate {A : ℝ} (hA : 0 < A) :
    Tendsto (fun j : ℕ => -Real.log (infiniteColumn (root A) j) / j) atTop (𝓝 (rate A)) := by
  let q := root A
  have hq : 0 < q := root_pos A
  have h2 : 0 < 1-q^2 := sub_pos.mpr (pow_lt_one₀ hq.le (root_lt_one hA) (by decide))
  have hlog : Real.log q = -rate A := Real.log_exp _
  have hz : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x := Real.log (q/(1-q^2)))).mul hz
  have hlim : Tendsto (fun j : ℕ => rate A - Real.log (q / (1 - q^2)) * (j:ℝ)⁻¹)
      atTop (𝓝 (rate A)) := by simpa using (tendsto_const_nhds (x := rate A)).sub ht
  apply Tendsto.congr' _ hlim
  filter_upwards [eventually_gt_atTop 0] with j hj
  change rate A - Real.log (q / (1-q^2)) * (j:ℝ)⁻¹ = -Real.log (infiniteColumn q j) / j
  rw [infiniteColumn, mul_div_assoc, Real.log_mul (pow_pos hq _).ne' (div_pos hq h2).ne',
    Real.log_pow, hlog]
  field_simp [show (j:ℝ) ≠ 0 by exact_mod_cast hj.ne']
  ring

open MeasureTheory Set
open scoped Pointwise

/-- Transverse symbol in units where a period has length one. -/
def transverseMass {d : ℕ} (A : ℝ) (u : Fin d → ℝ) : ℝ :=
  A + ∑ i, 2 * (1 - Real.cos (2 * Real.pi * u i))

theorem transverseMass_ge {d : ℕ} (A : ℝ) (u : Fin d → ℝ) : A ≤ transverseMass A u :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun i _ =>
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))

@[simp] theorem transverseMass_zero {d : ℕ} (A : ℝ) :
    transverseMass A (0 : Fin d → ℝ) = A := by simp [transverseMass]

theorem continuous_transverseMass (d : ℕ) (A : ℝ) :
    Continuous (transverseMass (d := d) A) := by
  unfold transverseMass
  fun_prop

theorem continuous_fiberColumn {A : ℝ} (hA : 0 < A) (d j : ℕ) :
    Continuous (fun u : Fin d → ℝ => infiniteColumn (root (transverseMass A u)) j) := by
  have hc : Continuous (fun u : Fin d → ℝ => root (transverseMass A u)) := by
    unfold root rate
    exact ((continuous_const.mul (((continuous_transverseMass d A).sqrt.div_const 2).arsinh)).neg).rexp
  apply ((hc.pow _).mul hc).div (continuous_const.sub (hc.pow 2))
  intro u
  have hp := hA.trans_le (transverseMass_ge A u)
  exact (sub_pos.mpr (pow_lt_one₀ (root_pos _).le (root_lt_one hp) (by decide : 2 ≠ 0))).ne'

/-- The half-open centered cell keeps one representative per periodic coordinate. -/
def gridCell (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi (fun _ => Set.Ioc (-(1/2:ℝ)) (1/2:ℝ))

/-- The reciprocal grid has integer coordinates after multiplication by the period. -/
def momentumGrid (d N : ℕ) : Set (Fin d → ℝ) :=
  gridCell d ∩ ((N : ℝ)⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))))

def gridAverage {d : ℕ} (N : ℕ) (F : (Fin d → ℝ) → ℝ) : ℝ :=
  (∑' u : momentumGrid d N, F u) / (N:ℝ)^d

theorem gridCell_ball (d : ℕ) :
    Metric.closedBall (0 : Fin d → ℝ) (1/2) =
      Set.Icc (fun _ => -(1/2:ℝ)) (fun _ => (1/2:ℝ)) := by
  rw [closedBall_pi (0 : Fin d → ℝ) (by norm_num : (0:ℝ) ≤ 1/2)]
  simp only [Pi.zero_apply, Real.closedBall_eq_Icc, zero_sub, zero_add, pi_univ_Icc]

theorem gridCell_bounded (d : ℕ) : Bornology.IsBounded (gridCell d) := by
  apply (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := 1/2)).subset
  rw [gridCell_ball]
  intro x hx
  exact ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2⟩

theorem centeredGrid_tendsto {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hc : Continuous F) :
    Tendsto (fun N => gridAverage N F) atTop
      (𝓝 (∫ u in Metric.closedBall (0 : Fin d → ℝ) (1/2), F u)) := by
  have hconv : Convex ℝ (gridCell d) := convex_pi fun _ _ => convex_Ioc _ _
  have hm : MeasurableSet (gridCell d) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have heq : gridCell d =ᵐ[volume] Metric.closedBall (0 : Fin d → ℝ) (1/2) := by
    rw [gridCell_ball, volume_pi]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  rw [← setIntegral_congr_set heq]
  simpa only [gridAverage, momentumGrid, Fintype.card_fin] using
    tendsto_tsum_div_pow_atTop_integral (gridCell d) F hc
      (gridCell_bounded d) hm (hconv.addHaar_frontier volume)

/-- For `A > 0`, fixed-separation transverse grid averages of infinite axial columns converge to the compact
    momentum integral. -/
theorem fiberGrid_tendsto {A : ℝ} (hA : 0 < A) (d j : ℕ) :
    Tendsto (fun N => gridAverage N (fun u : Fin d → ℝ =>
      infiniteColumn (root (transverseMass A u)) j)) atTop
      (𝓝 (∫ u in Metric.closedBall (0 : Fin d → ℝ) (1/2),
        infiniteColumn (root (transverseMass A u)) j)) :=
  centeredGrid_tendsto (continuous_fiberColumn hA d j)

theorem momentumGrid_finite {N : ℕ} (hN : 0 < N) (d : ℕ) :
    (momentumGrid d N).Finite := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold momentumGrid
  rw [← Submodule.coe_pointwise_smul, ZSpan.smul _ (inv_ne_zero hn)]
  exact ZSpan.setFinite_inter _ (gridCell_bounded d)

/-- For `0 < q < 1`, `N > 0` and `2*j ≤ N`, multiplying the infinite column
by this factor gives the periodic column at separation `j`. -/
def correction (q : ℝ) (N j : ℕ) : ℝ := (1+q^(N-2*j))/(1-q^N)

theorem periodic_eq_mul {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {N j : ℕ}
    (hN : 0 < N) (hj : 2*j ≤ N) :
    periodic q N j = infiniteColumn q j * correction q N j := by
  have hq2 := (sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by decide : 2 ≠ 0))).ne'
  have hqN := (sub_pos.mpr (pow_lt_one₀ hq.le hq1 hN.ne')).ne'
  have hp : q^(N-j)=q^j*q^(N-2*j) := by rw [← pow_add]; congr 1; omega
  unfold periodic infiniteColumn correction
  rw [hp]
  field_simp

theorem correction_ge_one {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {N : ℕ}
    (hN : 0 < N) (j : ℕ) : 1 ≤ correction q N j := by
  apply (le_div_iff₀ (sub_pos.mpr (pow_lt_one₀ hq.le hq1 hN.ne'))).mpr
  linarith [pow_pos hq N, pow_pos hq (N-2*j)]

theorem correction_mono {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r) (hr : r < 1)
    {N : ℕ} (hN : 0 < N) (j : ℕ) : correction q N j ≤ correction r N j := by
  unfold correction
  apply div_le_div₀ (add_nonneg zero_le_one (pow_nonneg (hq.le.trans hqr) _)) (add_le_add (le_refl 1) (pow_le_pow_left₀ hq.le hqr _))
    (sub_pos.mpr (pow_lt_one₀ (hq.le.trans hqr) hr hN.ne'))
  exact sub_le_sub_left (pow_le_pow_left₀ hq.le hqr _) 1

theorem correction_tendsto {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (j : ℕ) :
    Tendsto (fun N => correction q N j) atTop (𝓝 1) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have hs : Tendsto (fun N : ℕ => q^(N-2*j)) atTop (𝓝 0) :=
    hp.comp (tendsto_atTop_atTop.2 (fun b => ⟨b+2*j, fun n hn => by omega⟩))
  simpa [correction, Pi.div_def] using (((tendsto_const_nhds (x := (1:ℝ))).add hs).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub hp) (by norm_num))

theorem root_antitone : Antitone root := by
  intro A B h
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  exact Real.arsinh_le_arsinh.mpr (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h) (by norm_num))

/-- For `A > 0`, the axial period and inverse transverse grid spacing
    increase together at fixed separation. -/
theorem periodicFiberGrid_tendsto {A : ℝ} (hA : 0 < A) (d j : ℕ) :
    Tendsto (fun N => gridAverage N (fun u : Fin d → ℝ =>
      periodic (root (transverseMass A u)) N j)) atTop
      (𝓝 (∫ u in Metric.closedBall (0 : Fin d → ℝ) (1/2),
        infiniteColumn (root (transverseMass A u)) j)) := by
  classical
  have hG := fiberGrid_tendsto hA d j
  have hGC := hG.mul (correction_tendsto (root_pos A) (root_lt_one hA) j)
  rw [mul_one] at hGC
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hG hGC
  all_goals
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2*j)] with N hN hj
    let inst := (momentumGrid_finite hN d).fintype
    have hm (u : Fin d → ℝ) := hA.trans_le (transverseMass_ge A u)
    have hr (u : Fin d → ℝ) := root_lt_one (hm u)
    have hpos (u : Fin d → ℝ) := (infiniteColumn_pos (root_pos _) (hr u) j).le
    simp only [gridAverage, tsum_fintype]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro u _
    rw [periodic_eq_mul (root_pos _) (hr u) hN hj]
    exact le_mul_of_one_le_right (hpos u) (correction_ge_one (root_pos _) (hr u) hN j)
  · rw [div_mul_eq_mul_div, Finset.sum_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro u _
    rw [periodic_eq_mul (root_pos _) (hr u) hN hj]
    exact mul_le_mul_of_nonneg_left
      (correction_mono (q := root (transverseMass A (u : Fin d → ℝ))) (r := root A)
        (root_pos _) (root_antitone (transverseMass_ge A (u : Fin d → ℝ))) (root_lt_one hA) hN j)
      (hpos u)

def centeredPoint {d N : ℕ} [NeZero N] (k : Fin d → ZMod N) : Fin d → ℝ :=
  fun i => ((k i).valMinAbs : ℝ) / N

theorem centeredPoint_mem {d N : ℕ} [NeZero N] (k : Fin d → ZMod N) :
    centeredPoint k ∈ momentumGrid d N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  constructor
  · intro i _
    have hl : -(N:ℝ) < (k i).valMinAbs*2 := by exact_mod_cast (k i).valMinAbs_mem_Ioc.1
    have hu : ((k i).valMinAbs:ℝ)*2 ≤ N := by exact_mod_cast (k i).valMinAbs_mem_Ioc.2
    exact ⟨(lt_div_iff₀ hn).2 (by linarith), (div_le_iff₀ hn).2 (by linarith)⟩
  · apply BoxIntegral.unitPartition.mem_smul_span_iff.mpr
    intro i
    exact ⟨(k i).valMinAbs, by change ((k i).valMinAbs : ℝ) = N * (((k i).valMinAbs : ℝ)/N); field_simp⟩

def gridEquiv (d N : ℕ) [NeZero N] : (Fin d → ZMod N) ≃ momentumGrid d N :=
  Equiv.ofBijective (fun k => ⟨centeredPoint k, centeredPoint_mem k⟩) <| by
    have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
    constructor
    · intro a b hab
      funext i
      apply ZMod.injective_valMinAbs
      have hh := congrFun (congrArg Subtype.val hab) i
      change ((a i).valMinAbs:ℝ)/N = ((b i).valMinAbs:ℝ)/N at hh
      exact_mod_cast (div_left_inj₀ hn.ne').mp hh
    · intro u
      have hz := BoxIntegral.unitPartition.mem_smul_span_iff.mp u.prop.2
      choose m hm using hz
      change ∀ i, (m i : ℝ) = N * u.val i at hm
      refine ⟨fun i => (m i : ZMod N), Subtype.ext (funext fun i => ?_)⟩
      change (((m i : ZMod N).valMinAbs : ℤ):ℝ)/N=u.val i
      have hi := u.prop.1 i (mem_univ i)
      have hl := mul_lt_mul_of_pos_left hi.1 hn
      have hu := mul_le_mul_of_nonneg_left hi.2 hn.le
      change (N:ℝ)*(-(1/2)) < _ at hl
      change _ ≤ (N:ℝ)*(1/2) at hu
      have hm' : (m i : ZMod N).valMinAbs = m i := by
        apply ((m i : ZMod N).valMinAbs_spec (m i)).mpr
        refine ⟨rfl, ?_, ?_⟩
        · exact_mod_cast (show -(N:ℝ) < (m i : ℝ)*2 by linarith [hm i])
        · exact_mod_cast (show (m i : ℝ)*2 ≤ N by linarith [hm i])
      rw [hm', hm, mul_div_cancel_left₀ _ hn.ne']

theorem cos_centered {N : ℕ} [NeZero N] (k : ZMod N) :
    Real.cos (2*Real.pi*((k.valMinAbs:ℝ)/N)) = Real.cos (2*Real.pi*((k.val:ℝ)/N)) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  rw [ZMod.valMinAbs_def_pos]
  split_ifs
  · simp
  · push_cast
    rw [show 2*Real.pi*((k.val - (N:ℝ))/N) = 2*Real.pi*((k.val:ℝ)/N) - 2*Real.pi by
      field_simp]
    exact Real.cos_sub_two_pi _

/-- Grid average written as a sum over the ordinary cyclic Fourier frequencies. -/
theorem gridAverage_mass {d N : ℕ} [NeZero N] (A : ℝ) (f : ℝ → ℝ) :
    gridAverage N (fun u : Fin d → ℝ => f (transverseMass A u)) =
      (∑ k : Fin d → ZMod N, f (transverseMass A (fun i => ((k i).val:ℝ)/N))) / (N:ℝ)^d := by
  classical
  unfold gridAverage
  apply congrArg (fun x : ℝ => x / (N:ℝ)^d)
  trans ∑' k : Fin d → ZMod N, f (transverseMass A ((gridEquiv d N k).val))
  · exact ((gridEquiv d N).tsum_eq (fun u : momentumGrid d N => f (transverseMass A u.val))).symm
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro k _
  change f (transverseMass A (centeredPoint k)) = _
  unfold transverseMass centeredPoint
  simp_rw [cos_centered]

end
end NearestNeighbour



noncomputable section
namespace NearestNeighbour
open MeasureTheory Filter Topology Set

/-- Positive exponential envelopes determine the inverse correlation length;
the lower envelope may have an arbitrarily small shift in the exponent. -/
theorem rate_of_bounds (F : ℕ → ℝ) (e : ℝ)
    (hi : ∃ C > 0, ∀ n : ℕ, F n ≤ C*Real.exp (-(n:ℝ)*e))
    (lo : ∀ δ > 0, ∃ c > 0, ∀ n : ℕ, c*Real.exp (-(n:ℝ)*(e+δ)) ≤ F n) :
    Tendsto (fun n : ℕ => -Real.log (F n)/n) atTop (𝓝 e) := by
  obtain ⟨C,hC,hU⟩ := hi
  obtain ⟨c₀,hc₀,hL₀⟩ := lo 1 zero_lt_one
  have hF (n : ℕ) : 0 < F n := (mul_pos hc₀ (Real.exp_pos _)).trans_le (hL₀ n)
  have lim (b t : ℝ) : Tendsto (fun n : ℕ => t - Real.log b/n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log b))
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [(lim C e).eventually_const_lt hl, eventually_gt_atTop 0] with n hn hnpos
    have hp : (0:ℝ) < n := by exact_mod_cast hnpos
    have hlog := Real.log_le_log (hF n) (hU n)
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    apply hn.trans_le
    change e - Real.log C/n ≤ _
    rw [sub_div' hp.ne', div_le_div_iff_of_pos_right hp]
    linarith
  · intro r hr
    let δ := (r-e)/2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hδ' : e+δ < r := by dsimp [δ]; linarith
    obtain ⟨c,hc,hL⟩ := lo δ hδ
    filter_upwards [(lim c (e+δ)).eventually_lt_const hδ', eventually_gt_atTop 0] with n hn hnpos
    have hp : (0:ℝ) < n := by exact_mod_cast hnpos
    have hlog := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hL n)
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    apply lt_of_le_of_lt _ hn
    change _ ≤ (e+δ) - Real.log c/n
    rw [sub_div' hp.ne', div_le_div_iff_of_pos_right hp]
    linarith

/-- A positive continuous amplitude on a compact transverse momentum cube.
Every neighbourhood of the minimizing momentum carries positive measure. -/
theorem axial_integral_rate {d : ℕ} (E P : (Fin d → ℝ) → ℝ)
    (hE : Continuous E) (hP : Continuous P) (hpos : ∀ u, 0 < P u)
    (hmin : ∀ u, E 0 ≤ E u) :
    let K := Metric.closedBall (0 : Fin d → ℝ) (1/2)
    let G := fun n : ℕ => ∫ u in K, P u*Real.exp (-(n:ℝ)*E u)
    Tendsto (fun n : ℕ => -Real.log (G n)/n) atTop (𝓝 (E 0)) := by
  intro K G
  have hK : IsCompact K := isCompact_closedBall _ _
  have hK₀ : K ∈ 𝓝 (0 : Fin d → ℝ) := Metric.closedBall_mem_nhds _ (by norm_num)
  let μ : Measure (Fin d → ℝ) := volume
  have hPI : IntegrableOn P K μ := hP.continuousOn.integrableOn_compact hK
  have measure_pos {S : Set (Fin d → ℝ)} (hS : S ∈ 𝓝 0) (hSK : S ⊆ K) :
      0 < μ.real S := ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds hS).ne'
        ((measure_mono hSK).trans_lt hK.measure_lt_top).ne
  have hGcont (n : ℕ) : Continuous (fun u => P u*Real.exp (-(n:ℝ)*E u)) := by fun_prop
  have hGI (n : ℕ) : IntegrableOn (fun u => P u*Real.exp (-(n:ℝ)*E u)) K μ :=
    (hGcont n).continuousOn.integrableOn_compact hK
  have hlow (δ : ℝ) (hδ : 0 < δ) :
      ∃ c > 0, ∀ n : ℕ, c*Real.exp (-(n:ℝ)*(E 0+δ)) ≤ G n := by
    let S := K ∩ ({u | E u < E 0+δ} ∩ {u | P 0/2 < P u})
    have hS : S ∈ 𝓝 0 := inter_mem hK₀ (inter_mem (hE.continuousAt.eventually_lt_const
      (by linarith : E 0 < E 0+δ)) (hP.continuousAt.eventually_const_lt (half_lt_self (hpos 0))))
    have hSK : S ⊆ K := inter_subset_left
    have hSm : MeasurableSet S := hK.measurableSet.inter
      ((isOpen_lt hE continuous_const).measurableSet.inter (isOpen_lt continuous_const hP).measurableSet)
    refine ⟨μ.real S * (P 0/2), mul_pos (measure_pos hS hSK) (half_pos (hpos 0)), ?_⟩
    intro n
    let v := Real.exp (-(n:ℝ)*(E 0+δ))
    have hle (u : Fin d → ℝ) (hu : u ∈ S) : P 0/2*v ≤ P u*Real.exp (-(n:ℝ)*E u) := by
      exact mul_le_mul hu.2.2.le (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu.2.1.le (neg_nonpos.mpr (Nat.cast_nonneg n))))
        (Real.exp_pos _).le (hpos u).le
    have hC : IntegrableOn (fun _ : Fin d → ℝ => P 0/2*v) S μ :=
      integrableOn_const ((measure_mono hSK).trans_lt hK.measure_lt_top).ne
    have h := setIntegral_mono_on hC ((hGI n).mono_set hSK) hSm hle
    rw [setIntegral_const, smul_eq_mul] at h
    have h₂ := setIntegral_mono_set (hGI n)
      (ae_of_all _ fun u => (mul_pos (hpos u) (Real.exp_pos _)).le)
      (Eventually.of_forall hSK)
    apply le_trans _ h₂
    simpa [mul_assoc, v] using h
  apply rate_of_bounds G (E 0) _ hlow
  let C := ∫ u in K, P u ∂μ
  have hC : 0 < C := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun u => (hpos u).le) hPI).mpr
    simpa [Function.support, (hpos _).ne', inter_comm] using
      (μ.measure_pos_of_mem_nhds hK₀ : 0 < μ K)
  refine ⟨C, hC, fun n => ?_⟩
  have bound (u : Fin d → ℝ) : P u*Real.exp (-(n:ℝ)*E u) ≤ P u*Real.exp (-(n:ℝ)*E 0) := by
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (hmin u) (neg_nonpos.mpr (Nat.cast_nonneg n)))) (hpos u).le
  have h := setIntegral_mono_on (hGI n) (hPI.mul_const (Real.exp (-(n:ℝ)*E 0)))
    hK.measurableSet (fun u _ => bound u)
  simpa [C, G, μ, integral_mul_const] using h

end NearestNeighbour
end


namespace NearestNeighbour

open MeasureTheory Filter Topology
open Complex (I)
open Box

/-- For `A > 0`, the infinite-volume scalar covariance along a coordinate axis is the
transverse Fourier average of the one-dimensional inverse. Here `d` counts
the transverse directions, so the total dimension is `d+1`. -/
def axialGreen (A : ℝ) (d j : ℕ) : ℝ :=
  ∫ u in Metric.closedBall (0 : Fin d → ℝ) (1/2),
    infiniteColumn (root (transverseMass A u)) j

/-- First take the box length to infinity at fixed separation. Then the
logarithmic decay rate along a unit lattice axis is `2 asinh(sqrt A/2)`.
Positive shifted mass squared is essential. The transverse integration need
not preserve the one-dimensional prefactor. -/
theorem axial_decay (A : ℝ) (hA : 0 < A) (d : ℕ) :
    Tendsto (fun j : ℕ => -Real.log (axialGreen A d j)/j) atTop (𝓝 (rate A)) := by
  let E := fun u : Fin d → ℝ => rate (transverseMass A u)
  let P := fun u : Fin d → ℝ => infiniteColumn (root (transverseMass A u)) 0
  have hc : Continuous E := by
    exact continuous_const.mul (((continuous_transverseMass d A).sqrt.div_const 2).arsinh)
  have he (u : Fin d → ℝ) : E 0 ≤ E u := by
    simp only [E, transverseMass_zero, rate]
    gcongr
    exact transverseMass_ge A u
  have hpos (u : Fin d → ℝ) : 0 < P u :=
    infiniteColumn_pos (root_pos _) (root_lt_one (hA.trans_le (transverseMass_ge A u))) _
  have hx (u : Fin d → ℝ) (j : ℕ) :
      infiniteColumn (root (transverseMass A u)) j = P u*Real.exp (-(j:ℝ)*E u) := by
    simp only [P, E, infiniteColumn, pow_zero, one_mul, root]
    rw [show -(j:ℝ)*rate (transverseMass A u) = (j:ℝ)*(-rate (transverseMass A u)) by ring,
      Real.exp_natCast_mul]
    ring
  simpa only [axialGreen, hx, E, transverseMass_zero] using
    axial_integral_rate E P hc (continuous_fiberColumn hA d 0) hpos he

end NearestNeighbour



namespace NearestNeighbour
open Complex (I)
open Box

variable {d L : ℕ} [NeZero L]

/-- Transverse inverse Fourier synthesis. -/
def synth (f : (Fin d → ZMod L) → ℂ) (y : Fin d → ZMod L) : ℂ :=
  (∑ k, f k * wave k y)/(L:ℂ)^d

theorem laplacian_synth (f : (Fin d → ZMod L) → ℂ) (y : Fin d → ZMod L) :
    laplacian (synth f) y = synth (fun k => symbol k * f k) y := by
  have col (i : Fin d) : 2*synth f y-synth f (y+Pi.single i 1)-synth f (y+Pi.single i (-1)) =
      (∑ k, f k * (2*wave k y-wave k (y+Pi.single i 1)-wave k (y+Pi.single i (-1))))/(L:ℂ)^d := by
    simp only [synth, mul_sub, Finset.sum_sub_distrib]
    rw [← mul_div_assoc, ← sub_div, ← sub_div, Finset.mul_sum]
    congr 3
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold laplacian
  simp_rw [col]
  rw [← Finset.sum_div, Finset.sum_comm]
  unfold synth
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  change f k*laplacian (wave k) y = _
  rw [wave_eigen]
  ring

/-- For `A > 0`, in a periodic box with axial period `n+1` and transverse period `L` the
inverse is a finite transverse Fourier synthesis of cyclic inverses. -/
def boxColumn (A : ℝ) (n : ℕ) (i : Fin (n+1)) (y : Fin d → ZMod L) : ℂ :=
  synth (fun k => (periodic (root (A+symbol k)) (n+1) i.val : ℂ)) y

theorem boxColumn_source (A : ℝ) (hA : 0 < A) (n : ℕ) (i : Fin (n+1)) (y : Fin d → ZMod L) :
    ((A:ℂ)+2)*boxColumn A n i y - boxColumn A n (nextSite i) y - boxColumn A n (prevSite i) y +
      laplacian (boxColumn A n i) y =
      if i.val=0 ∧ y=0 then 1 else 0 := by
  have hL : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  let c := fun (k : Fin d → ZMod L) (j : Fin (n+1)) =>
    periodic (root (A+symbol k)) (n+1) j.val
  have hc (k : Fin d → ZMod L) :
      (((A:ℂ) + symbol k + 2)*(c k i) - c k (nextSite i) - c k (prevSite i)) =
        if i.val=0 then 1 else 0 := by
    have hh := cyclicOp_column (hA.trans_le (le_add_of_nonneg_right (symbol_nonneg k))) n i
    unfold cyclicOp at hh
    split_ifs at hh ⊢ with hi <;> dsimp only [c] <;> exact_mod_cast hh
  change ((A:ℂ)+2)*synth (fun k => (c k i:ℂ)) y - synth (fun k => (c k (nextSite i):ℂ)) y -
      synth (fun k => (c k (prevSite i):ℂ)) y + laplacian (synth (fun k => (c k i:ℂ))) y = _
  rw [laplacian_synth]
  simp only [synth, ← mul_div_assoc, ← sub_div, ← add_div, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have term (k : Fin d → ZMod L) :
      ((A:ℂ)+2)*((c k i:ℂ)*wave k y) - c k (nextSite i)*wave k y -
        c k (prevSite i)*wave k y + symbol k*(c k i:ℂ)*wave k y =
      (if i.val=0 then (1:ℂ) else 0)*wave k y := by
    rw [← hc k]
    ring
  simp_rw [term]
  by_cases hi : i.val=0
  · simp [hi, wave_sum, ite_div, hL]
  · simp [hi]

/-- Along the axis the transverse phases are all one. -/
theorem boxColumn_axis (A : ℝ) (n : ℕ) (i : Fin (n+1)) :
    boxColumn A n i (0 : Fin d → ZMod L) =
      (((∑ k : Fin d → ZMod L, periodic (root (A+symbol k)) (n+1) i.val)/(L:ℝ)^d : ℝ) : ℂ) := by
  simp [boxColumn, synth, wave]

/-- For `A > 0`, the axial entry on a cube of side `N+1`. The finite coordinate is periodic
and at fixed axial separation the wrap disappears as the period grows. -/
def finiteAxis (A : ℝ) (d j N : ℕ) : ℝ :=
  (boxColumn A N ⟨j%(N+1), Nat.mod_lt _ (Nat.succ_pos N)⟩ (0 : Fin d → ZMod (N+1))).re

open Filter Topology

theorem axis_eq_grid (A : ℝ) (d j N : ℕ) (hj : j < N+1) :
    finiteAxis A d j N = gridAverage (N+1) (fun u : Fin d → ℝ =>
      periodic (root (transverseMass A u)) (N+1) j) := by
  let i : Fin (N+1) := ⟨j%(N+1), Nat.mod_lt _ (Nat.succ_pos N)⟩
  have hi : i.val = j := Nat.mod_eq_of_lt hj
  have ha := congrArg Complex.re (boxColumn_axis (d := d) (L := N+1) A N i)
  rw [Complex.ofReal_re, hi] at ha
  have hg := gridAverage_mass (d := d) (N := N+1) A (fun a => periodic (root a) (N+1) j)
  exact ha.trans hg.symm

/-- Fixed-separation limit of the finite periodic inverse column for `A > 0`. -/
theorem finiteAxis_tendsto (A : ℝ) (hA : 0 < A) (d j : ℕ) :
    Tendsto (finiteAxis A d j) atTop (𝓝 (axialGreen A d j)) := by
  have h := (periodicFiberGrid_tendsto hA d j).comp (tendsto_add_atTop_nat 1)
  have he : (fun N : ℕ => gridAverage (N+1) (fun u : Fin d → ℝ =>
      periodic (root (transverseMass A u)) (N+1) j)) =ᶠ[atTop] finiteAxis A d j := by
    filter_upwards [eventually_ge_atTop j] with N hN
    exact (axis_eq_grid A d j N (Nat.lt_succ_of_le hN)).symm
  exact h.congr' he

/-- In a cube of dimension d+1, the rank-one finite-volume correction to the
scalar entry vanishes at fixed separation. Both ensembles consequently have
the same axial exponential rate when the constrained measure exists. -/
theorem kinetic_pole (m g : ℝ) (hm : m ≠ 0) (d j : ℕ) :
    let A := m^2+g^2
    Tendsto (finiteAxis A d j) atTop (𝓝 (axialGreen A d j)) ∧
    Tendsto (fun N => finiteAxis A d j N +
      g^2/((((N+1)^(d+1):ℕ):ℝ)*m^2*A)) atTop (𝓝 (axialGreen A d j)) ∧
    Tendsto (fun r : ℕ => -Real.log (axialGreen A d r)/r) atTop
      (𝓝 (2*Real.arsinh (Real.sqrt A/2))) := by
  intro A
  have hA : 0 < A := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hm) (sq_nonneg _)
  have hc := finiteAxis_tendsto A hA d j
  have hv := (tendsto_pow_atTop (α := ℕ) (Nat.succ_ne_zero d)).comp (tendsto_add_atTop_nat 1)
  have hz := (Modes.finite_size_limits m g 1).1.comp hv
  refine ⟨hc, ?_, axial_decay A hA d⟩
  simpa [Function.comp_def, A] using hc.add hz

end NearestNeighbour



/-- Toy-model comparison to the discussion of a propagating mode at L1044. -/
def kineticPoleProvenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-120"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_223.NearestNeighbour.kinetic_pole"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1044
    lineEnd := 1044
  }
  assumptions := ["Ai:2024cnp#ASSUMP-68"]
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

/-- Finite lattice comparison to the full-volume discussion at L1104. -/
def susceptibilityProvenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-131"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_223.Modes.local_limit"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1104
    lineEnd := 1104
  }
  assumptions := ["Ai:2024cnp#ASSUMP-76", "Ai:2024cnp#ASSUMP-65"]
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }


end
end LeanHEP.Topics.StrongCP.Extensions.T001_223
