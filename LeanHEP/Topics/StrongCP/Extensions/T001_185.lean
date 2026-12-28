/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Common.Regime
import LeanHEP.Topics.StrongCP.Extensions.T001_165
import Mathlib.Analysis.Analytic.IsolatedZeros
import LeanHEP.Topics.StrongCP.Extensions.T001_103
import Mathlib.Analysis.Normed.Group.Tannery
import LeanHEP.Topics.StrongCP.Extensions.T001_98
import LeanHEP.Topics.StrongCP.Extensions.T001_71
import LeanHEP.Topics.StrongCP.Extensions.T001_118
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Window observables with different interior and exterior angles

At fixed total charge, the exterior angle contributes a sector phase and the
normalized window expectation depends on the difference of the interior and
exterior angles. We compare this order of limits with the sum over sectors at
finite volume in the Gaussian plaquette model and a factorized dilute gas.
Normalized expectations describe the models where the partition weight is nonzero.

For the Gaussian model take β > 0 and at least one interior plaquette. The
finite-region mean and susceptibility formulas use a nonempty exterior. In a
fixed sector or at a regular fixed cutoff, the exterior limit has effective angle
`gIn - gOut`. With the full sector sum the effective angle is `gIn - 2πk` for
`|gOut - 2πk| < π`. At an odd multiple of π, the two neighboring modes contribute.
The growing-region comparison includes an exponential observable whose support
stays fixed as the region expands.

For a real source s and interior gas activity A, the unrestricted characteristic
function is exp(2A(cos(g+s) − cos(g))) with g = gIn. In a fixed sector or at
a regular fixed cutoff, the exterior limit has the same form with g = gIn − gOut.
At a zero of the finite exterior phase sum, the first correction to the denominator
can vanish as well. For A > 0, the second-order coefficient then distinguishes
shifted insertions with a finite normalized limit from those that grow linearly
in exterior activity.

In the unrestricted gas with positive interior volume, the local connected
susceptibility per unit volume is 2κ cos(gIn). The global connected susceptibility
tends to 2κ cos(gOut) as the exterior grows. In the full Gaussian sum the local and
global connected susceptibilities both tend to 1/(4π²β) on an open exterior branch.
At a crossing the local susceptibility has a finite correction from the two
surviving modes. The global connected susceptibility has a nonzero term linear
in total volume.

The comparison with local and global susceptibility follows Ai:2024cnp,
`reply_to_recents.tex` L85–92 and `cpconservation.tex` L1000–1030, and Ai:2020ptm,
`CPlimits.tex` L2136–2140 and L2224–2228. The two-angle models are extensions.

Signed by @arossia94 | model: gpt-6.2-astra | effort: ultra.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Fixed

noncomputable section

open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_165

/-- At fixed total charge, the phase separates into a sector constant and a window phase. -/
theorem split_phase (a h u : ℝ) (q : ℤ) :
    Complex.exp (I * ((a : ℂ) * u + (h : ℂ) * ((q : ℂ) - u))) =
      Complex.exp (I * h * q) * Complex.exp (I * (a - h : ℝ) * u) := by
  rw [← Complex.exp_add]
  push_cast
  ring_nf

/-- The factor left by reweighting the fixed sector, before normalization.
The common sector phase has modulus one. -/
def sectorWeight (n m : ℕ) (β : ℝ) (q : ℤ) (a h : ℝ) : ℂ :=
  Complex.exp (I * h * q) * E_fixedQ n m β q (localPhaseObs n (a - h))

/-- The source counts the charge in the interior at fixed total charge. -/
def characteristic (n m : ℕ) (β : ℝ) (q : ℤ) (a h s : ℝ) : ℂ :=
  sectorWeight n m β q (a + s) h / sectorWeight n m β q a h

/-- Uniform shift of the window and exterior angles has no effect after normalization. -/
theorem fixed_exponential_limit {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β)
    (q : ℤ) (a h : ℝ) (c : Fin n → ℂ) :
    (∀ m : ℕ, 1 ≤ m → windowSectorIntTilted n m β (h-a) q (fun _ => 1) ≠ 0) ∧
    Tendsto (fun m => E_fixedQTilted n m β (h-a) q (expObs c)) atTop
      (𝓝 (windowOpenExp n β (a-h) (expObs c))) := by
  simpa only [neg_sub] using tendsto_E_fixedQ_tilted_expObs hn hb (h-a) q c

theorem fixed_phase_value {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {β : ℝ}
    (hb : 0 < β) (q : ℤ) (t : ℝ) :
    E_fixedQ n m β q (localPhaseObs n t) =
      Complex.exp (I * q * n / (n + m : ℂ) * t -
        (n : ℂ) * m / (8 * (Real.pi : ℂ)^2 * β * (n + m : ℂ)) * (t : ℂ)^2) := by
  rw [localPhaseObs, E_fixedQ_expObs hn hm hb, cSum_localPhase, cSqSum_localPhase]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hnm : (n : ℂ) + m ≠ 0 := by exact_mod_cast (by omega : n + m ≠ 0)
  field_simp [hp, hb', hnm]
  ring_nf
  simp [I_sq]

theorem sectorWeight_ne_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {β : ℝ}
    (hb : 0 < β) (q : ℤ) (a h : ℝ) : sectorWeight n m β q a h ≠ 0 := by
  rw [sectorWeight, fixed_phase_value hn hm hb]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- For positive Gaussian coupling and nonempty interior and exterior regions, this is the
connected interior charge variance per plaquette. -/
def response (n m : ℕ) (β : ℝ) : ℂ :=
  (m : ℂ) / (4 * (Real.pi : ℂ)^2 * β * (n + m : ℂ))

/-- For nonempty regions and positive Gaussian coupling, this is the interior mean charge per
plaquette in the fixed sector. -/
def meanDensity (n m : ℕ) (β : ℝ) (q : ℤ) (a h : ℝ) : ℂ :=
  (q : ℂ) / (n + m : ℂ) + I * response n m β * (a - h : ℝ)

theorem characteristic_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {β : ℝ}
    (hb : 0 < β) (q : ℤ) (a h s : ℝ) :
    characteristic n m β q a h s = Complex.exp
      (0 + (I * n * meanDensity n m β q a h) * (s : ℂ) +
        (-(n : ℂ) * response n m β / 2) * (s : ℂ)^2) := by
  unfold characteristic sectorWeight
  rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _), fixed_phase_value hn hm hb,
    fixed_phase_value hn hm hb, ← Complex.exp_sub]
  congr 1
  unfold meanDensity response
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hnm : (n : ℂ) + m ≠ 0 := by exact_mod_cast (by omega : n + m ≠ 0)
  field_simp [hp, hb', hnm]
  ring_nf
  simp [I_sq]

/-- At fixed total charge, the derivative at zero of the normalized characteristic function is
`I * n * meanDensity` for nonempty regions and positive coupling. -/
theorem characteristic_slope {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {β : ℝ}
    (hb : 0 < β) (q : ℤ) (a h : ℝ) :
    HasDerivAt (characteristic n m β q a h) (I * n * meanDensity n m β q a h) 0 := by
  simp_rw [funext (characteristic_eq hn hm hb q a h)]
  simpa using hasDerivAt_cexp_quad 0 (I * n * meanDensity n m β q a h)
    (-(n : ℂ) * response n m β / 2) 0

/-- The derivative in the interior angle is `I * response`. A common shift of both angles gives
zero. -/
theorem mean_density_derivatives (n m : ℕ) (β : ℝ) (q : ℤ) (a h : ℝ) :
    HasDerivAt (fun t => meanDensity n m β q t h) (I * response n m β) a ∧
    HasDerivAt (fun t => meanDensity n m β q (a+t) (h+t)) 0 0 := by
  constructor
  · have H : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 a := Complex.ofRealCLM.hasDerivAt
    simpa [meanDensity] using
      (((H.sub_const (h : ℂ)).const_mul (I * response n m β)).const_add ((q : ℂ) / (n + m : ℂ)))
  · simpa only [meanDensity, add_sub_add_right_eq_sub] using
      hasDerivAt_const (0 : ℝ) (meanDensity n m β q a h)

/-- The factor left by the fixed-total-charge constraint tends to one as the exterior grows. -/
theorem response_limit (n : ℕ) {β : ℝ} (_hb : 0 < β) :
    Tendsto (fun m => response n m β) atTop (𝓝 (1 / (4 * (Real.pi : ℂ)^2 * β))) := by
  have H := (tendsto_natCast_div_add_atTop (n : ℂ)).div_const (4 * (Real.pi : ℂ)^2 * β)
  refine H.congr fun m => ?_
  unfold response
  simp only [div_div, add_comm (m : ℂ) n, mul_comm ((n : ℂ) + m)]

theorem mean_density_limit (n : ℕ) {β : ℝ} (hb : 0 < β) (q : ℤ) (a h : ℝ) :
    Tendsto (fun m => meanDensity n m β q a h) atTop
      (𝓝 (I * (1 / (4 * (Real.pi : ℂ)^2 * β)) * (a-h : ℝ))) := by
  have H : Tendsto (fun m : ℕ => (q : ℂ) / (n + m : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (q : ℂ)).comp (tendsto_add_const_left_nat n)
  simpa only [meanDensity, zero_add] using
    H.add (((response_limit n hb).const_mul I).mul_const ((a-h : ℝ) : ℂ))

/-- After taking the exterior limit, the mean density persists as the interior grows.
At a uniform angle its value is zero. -/
theorem growing_window_density {β : ℝ} (hb : 0 < β) (q : ℤ) (a h : ℝ) :
    IteratedLimit (fun n m => meanDensity n m β q a h) atTop atTop
      (I * (1 / (4 * (Real.pi : ℂ)^2 * β)) * (a-h : ℝ)) :=
  ⟨_, .of_forall (fun n => mean_density_limit n hb q a h), tendsto_const_nhds⟩

theorem uniform_growing_window_density {β : ℝ} (hb : 0 < β) (q : ℤ) (h : ℝ) :
    IteratedLimit (fun n m => meanDensity n m β q h h) atTop atTop 0 := by
  simpa using growing_window_density hb q h h

/-- For positive Gaussian coupling and fixed total charge, the global raw second moment per
plaquette tends to zero as the exterior grows. The interior response tends to 1/(4π²β). -/
theorem local_global_limits (n : ℕ) {β : ℝ} (hb : 0 < β) (q : ℤ) :
    Tendsto (fun m => response n m β) atTop (𝓝 (1 / (4 * (Real.pi : ℂ)^2 * β))) ∧
    Tendsto (fun m : ℕ => (q : ℝ)^2 / (n + m : ℝ)) atTop (𝓝 0) := by
  refine ⟨response_limit n hb, ?_⟩
  simpa [Function.comp_def] using
    (tendsto_const_div_atTop_nhds_zero_nat ((q : ℝ)^2)).comp (tendsto_add_const_left_nat n)

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Fixed

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

noncomputable section

open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

/-- On a sector of charge q, the two phase factors have product
`exp(i gOut q) exp(i (gIn - gOut) Q₁)`. -/
def tilt {n : ℕ} (c : Fin n → ℂ) (d : ℝ) : Fin n → ℂ :=
  fun p => c p + localPhaseCoupling n d p

theorem expObs_tilt {n : ℕ} (c : Fin n → ℂ) (d : ℝ) (x : Fin n → ℝ) :
    expObs (tilt c d) x = expObs c x * localPhaseObs n d x := by
  simp only [expObs, localPhaseObs, tilt, add_mul, Finset.sum_add_distrib, Complex.exp_add]

/-- Sector-summed, normalized expectation for a window with angle `gIn`
and an exterior with angle `gOut`. -/
def full (n m : ℕ) (β gIn gOut : ℝ) (c : Fin n → ℂ) : ℂ :=
  ZWindowFull n m β gOut (expObs (tilt c (gIn - gOut))) /
    ZWindowFull n m β gOut (localPhaseObs n (gIn - gOut))

/-- The same expectation with a symmetric cutoff on the total charge. -/
def trunc (n m N : ℕ) (β gIn gOut : ℝ) (c : Fin n → ℂ) : ℂ :=
  ZWindowTrunc n m N β gOut (expObs (tilt c (gIn - gOut))) /
    ZWindowTrunc n m N β gOut (localPhaseObs n (gIn - gOut))

/-- Adding a constant phase coupling translates the angle of the open Gaussian
after division by the pure phase integral. -/
theorem open_retilt {n : ℕ} {β : ℝ} (hβ : 0 < β) (g d : ℝ) (c : Fin n → ℂ) :
    windowOpenExp n β g (expObs (tilt c d)) /
      windowOpenExp n β g (localPhaseObs n d) =
      windowOpenExp n β (g + d) (expObs c) := by
  let z : ℂ := Complex.I * ((d : ℂ) / (2 * (Real.pi : ℂ)))
  have hs : cSum (tilt c d) = cSum c + cSum (localPhaseCoupling n d) := by
    simp [tilt, cSum, Finset.sum_add_distrib]
  have ht : cSqSum (tilt c d) =
      cSqSum c + (2 * z) * cSum c + cSqSum (localPhaseCoupling n d) := by
    unfold cSqSum cSum tilt
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    change (c p + z) ^ 2 = c p ^ 2 + 2 * z * c p + z ^ 2
    ring
  unfold localPhaseObs
  simp only [windowOpenExp_expObs _ hβ, ← Complex.exp_sub, ht, hs]
  apply congrArg Complex.exp
  dsimp only [z]
  push_cast
  ring

theorem open_ne {n : ℕ} {β : ℝ} (hβ : 0 < β) (g : ℝ) (c : Fin n → ℂ) :
    windowOpenExp n β g (expObs c) ≠ 0 := by
  rw [windowOpenExp_expObs _ hβ]
  exact Complex.exp_ne_zero _

/-- If a/s and b/s converge and the latter has nonzero limit, b is eventually nonzero and a/b
tends to the ratio of the two limits. -/
theorem divide_limits {a b s : ℕ → ℂ} {A B : ℂ}
    (ha : Tendsto (fun m => a m / s m) atTop (𝓝 A))
    (hb : Tendsto (fun m => b m / s m) atTop (𝓝 B)) (hB : B ≠ 0) :
    (∀ᶠ m in atTop, b m ≠ 0) ∧ Tendsto (fun m => a m / b m) atTop (𝓝 (A / B)) := by
  have he := hb.eventually_ne hB
  refine ⟨he.mono (fun m hm => (div_ne_zero_iff.mp hm).1), ?_⟩
  apply (ha.div hb hB).congr'
  filter_upwards [he] with m hm
  exact div_div_div_cancel_right₀ (div_ne_zero_iff.mp hm).2 _ _

/-- Interior of the central branch in the sector-sum-first order. -/
theorem full_central {n : ℕ} (hn : 1 ≤ n) {β gOut : ℝ} (hβ : 0 < β)
    (hlo : -Real.pi < gOut) (hhi : gOut < Real.pi) (gIn : ℝ) (c : Fin n → ℂ) :
    (∀ᶠ m in atTop, ZWindowFull n m β gOut (localPhaseObs n (gIn - gOut)) ≠ 0) ∧
      Tendsto (fun m => full n m β gIn gOut c) atTop
        (𝓝 (windowOpenExp n β gIn (expObs c))) := by
  let d := gIn - gOut
  have h := divide_limits (tendsto_EWindowFull_atTop_P2_expObs hn hβ hlo hhi (tilt c d))
    (tendsto_EWindowFull_atTop_P2_expObs hn hβ hlo hhi (localPhaseCoupling n d))
    (open_ne hβ _ _)
  have heq := open_retilt hβ gOut d c
  rw [show gOut + d = gIn by dsimp [d]; ring] at heq
  exact ⟨h.1, heq ▸ h.2⟩

/-- Regular cutoff in the volume-first order. -/
theorem trunc_regular {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {β gOut : ℝ} (hβ : 0 < β)
    (hD : dirichletKernel N gOut ≠ 0) (gIn : ℝ) (c : Fin n → ℂ) :
    (∀ᶠ m in atTop, ZWindowTrunc n m N β gOut (localPhaseObs n (gIn - gOut)) ≠ 0) ∧
      Tendsto (fun m => trunc n m N β gIn gOut c) atTop
        (𝓝 (windowOpenExp n β (gIn - gOut) (expObs c))) := by
  let d := gIn - gOut
  have h := divide_limits (tendsto_EWindowTrunc_atTop_P2_of_dirichlet_ne_zero hn N hβ hD (tilt c d))
    (tendsto_EWindowTrunc_atTop_P2_of_dirichlet_ne_zero hn N hβ hD (localPhaseCoupling n d))
    (open_ne hβ _ _)
  have heq := open_retilt hβ 0 d c
  rw [zero_add] at heq
  exact ⟨h.1, heq ▸ h.2⟩

/-- Cosine factor obtained by averaging the opposite exponential factors of the two exterior
modes at π. -/
def tieWeight {n : ℕ} (β : ℝ) (c : Fin n → ℂ) : ℂ :=
  Complex.cos (cSum c / (2 * (β : ℂ)))

theorem tieWeight_phase_ne (n : ℕ) (β d : ℝ) :
    tieWeight β (localPhaseCoupling n d) ≠ 0 := by
  unfold tieWeight
  rw [cSum_localPhase]
  have heq : Complex.I * (n : ℂ) * ((d : ℂ) / (2 * (Real.pi : ℂ))) / (2 * (β : ℂ)) =
      (((n : ℝ) * (d / (2 * Real.pi)) / (2 * β) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  exact_mod_cast (Real.cosh_pos _).ne'

theorem open_zero {n : ℕ} {β : ℝ} (hβ : 0 < β) (c : Fin n → ℂ) :
    windowOpenExp n β 0 (expObs c) = Complex.exp (cSqSum c / (2 * (β : ℂ))) := by
  simp [windowOpenExp_expObs _ hβ]

theorem weighted_retilt {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (W : (Fin n → ℂ) → ℂ) (d : ℝ) (c : Fin n → ℂ) :
    (Complex.exp (cSqSum (tilt c d) / (2 * (β : ℂ))) * W (tilt c d)) /
        (Complex.exp (cSqSum (localPhaseCoupling n d) / (2 * (β : ℂ))) * W (localPhaseCoupling n d)) =
      windowOpenExp n β d (expObs c) * (W (tilt c d) / W (localPhaseCoupling n d)) := by
  have heq := open_retilt hβ 0 d c
  simp only [zero_add, localPhaseObs, open_zero hβ] at heq
  rw [← heq]
  ring

/-- At the exterior mode crossing the phase insertion reweights both modes. -/
theorem full_pi {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β) (gIn : ℝ) (c : Fin n → ℂ) :
    let d := gIn - Real.pi
    (∀ᶠ m in atTop, ZWindowFull n m β Real.pi (localPhaseObs n d) ≠ 0) ∧
      Tendsto (fun m => full n m β gIn Real.pi c) atTop
        (𝓝 (windowOpenExp n β d (expObs c) * (tieWeight β (tilt c d) /
          tieWeight β (localPhaseCoupling n d)))) := by
  intro d
  have h := divide_limits (tendsto_EWindowFull_atTop_P2_expObs_pi hn hβ (tilt c d))
    (tendsto_EWindowFull_atTop_P2_expObs_pi hn hβ (localPhaseCoupling n d))
    (mul_ne_zero (Complex.exp_ne_zero _) (tieWeight_phase_ne n β d))
  exact ⟨h.1, weighted_retilt hβ (tieWeight β) d c ▸ h.2⟩

/-- Factor multiplying the first charge-moment correction at a Dirichlet root. It can vanish.
-/
def rootWeight {n : ℕ} (β gOut : ℝ) (c : Fin n → ℂ) : ℂ :=
  1 + Complex.I * cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (Real.tan (gOut / 2) : ℂ)

theorem rootWeight_phase (n : ℕ) (β gOut d : ℝ) :
    rootWeight β gOut (localPhaseCoupling n d) =
      (1 - (n : ℝ) * d / (2 * Real.pi ^ 2 * β) * Real.tan (gOut / 2) : ℝ) := by
  rw [rootWeight, cSum_localPhase]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

/-- At a canonical exterior Dirichlet root, a nonzero first denominator coefficient gives the
indicated ratio. Its value for the interior phase is given by `rootWeight_phase`. -/
theorem trunc_root {n N k : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ 2 * N) {β : ℝ} (hβ : 0 < β) (gIn : ℝ) (c : Fin n → ℂ) :
    let gOut := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    let d := gIn - gOut
    rootWeight β gOut (localPhaseCoupling n d) ≠ 0 →
    (∀ᶠ m in atTop, ZWindowTrunc n m N β gOut (localPhaseObs n d) ≠ 0) ∧
      Tendsto (fun m => trunc n m N β gIn gOut c) atTop
        (𝓝 (windowOpenExp n β d (expObs c) *
          (rootWeight β gOut (tilt c d) / rootWeight β gOut (localPhaseCoupling n d)))) := by
  intro gOut d hW
  have h := divide_limits (tendsto_EWindowTrunc_at_root_expObs hn hN hk₁ hk₂ hβ (tilt c d))
    (tendsto_EWindowTrunc_at_root_expObs hn hN hk₁ hk₂ hβ (localPhaseCoupling n d))
    (mul_ne_zero (Complex.exp_ne_zero _) hW)
  exact ⟨h.1, weighted_retilt hβ (rootWeight β gOut) d c ▸ h.2⟩

/-- At finite volume the pure phase partition function is a nonzero Gaussian
factor times the uniform partition function at the volume-weighted angle. -/
theorem full_phase_ne {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (g d : ℝ) : ZWindowFull n m β g (localPhaseObs n d) ≠ 0 := by
  let p := n + m
  let a := localPhaseCoupling n d
  let C := cSqSum a / (2 * (β : ℂ)) - (cSum a) ^ 2 / (2 * (β : ℂ) * (p : ℂ))
  let θ := g + (n : ℝ) * d / (p : ℝ)
  have heq : ZWindowFull n m β g (localPhaseObs n d) =
      Complex.exp C * ZWindowFull n m β θ (fun _ => 1) := by
    unfold ZWindowFull
    rw [← tsum_mul_left]
    apply tsum_congr
    intro q
    rw [localPhaseObs, windowSectorInt_expObs hn hm hβ, windowSectorInt_one hn hm hβ]
    have harg : Complex.I * (g : ℂ) * (q : ℂ) +
        (cSqSum a / (2 * (β : ℂ)) +
          ((2 * Real.pi * (q : ℝ) / (p : ℝ) : ℝ) : ℂ) * cSum a -
          (cSum a) ^ 2 / (2 * (β : ℂ) * (p : ℂ))) =
        C + Complex.I * (θ : ℂ) * (q : ℂ) := by
      dsimp only [C, θ, a]
      rw [cSum_localPhase]
      push_cast
      have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by dsimp [p]; omega)
      have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      field_simp [hπ, hp, hβ']
      ring
    calc
      _ = Complex.exp (Complex.I * (g : ℂ) * (q : ℂ) +
            (cSqSum a / (2 * (β : ℂ)) +
              ((2 * Real.pi * (q : ℝ) / (p : ℝ) : ℝ) : ℂ) * cSum a -
              (cSum a) ^ 2 / (2 * (β : ℂ) * (p : ℂ)))) * (gVillainPer p β q : ℂ) := by
                rw [Complex.exp_add]
                ring
      _ = _ := by rw [harg, Complex.exp_add]; ring
  rw [heq, ZWindowFull_one_eq_ZVillainPer hn hm hβ]
  exact mul_ne_zero (Complex.exp_ne_zero _) (by
    exact_mod_cast (ZVillainPer_pos (by omega : 1 ≤ n + m) hβ θ).ne')

/-- Removing the sector cutoff at finite volume realizes the full sum before
the exterior limit. The phase denominator is eventually nonzero in the cutoff. -/
theorem tendsto_trunc_full {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (gIn gOut : ℝ) (c : Fin n → ℂ) :
    (∀ᶠ N in atTop, ZWindowTrunc n m N β gOut (localPhaseObs n (gIn - gOut)) ≠ 0) ∧
      Tendsto (fun N => trunc n m N β gIn gOut c) atTop (𝓝 (full n m β gIn gOut c)) := by
  let d := gIn - gOut
  have hlim (b : Fin n → ℂ) : Tendsto (fun N => ZWindowTrunc n m N β gOut (expObs b))
      atTop (𝓝 (ZWindowFull n m β gOut (expObs b))) :=
    tendsto_sum_Icc_of_summable (summable_ZWindowSector_expObs hn hm hβ gOut b)
  have hden := hlim (localPhaseCoupling n d)
  have hne := full_phase_ne hn hm hβ gOut d
  exact ⟨hden.eventually_ne hne, (hlim (tilt c d)).div hden hne⟩

/-- Integer sector charge makes the exterior Fourier angle periodic. -/
theorem partition_period (n m : ℕ) (β g : ℝ) (k : ℤ) (F : (Fin n → ℝ) → ℂ) :
    ZWindowFull n m β (g + 2 * Real.pi * k) F = ZWindowFull n m β g F := by
  unfold ZWindowFull
  apply tsum_congr
  intro q
  have heq : Complex.I * ((g + 2 * Real.pi * k : ℝ) : ℂ) * (q : ℂ) =
      Complex.I * (g : ℂ) * (q : ℂ) + ((k * q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem full_period (n m : ℕ) (β gIn gOut : ℝ) (k : ℤ) (c : Fin n → ℂ) :
    full n m β (gIn + 2 * Real.pi * k) (gOut + 2 * Real.pi * k) c = full n m β gIn gOut c := by
  unfold full
  rw [show (gIn + 2 * Real.pi * k) - (gOut + 2 * Real.pi * k) = gIn - gOut by ring,
    partition_period, partition_period]

/-- On exterior branch k the effective window angle is gIn - 2πk. -/
theorem full_branch {n : ℕ} (hn : 1 ≤ n) {β g : ℝ} (hβ : 0 < β)
    (hlo : -Real.pi < g) (hhi : g < Real.pi) (k : ℤ) (gIn : ℝ) (c : Fin n → ℂ) :
    Tendsto (fun m => full n m β gIn (g + 2 * Real.pi * k) c) atTop
      (𝓝 (windowOpenExp n β (gIn - 2 * Real.pi * k) (expObs c))) := by
  apply (full_central hn hβ hlo hhi (gIn - 2 * Real.pi * k) c).2.congr
  intro m
  simpa only [sub_add_cancel] using
    (full_period n m β (gIn - 2 * Real.pi * k) g k c).symm

/-- At each translated crossing both modes contribute with the phase bias
of the window. -/
theorem full_crossing {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (k : ℤ) (gIn : ℝ) (c : Fin n → ℂ) :
    let gOut := Real.pi + 2 * Real.pi * k
    let d := gIn - gOut
    Tendsto (fun m => full n m β gIn gOut c) atTop
      (𝓝 (windowOpenExp n β d (expObs c) * (tieWeight β (tilt c d) /
        tieWeight β (localPhaseCoupling n d)))) := by
  intro gOut d
  have hd : d = gIn - 2 * Real.pi * k - Real.pi := by dsimp [d, gOut]; ring
  rw [hd]
  apply (full_pi hn hβ (gIn - 2 * Real.pi * k) c).2.congr
  intro m
  simpa only [sub_add_cancel] using
    (full_period n m β (gIn - 2 * Real.pi * k) Real.pi k c).symm

/-- When the first tilted denominator coefficient cancels and the numerator
coefficient survives, eventual invertibility and a finite limit are incompatible. -/
theorem trunc_root_singular {n N k : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ 2 * N) {β : ℝ} (hβ : 0 < β) (gIn : ℝ) (c : Fin n → ℂ) :
    let gOut := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    let d := gIn - gOut
    rootWeight β gOut (localPhaseCoupling n d) = 0 →
    rootWeight β gOut (tilt c d) ≠ 0 →
    (∀ᶠ m in atTop, ZWindowTrunc n m N β gOut (localPhaseObs n d) ≠ 0) →
    ∀ L : ℂ, ¬ Tendsto (fun m => trunc n m N β gIn gOut c) atTop (𝓝 L) := by
  intro gOut d h0 h1 he L hL
  let A := Complex.exp (cSqSum (tilt c d) / (2 * (β : ℂ))) * rootWeight β gOut (tilt c d)
  have hnum : Tendsto (fun m => EWindowTrunc n m N β gOut (expObs (tilt c d)))
      atTop (𝓝 A) := tendsto_EWindowTrunc_at_root_expObs hn hN hk₁ hk₂ hβ (tilt c d)
  have hden := tendsto_EWindowTrunc_at_root_expObs hn hN hk₁ hk₂ hβ (localPhaseCoupling n d)
  change Tendsto (fun m => EWindowTrunc n m N β gOut (localPhaseObs n d)) atTop
    (𝓝 (Complex.exp _ * rootWeight β gOut (localPhaseCoupling n d))) at hden
  rw [h0, mul_zero] at hden
  have hprod := hL.mul hden
  rw [mul_zero] at hprod
  have hz : Tendsto (fun m => EWindowTrunc n m N β gOut (expObs (tilt c d)))
      atTop (𝓝 0) := by
    apply hprod.congr'
    filter_upwards [he] with m hm
    change (_ / ZWindowTrunc n m N β gOut (localPhaseObs n d)) *
        (ZWindowTrunc n m N β gOut (localPhaseObs n d) / _) = _
    rw [div_mul_div_cancel₀ hm]
    rfl
  exact mul_ne_zero (Complex.exp_ne_zero _) h1 (tendsto_nhds_unique hnum hz)

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

noncomputable section

open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

/-- Finite Fourier sum, analytically continued in the inverse total volume.
The linear coefficient u may also include the observable. -/
def chargePolynomial (N : ℕ) (g L : ℝ) (u z : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp (Complex.I * (g : ℂ) * (q : ℂ)) *
    Complex.exp (z * (-((L : ℂ) * (q : ℂ) ^ 2) + u * (q : ℂ)))

theorem chargePolynomial_phase_ne (N : ℕ) (g : ℝ) {L : ℝ} (hL : 0 < L)
    (v : ℝ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), chargePolynomial N g L (Complex.I * (v : ℂ)) z ≠ 0 := by
  let f := chargePolynomial N g L (Complex.I * (v : ℂ))
  have ha : AnalyticOnNhd ℂ f Set.univ := by
    intro z _
    unfold f chargePolynomial
    fun_prop
  have hlim : Tendsto (fun j : ℕ => f (j : ℂ)) atTop (𝓝 1) := by
    let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hsum : (∑ q ∈ s, if q = 0 then (1 : ℂ) else 0) = 1 := by simp [s]
    rw [← hsum]
    apply tendsto_finset_sum_complex s
    intro q _
    by_cases hq : q = 0
    · subst q
      simp
    · rw [ite_eq_right_iff.mpr (by simp [hq])]
      let r : ℂ := -((L : ℂ) * (q : ℂ) ^ 2) + Complex.I * (v : ℂ) * (q : ℂ)
      have hr : r.re < 0 := by
        have hreal : r = ((-(L * (q : ℝ) ^ 2) : ℝ) : ℂ) +
            ((v * (q : ℝ) : ℝ) : ℂ) * Complex.I := by dsimp [r]; push_cast; ring
        rw [hreal]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
          add_zero, neg_lt_zero]
        exact mul_pos hL (sq_pos_of_ne_zero (by exact_mod_cast hq))
      have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (x := Complex.exp r) (by rwa [Complex.norm_exp, Real.exp_lt_one_iff])).const_mul
          (Complex.exp (Complex.I * (g : ℂ) * (q : ℂ)))
      simpa only [mul_zero, Complex.exp_natCast_mul] using h
  rcases (ha 0 (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with he | he
  · have hid : f = (fun _ => 0) := ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) he
    rw [hid] at hlim
    exact (one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds)).elim
  · exact he

theorem trunc_factor {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (N : ℕ)
    {β : ℝ} (hβ : 0 < β) (g : ℝ) (c : Fin n → ℂ) :
    let p := n + m
    ZWindowTrunc n m N β g (expObs c) =
      (gVillainPer p β 0 : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c)^2 / (2 * (β : ℂ) * (p : ℂ))) *
        chargePolynomial N g (2 * Real.pi ^ 2 * β) (2 * (Real.pi : ℂ) * cSum c) (1 / (p : ℂ)) := by
  intro p
  unfold ZWindowTrunc chargePolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hg : (gVillainPer p β q : ℂ) = (gVillainPer p β 0 : ℂ) *
      Complex.exp (-((2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) / (p : ℂ)) * (q : ℂ) ^ 2)) := by
    unfold gVillainPer
    simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one]
    push_cast
    ring_nf
  rw [windowSectorInt_expObs hn hm hβ, show n + m = p from rfl, hg]
  set A := Complex.exp (Complex.I * (g : ℂ) * (q : ℂ))
  set G := (gVillainPer p β 0 : ℂ)
  have regroup (u v w y : ℂ) (h : u + v = w + y) :
      A * ((G * Complex.exp u) * Complex.exp v) =
        (G * Complex.exp w) * (A * Complex.exp y) := by
    calc
      _ = (A * G) * Complex.exp (u + v) := by rw [Complex.exp_add]; ring
      _ = _ := by rw [h, Complex.exp_add]; ring
  apply regroup
  push_cast
  ring

/-- Each real phase has an eventually invertible raw partition function at
every fixed cutoff, including a tuned Dirichlet root. -/
theorem trunc_phase_eventually_ne {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {β : ℝ} (hβ : 0 < β)
    (g d : ℝ) : ∀ᶠ m in atTop, ZWindowTrunc n m N β g (localPhaseObs n d) ≠ 0 := by
  let L := 2 * Real.pi ^ 2 * β
  have hL : 0 < L := by dsimp [L]; positivity
  have ht : Tendsto (fun m : ℕ => 1 / ((n + m : ℕ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat.comp
      (tendsto_add_const_left_nat n), ?_⟩
    filter_upwards with m
    exact one_div_ne_zero (by exact_mod_cast (show n + m ≠ 0 by omega))
  have hphase : 2 * (Real.pi : ℂ) * cSum (localPhaseCoupling n d) =
      Complex.I * (((n : ℝ) * d : ℝ) : ℂ) := by
    rw [cSum_localPhase]
    push_cast
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hπ]
  filter_upwards [ht.eventually (chargePolynomial_phase_ne N g hL ((n : ℝ) * d)),
    eventually_ge_atTop 1] with m he hm
  rw [localPhaseObs, trunc_factor hn hm N hβ, hphase]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (gVillainPer_pos
    (by omega : 1 ≤ n + m) hβ 0).ne') (Complex.exp_ne_zero _)) he

/-- At nonzero finite partition weight, the phase factors cancel for an observable whose net
linear coupling is zero. -/
theorem trunc_of_sum_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (N : ℕ) {β : ℝ}
    (hβ : 0 < β) (gIn gOut : ℝ) (c : Fin n → ℂ) (hc : cSum c = 0)
    (hD : ZWindowTrunc n m N β gOut (localPhaseObs n (gIn - gOut)) ≠ 0) :
    trunc n m N β gIn gOut c = windowOpenExp n β (gIn - gOut) (expObs c) := by
  let d := gIn - gOut
  let a := localPhaseCoupling n d
  let b := tilt c d
  have hs : cSum b = cSum a := by
    change (∑ p, (c p + a p)) = ∑ p, a p
    rw [Finset.sum_add_distrib, show (∑ p, c p) = 0 from hc, zero_add]
  have hw := open_retilt hβ 0 d c
  simp only [zero_add, localPhaseObs, windowOpenExp_expObs _ hβ, Complex.ofReal_zero,
    zero_div, mul_zero, zero_mul, add_zero] at hw
  change _ = windowOpenExp n β d (expObs c)
  rw [windowOpenExp_expObs _ hβ, ← hw]
  change ZWindowTrunc n m N β gOut (expObs b) / ZWindowTrunc n m N β gOut (expObs a) = _
  change ZWindowTrunc n m N β gOut (expObs a) ≠ 0 at hD
  apply (div_eq_iff hD).mpr
  rw [trunc_factor hn hm N hβ _ b, trunc_factor hn hm N hβ _ a, hs]
  simp only [Complex.exp_sub]
  change _ = (Complex.exp (cSqSum b / _) / Complex.exp (cSqSum a / _)) * _
  field_simp

/-- Fixed-cutoff tuned-root dichotomy. The denominator is eventually nonzero.
A finite limit exists precisely for observables with zero net coupling. -/
theorem tuned_root_iff {n N k : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ 2 * N) {β : ℝ} (hβ : 0 < β) (gIn : ℝ) (c : Fin n → ℂ) :
    let gOut := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
    let d := gIn - gOut
    rootWeight β gOut (localPhaseCoupling n d) = 0 →
    ((∃ L, Tendsto (fun m => trunc n m N β gIn gOut c) atTop (𝓝 L)) ↔ cSum c = 0) := by
  intro gOut d h0
  have he := trunc_phase_eventually_ne hn N hβ gOut d
  constructor
  · rintro ⟨L, hL⟩
    by_contra hc
    have ht : (Real.tan (gOut / 2) : ℂ) ≠ 0 := by
      intro ht
      simp [rootWeight, ht] at h0
    have hcoef : Complex.I * cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (Real.tan (gOut / 2) : ℂ) ≠ 0 :=
      mul_ne_zero (div_ne_zero (mul_ne_zero Complex.I_ne_zero hc) (mul_ne_zero
        (by exact_mod_cast Real.pi_ne_zero) (by exact_mod_cast hβ.ne'))) ht
    have hw : rootWeight β gOut (tilt c d) ≠ 0 := by
      have hsum : cSum (tilt c d) = cSum c + cSum (localPhaseCoupling n d) := by
        simp [tilt, cSum, Finset.sum_add_distrib]
      unfold rootWeight at *
      rw [hsum]
      intro h1
      apply hcoef
      linear_combination h1 - h0
    exact trunc_root_singular hn hN hk₁ hk₂ hβ gIn c h0 hw he L hL
  · intro hc
    refine ⟨windowOpenExp n β d (expObs c), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [he, eventually_ge_atTop 1] with m hm hm1
    exact (trunc_of_sum_zero hn hm1 N hβ gIn gOut c hc hm).symm

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

noncomputable section

open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

theorem sectorPhase_period (g : ℝ) (j q : ℤ) :
    Complex.exp (Complex.I * ((g + 2 * Real.pi * j : ℝ) : ℂ) * (q : ℂ)) =
      Complex.exp (Complex.I * (g : ℂ) * (q : ℂ)) := by
  have he : Complex.I * ((g + 2 * Real.pi * j : ℝ) : ℂ) * (q : ℂ) =
      Complex.I * (g : ℂ) * (q : ℂ) + ((j*q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem dirichlet_period (N : ℕ) (g : ℝ) (j : ℤ) :
    dirichletKernel N (g + 2 * Real.pi * j) = dirichletKernel N g := by
  simp only [dirichletKernel, sectorPhase_period]

/-- Every real Dirichlet zero is a translate of one of the nontrivial
(2N+1)-st roots. In particular there are none at cutoff zero. -/
theorem dirichlet_zero_iff (N : ℕ) (g : ℝ) :
    dirichletKernel N g = 0 ↔ ∃ k : ℕ, ∃ j : ℤ, 1 ≤ k ∧ k ≤ 2*N ∧
      g = 2 * Real.pi * k / (2 * (N : ℝ) + 1) + 2 * Real.pi * j := by
  constructor
  · intro hD
    have H := sin_mul_dirichletKernel N g
    rw [hD, mul_zero] at H
    obtain ⟨l,hl⟩ := Real.sin_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp H.symm)
    let M : ℤ := 2 * N + 1
    have hp : 0 < M := by dsimp [M]; positivity
    let j := l / M
    let k := (l % M).toNat
    have hk : (k : ℤ) = l % M := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
    have hku : k ≤ 2*N := by
      have h := Int.emod_lt_of_pos l hp
      dsimp only [M] at h hk
      omega
    have hlj : (k : ℤ) + (2*(N:ℤ)+1)*j = l := by
      dsimp only [j]; rw [hk]; exact Int.emod_add_mul_ediv l M
    have hljR : (k : ℝ) + (2*(N:ℝ)+1)*(j:ℝ) = (l:ℝ) := by exact_mod_cast hlj
    have hangle : g = 2 * Real.pi * k / (2 * (N : ℝ) + 1) + 2 * Real.pi * j := by
      rw [← hljR] at hl
      field_simp [show 2*(N:ℝ)+1 ≠ 0 by positivity]
      linarith only [hl]
    refine ⟨k,j,?_,hku,hangle⟩
    by_contra hk0
    have h0 : k = 0 := by omega
    simp only [h0, Nat.cast_zero, mul_zero, zero_div] at hangle
    rw [hangle, dirichlet_period] at hD
    simp [dirichletKernel] at hD
    omega
  · rintro ⟨k,j,hk₁,hk₂,rfl⟩
    rw [dirichlet_period]
    exact (dirichlet_at_root (by omega : 1 ≤ N) hk₁ hk₂).1

theorem trunc_partition_period (n m N : ℕ) (β g : ℝ) (j : ℤ) (F : (Fin n → ℝ) → ℂ) :
    ZWindowTrunc n m N β (g + 2 * Real.pi * j) F = ZWindowTrunc n m N β g F := by
  simp only [ZWindowTrunc, sectorPhase_period]

/-- Simultaneous integer-period translations of both angles preserve the
cutoff expectation at every finite volume. -/
theorem trunc_period (n m N : ℕ) (β gIn gOut : ℝ) (j : ℤ) (c : Fin n → ℂ) :
    trunc n m N β (gIn + 2*Real.pi*j) (gOut + 2*Real.pi*j) c = trunc n m N β gIn gOut c := by
  simp only [trunc, add_sub_add_right_eq_sub, trunc_partition_period]

theorem rootWeight_period {n : ℕ} (β g : ℝ) (j : ℤ) (c : Fin n → ℂ) :
    rootWeight β (g + 2*Real.pi*j) c = rootWeight β g c := by
  rw [rootWeight, rootWeight, show (g + 2*Real.pi*j)/2 = g/2 + j*Real.pi by ring, Real.tan_add_int_mul_pi]

/-- At every Dirichlet zero on the real line the root formula holds on the
physical nonzero-leading-denominator domain. -/
theorem trunc_any_root {n N : ℕ} (hn : 1 ≤ n) {β g : ℝ} (hb : 0 < β) (hD : dirichletKernel N g = 0)
    (gIn : ℝ) (c : Fin n → ℂ) (hF : rootWeight β g (localPhaseCoupling n (gIn-g)) ≠ 0) :
    Tendsto (fun m => trunc n m N β gIn g c) atTop (𝓝 (windowOpenExp n β (gIn-g) (expObs c) *
      (rootWeight β g (tilt c (gIn-g)) / rootWeight β g (localPhaseCoupling n (gIn-g))))) := by
  obtain ⟨k,j,hk₁,hk₂,hg⟩ := (dirichlet_zero_iff N g).mp hD
  let g₀ := 2 * Real.pi * k / (2 * (N : ℝ) + 1)
  let a := gIn - 2*Real.pi*j
  have hd : gIn - g = a - g₀ := by dsimp [a,g₀]; rw [hg]; ring
  have hW (b : Fin n → ℂ) : rootWeight β g b = rootWeight β g₀ b := by rw [hg,rootWeight_period]
  rw [hd,hW] at hF
  rw [hd,hW,hW]
  apply (trunc_root hn (by omega : 1 ≤ N) hk₁ hk₂ hb a c hF).2.congr
  intro m
  rw [hg]
  simpa only [a,g₀,sub_add_cancel] using (trunc_period n m N β a g₀ j c).symm

/-- At every tuned real Dirichlet zero a finite limit exists precisely when
the net coupling on the support is zero. -/
theorem tuned_any_root_iff {n N : ℕ} (hn : 1 ≤ n) {β g : ℝ} (hb : 0 < β) (hD : dirichletKernel N g = 0)
    (gIn : ℝ) (c : Fin n → ℂ) (hF : rootWeight β g (localPhaseCoupling n (gIn-g)) = 0) :
    (∃ L, Tendsto (fun m => trunc n m N β gIn g c) atTop (𝓝 L)) ↔ cSum c = 0 := by
  obtain ⟨k,j,hk₁,hk₂,hg⟩ := (dirichlet_zero_iff N g).mp hD
  let g₀ := 2 * Real.pi * k / (2 * (N : ℝ) + 1)
  let a := gIn - 2*Real.pi*j
  have hd : gIn - g = a - g₀ := by dsimp [a,g₀]; rw [hg]; ring
  rw [hd,hg,rootWeight_period] at hF
  have hf (m : ℕ) : trunc n m N β gIn g c = trunc n m N β a g₀ c := by
    rw [hg]
    simpa only [a,g₀,sub_add_cancel] using trunc_period n m N β a g₀ j c
  simp_rw [hf]
  exact tuned_root_iff hn (by omega : 1 ≤ N) hk₁ hk₂ hb a c hF

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

noncomputable section

open LeanHEP Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

/-- Extend an observable on k plaquettes by zero couplings on r new plaquettes. -/
def extend {k : ℕ} (c : Fin k → ℂ) (r : ℕ) : Fin (k + r) → ℂ :=
  Fin.append c (fun _ => 0)

theorem cSum_extend {k : ℕ} (c : Fin k → ℂ) (r : ℕ) :
    cSum (extend c r) = cSum c := by simp [extend, cSum, Fin.sum_univ_add]

theorem open_extend {k : ℕ} {β : ℝ} (hb : 0 < β) (g : ℝ) (c : Fin k → ℂ) (r : ℕ) :
    windowOpenExp (k+r) β g (expObs (extend c r)) = windowOpenExp k β g (expObs c) := by
  simp [windowOpenExp_expObs _ hb, cSum, cSqSum, extend, Fin.sum_univ_add]

/-- After taking the exterior limit on a single branch, extending the window
preserves the expectation on its original support. -/
theorem grow_full_branch {k : ℕ} (hk : 1 ≤ k) {β g : ℝ} (hb : 0 < β)
    (hlo : -Real.pi < g) (hhi : g < Real.pi) (j : ℤ) (gIn : ℝ) (c : Fin k → ℂ) :
    IteratedLimit (fun r m => full (k+r) m β gIn (g + 2 * Real.pi * j) (extend c r))
      atTop atTop (windowOpenExp k β (gIn - 2 * Real.pi * j) (expObs c)) := by
  refine ⟨_, .of_forall (fun r => ?_), tendsto_const_nhds⟩
  simpa only [open_extend hb] using full_branch (by omega : 1 ≤ k+r) hb hlo hhi j gIn (extend c r)

theorem grow_trunc_regular {k : ℕ} (hk : 1 ≤ k) (N : ℕ) {β g : ℝ} (hb : 0 < β)
    (hD : dirichletKernel N g ≠ 0) (gIn : ℝ) (c : Fin k → ℂ) :
    IteratedLimit (fun r m => trunc (k+r) m N β gIn g (extend c r))
      atTop atTop (windowOpenExp k β (gIn - g) (expObs c)) := by
  refine ⟨_, .of_forall (fun r => ?_), tendsto_const_nhds⟩
  simpa only [open_extend hb] using
    (trunc_regular (by omega : 1 ≤ k+r) N hb hD gIn (extend c r)).2

theorem cos_ratio (x y : ℂ) :
    Complex.cos (x + y * Complex.I) / Complex.cos (y * Complex.I) =
      (Complex.exp (x * Complex.I) * Complex.exp (-2*y) + Complex.exp (-x * Complex.I)) /
        (Complex.exp (-2*y) + 1) := by
  have ha : (x + y * Complex.I) * Complex.I = x * Complex.I - y := by
    rw [add_mul, mul_assoc, Complex.I_mul_I]; ring
  have hb : -(x + y * Complex.I) * Complex.I = -x * Complex.I + y := by
    rw [neg_mul, ha]; ring
  have hc : y * Complex.I * Complex.I = -y := by rw [mul_assoc, Complex.I_mul_I]; ring
  have hd : -(y * Complex.I) * Complex.I = y := by rw [neg_mul, hc, neg_neg]
  have h2 : Complex.exp (-2*y) = (Complex.exp y)⁻¹ ^ 2 := by
    rw [show -2*y = -y + -y by ring, Complex.exp_add, Complex.exp_neg, pow_two]
  rw [Complex.cos, Complex.cos, ha, hb, hc, hd, Complex.exp_sub, Complex.exp_add,
    Complex.exp_neg, h2]
  set e := Complex.exp y
  have he : e ≠ 0 := Complex.exp_ne_zero _
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0)]
  have heq : (Complex.exp (x*Complex.I) / e + Complex.exp (-x*Complex.I) * e) =
      (Complex.exp (x*Complex.I) * e⁻¹^2 + Complex.exp (-x*Complex.I)) * e := by
    field_simp
  have hden : e⁻¹ + e = (e⁻¹ ^ 2 + 1) * e := by field_simp
  rw [heq, hden, mul_div_mul_right _ _ he]

theorem cos_ratio_pos (x : ℂ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => Complex.cos (x + ((n : ℂ) * (a : ℂ)) * Complex.I) /
      Complex.cos (((n : ℂ) * (a : ℂ)) * Complex.I)) atTop (𝓝 (Complex.exp (-x * Complex.I))) := by
  let z : ℂ := Complex.exp ((-2*a : ℝ) : ℂ)
  have hz : ‖z‖ < 1 := by simp only [z, Complex.norm_exp, Complex.ofReal_re, Real.exp_lt_one_iff]; linarith
  have hsmall : Tendsto (fun n : ℕ => Complex.exp (-2*((n : ℂ) * (a : ℂ)))) atTop (𝓝 0) := by
    apply (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).congr
    intro n
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [cos_ratio]
  have h := ((hsmall.const_mul (Complex.exp (x*Complex.I))).add_const
    (Complex.exp (-x*Complex.I))).div (hsmall.add_const 1) (by norm_num)
  rw [mul_zero, zero_add, zero_add, div_one] at h
  exact h.congr fun _ => rfl

theorem cos_ratio_cases (x : ℂ) (a : ℝ) :
    Tendsto (fun n : ℕ => Complex.cos (x + ((n : ℂ) * (a : ℂ)) * Complex.I) /
      Complex.cos (((n : ℂ) * (a : ℂ)) * Complex.I)) atTop
      (𝓝 (if 0 < a then Complex.exp (-x * Complex.I) else
        if a < 0 then Complex.exp (x * Complex.I) else Complex.cos x)) := by
  rcases lt_trichotomy 0 a with ha | ha | ha
  · simpa [ha] using cos_ratio_pos x ha
  · subst a
    simp
  · simp only [ha.not_gt, ↓reduceIte, ha]
    have H := cos_ratio_pos (-x) (neg_pos.mpr ha)
    rw [neg_neg] at H
    apply H.congr
    intro n
    push_cast
    have H (v : ℂ) : -x + v * -(a : ℂ) * Complex.I = -(x + v * (a : ℂ) * Complex.I) := by ring
    rw [H, Complex.cos_neg, show (n : ℂ) * -(a : ℂ) * Complex.I = -((n : ℂ) * (a : ℂ) * Complex.I) by ring,
      Complex.cos_neg]

/-- At the crossing, a persistent phase difference selects one of the two modes
on a fixed support. Equal angles give the symmetric two-mode factor. -/
theorem grow_full_crossing {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hb : 0 < β)
    (j : ℤ) (gIn : ℝ) (c : Fin k → ℂ) :
    let gOut := Real.pi + 2 * Real.pi * j
    let d := gIn - gOut
    let x := cSum c / (2 * (β : ℂ))
    IteratedLimit (fun r m => full (k+r) m β gIn gOut (extend c r)) atTop atTop
      (windowOpenExp k β d (expObs c) *
        (if 0 < d then Complex.exp (-x * Complex.I) else
          if d < 0 then Complex.exp (x * Complex.I) else Complex.cos x)) := by
  intro gOut d x
  let a := d / (4 * Real.pi * β)
  have ha (r : ℕ) : cSum (localPhaseCoupling (k+r) d) / (2 * (β : ℂ)) =
      (((k+r : ℕ) : ℂ) * (a : ℂ)) * Complex.I := by rw [cSum_localPhase]; dsimp [a]; push_cast; ring
  have hx (r : ℕ) : cSum (tilt (extend c r) d) / (2 * (β : ℂ)) =
      x + (((k+r : ℕ) : ℂ) * (a : ℂ)) * Complex.I := by
    have hs : cSum (tilt (extend c r) d) = cSum (extend c r) + cSum (localPhaseCoupling (k+r) d) := by
      simp [tilt, cSum, Finset.sum_add_distrib]
    rw [hs, add_div, cSum_extend, ha]
  have hapos : 0 < a ↔ 0 < d := div_pos_iff_of_pos_right (by positivity)
  have haneg : a < 0 ↔ d < 0 := by
    simp only [a, div_lt_iff₀ (show 0 < 4 * Real.pi * β by positivity), zero_mul]
  refine ⟨fun r => windowOpenExp k β d (expObs c) *
      (Complex.cos (x + (((k+r : ℕ) : ℂ) * (a : ℂ)) * Complex.I) /
        Complex.cos ((((k+r : ℕ) : ℂ) * (a : ℂ)) * Complex.I)), .of_forall (fun r => ?_), ?_⟩
  · have H := full_crossing (by omega : 1 ≤ k+r) hb j gIn (extend c r)
    change Tendsto _ _ (𝓝 (windowOpenExp (k+r) β d _ *
       (tieWeight β (tilt (extend c r) d) / tieWeight β (localPhaseCoupling (k+r) d)))) at H
    rw [open_extend hb, tieWeight, tieWeight, hx r, ha r] at H
    exact H
  · have H := ((cos_ratio_cases x a).comp (tendsto_add_const_left_nat k)).const_mul
      (windowOpenExp k β d (expObs c))
    simpa only [hapos, haneg, Function.comp_def] using H
end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

noncomputable section

open LeanHEP Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

/-- Ratio of affine functions of the window size with a common nonzero slope. -/
theorem affine_ratio {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    (∀ᶠ n : ℕ in atTop, 1 - (n : ℂ) * a ≠ 0) ∧
      Tendsto (fun n : ℕ => (b - (n : ℂ) * a) / (1 - (n : ℂ) * a)) atTop (𝓝 1) := by
  have hd := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).sub_const a
  have hu := (tendsto_const_div_atTop_nhds_zero_nat b).sub_const a
  rw [zero_sub] at hd hu
  have he := hd.eventually_ne (neg_ne_zero.mpr ha)
  have heq (n : ℕ) (hn : (n : ℂ) ≠ 0) (C : ℂ) :
      C - (n : ℂ) * a = (C / (n : ℂ) - a) * (n : ℂ) := by field_simp
  have hd' : ∀ᶠ n : ℕ in atTop, 1 - (n : ℂ) * a ≠ 0 := by
    filter_upwards [he, eventually_ne_atTop 0] with n hh hn
    have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [heq n hc]
    exact mul_ne_zero hh hc
  refine ⟨hd', ?_⟩
  have h := hu.div hd (neg_ne_zero.mpr ha)
  rw [div_self (neg_ne_zero.mpr ha)] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [heq n hc b, heq n hc 1, mul_div_mul_right _ _ hc]
  rfl

/-- With a finite-support observable, a nonzero phase difference washes out
the fixed-cutoff root correction as the window grows. For a uniform angle
the correction retains its finite-window value. -/
theorem grow_trunc_root {k N j : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (hj₁ : 1 ≤ j)
    (hj₂ : j ≤ 2*N) {β : ℝ} (hb : 0 < β) (gIn : ℝ) (c : Fin k → ℂ) :
    let g := 2 * Real.pi * (j : ℝ) / (2 * (N : ℝ) + 1)
    let d := gIn - g
    IteratedLimit (fun r m => trunc (k+r) m N β gIn g (extend c r)) atTop atTop
      (windowOpenExp k β d (expObs c) * (if d = 0 then rootWeight β g c else 1)) := by
  intro g d
  let a := (d : ℂ) / (2 * (Real.pi : ℂ)^2 * (β : ℂ)) * (Real.tan (g/2) : ℂ)
  have hm (r : ℕ) : rootWeight β g (localPhaseCoupling (k+r) d) =
      1 - ((k+r : ℕ) : ℂ) * a := by
    rw [rootWeight_phase]
    dsimp [a]
    push_cast
    ring
  have hu (r : ℕ) : rootWeight β g (tilt (extend c r) d) =
      rootWeight β g c - ((k+r : ℕ) : ℂ) * a := by
    have hs : cSum (tilt (extend c r) d) = cSum c + cSum (localPhaseCoupling (k+r) d) := by
      simp only [tilt, cSum, Finset.sum_add_distrib]
      rw [← cSum, cSum_extend]
      rfl
    have h := hm r
    unfold rootWeight at *
    rw [hs]
    linear_combination h
  let f (r : ℕ) := windowOpenExp k β d (expObs c) *
      ((rootWeight β g c - ((k+r : ℕ) : ℂ) * a) / (1 - ((k+r : ℕ) : ℂ) * a))
  have hi (r : ℕ) (hr : 1 - ((k+r : ℕ) : ℂ) * a ≠ 0) :
      Tendsto (fun m => trunc (k+r) m N β gIn g (extend c r)) atTop (𝓝 (f r)) := by
    have H := (trunc_root (by omega : 1 ≤ k+r) hN hj₁ hj₂ hb gIn (extend c r)
      (by change rootWeight β g (localPhaseCoupling (k+r) d) ≠ 0; rwa [hm])).2
    change Tendsto _ _ (𝓝 (windowOpenExp (k+r) β d (expObs (extend c r)) *
      (rootWeight β g (tilt (extend c r) d) / rootWeight β g (localPhaseCoupling (k+r) d)))) at H
    rw [open_extend hb, hu r, hm r] at H
    exact H
  by_cases ha : a = 0
  · have H0 : ∀ r, f r = windowOpenExp k β d (expObs c) * rootWeight β g c := by simp [f, ha]
    have hfix : (if d = 0 then rootWeight β g c else 1) = rootWeight β g c := by
      split_ifs with h
      · rfl
      · have ht : (Real.tan (g/2) : ℂ) = 0 := by
          exact (mul_eq_zero.mp ha).resolve_left (div_ne_zero (by exact_mod_cast h)
            (by exact_mod_cast (show 2 * Real.pi^2 * β ≠ 0 by positivity)))
        simp [rootWeight, ht]
    rw [hfix]
    refine ⟨f, .of_forall (fun r => hi r (by simp [ha])), tendsto_const_nhds.congr (fun r => (H0 r).symm)⟩
  · have hd : d ≠ 0 := by intro h; apply ha; simp [a, h]
    simp only [hd, ↓reduceIte, mul_one]
    obtain ⟨he, hlim⟩ := affine_ratio ha (rootWeight β g c)
    refine ⟨f, ?_, ?_⟩
    · filter_upwards [(tendsto_add_const_left_nat k).eventually he] with r hr
      exact hi r hr
    · have h := (hlim.comp (tendsto_add_const_left_nat k)).const_mul (windowOpenExp k β d (expObs c))
      simpa only [mul_one, f, Function.comp_def] using h

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

noncomputable section
open Filter Topology LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.GasSector

/-- Local charge weight with the phases of both regions at fixed total charge. -/
def localTerm (A a h : ℝ) (d j : ℤ) : ℂ :=
  phaseExp a ^ j * phaseExp h ^ (d-j) * T001_103.kernel j A

/-- Two-region partition function at fixed total charge. -/
def sector (A B a h : ℝ) (d : ℤ) : ℂ :=
  ∑' j : ℤ, localTerm A a h d j * T001_103.kernel (d-j) B

/-- Finite symmetric sum over total charge. -/
def window (A B a h : ℝ) (N : ℕ) : ℂ :=
  ∑ d ∈ sectorWindow N, sector A B a h d

lemma sector_summable (A B a h : ℝ) (d : ℤ) :
    Summable (fun j : ℤ => localTerm A a h d j * T001_103.kernel (d-j) B) := by
  have hu (θ : ℝ) : ‖phaseExp θ‖ = 1 := by simp [phaseExp, Complex.norm_exp]
  apply Summable.of_norm
  simpa only [localTerm, norm_mul, norm_zpow, hu, one_zpow, one_mul] using
    (T001_103.split_sum A B d).summable.norm

lemma localTerm_factor (A a h : ℝ) (d j : ℤ) :
    localTerm A a h d j =
      phaseExp h ^ d * (phaseExp (a-h) ^ j * T001_103.kernel j A) := by
  have hp : phaseExp a ^ j * phaseExp h ^ (d-j) =
      phaseExp h ^ d * phaseExp (a-h) ^ j := by
    simp only [phaseExp_zpow, ← Complex.exp_add, Complex.ofReal_sub, Int.cast_sub]
    congr 1
    ring
  rw [localTerm, hp, mul_assoc]

lemma localTerm_sum (A a h : ℝ) (d : ℤ) :
    HasSum (localTerm A a h d)
      (phaseExp h ^ d * (T001_103.partition A (a-h) : ℂ)) :=
  ((BesselKernel.transform (2*A) (a-h)).mul_left (phaseExp h ^ d)).congr_fun
    (localTerm_factor A a h d)

lemma norm_normalized_le (n : ℤ) {x : ℝ} (hx : 0 < x) : ‖normalized n x‖ ≤ 1 := by
  have hpos := besselI_zero_pos x
  rw [normalized, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (T001_92.besselI_pos n hx).le hpos.le), div_le_one hpos]
  unfold besselI
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  rw [coeff_zero]
  exact intervalIntegral.integral_mono_on Real.pi_pos.le
    ((kernel_cont n x).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (x * Real.cos t))).intervalIntegrable _ _)
    (fun t _ => mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _))

lemma sector_scaled (A B a h : ℝ) (d : ℤ) :
    sector A B a h d / T001_103.kernel 0 B =
      ∑' j : ℤ, localTerm A a h d j * normalized (d-j) (2*B) := by
  rw [sector, ← tsum_div_const]
  simp only [T001_103.kernel, normalized, Complex.ofReal_div, mul_div_assoc]

/-- Removing the common order-zero weight leaves the fixed charge phase and the
Fourier transform of the local Bessel weights. -/
theorem sector_scaled_limit (A a h : ℝ) (d : ℤ) :
    Tendsto (fun B => sector A B a h d / T001_103.kernel 0 B) atTop
      (𝓝 (phaseExp h ^ d * (T001_103.partition A (a-h) : ℂ))) := by
  simp only [sector_scaled, ← (localTerm_sum A a h d).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (localTerm_sum A a h d).summable.norm ?_ ?_
  · intro j
    have ht : Tendsto (fun B : ℝ => 2 * B) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    simpa only [Function.comp_apply, mul_one] using
      (((normalized_asymptotic.tendsto_one (d-j)).comp ht).const_mul (localTerm A a h d j))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB j
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_normalized_le _ (by positivity))

/-- Generating function obtained by shifting the local angle by `s`. -/
def localGenerating (A a h s : ℝ) : ℂ :=
  (Real.exp (2*A*(Real.cos (a+s-h) - Real.cos (a-h))) : ℝ)

lemma partition_ratio (A a h s : ℝ) :
    (T001_103.partition A (a+s-h) : ℂ) / (T001_103.partition A (a-h) : ℂ) =
      localGenerating A a h s := by
  rw [← Complex.ofReal_div, localGenerating, mul_sub, Real.exp_sub]
  rfl

lemma partition_ne (A θ : ℝ) : (T001_103.partition A θ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

lemma kernel_zero_ne (B : ℝ) : T001_103.kernel 0 B ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (besselI_zero_pos _).ne'

/-- In every fixed total-charge sector the original denominator is nonzero
on a tail, and the shifted partition ratio has the local generating limit. -/
theorem fixed_sector (A a h s : ℝ) (d : ℤ) :
    (∀ᶠ B : ℝ in atTop, sector A B a h d ≠ 0) ∧
    Tendsto (fun B => sector A B (a+s) h d / sector A B a h d) atTop
      (𝓝 (localGenerating A a h s)) := by
  have hp := zpow_ne_zero d (phaseExp_ne_zero h)
  have hd := sector_scaled_limit A a h d
  have hz := mul_ne_zero hp (partition_ne A (a-h))
  constructor
  · filter_upwards [hd.eventually_ne hz] with B hB
    exact fun H => hB (by simp [H])
  · have hl := (sector_scaled_limit A (a+s) h d).div hd hz
    rw [mul_div_mul_left _ _ hp, partition_ratio] at hl
    exact hl.congr fun B => div_div_div_cancel_right₀ (kernel_zero_ne B) _ _

lemma window_scaled_limit (A a h : ℝ) (N : ℕ) :
    Tendsto (fun B => window A B a h N / T001_103.kernel 0 B) atTop
      (𝓝 (phaseWindowSum h N * (T001_103.partition A (a-h) : ℂ))) := by
  simp only [window, Finset.sum_div, phaseWindowSum_eq_zpow, Finset.sum_mul]
  exact tendsto_finsetSum _ fun d _ => sector_scaled_limit A a h d

/-- At a regular fixed cutoff the finite-volume denominator is eventually
nonzero, and the generating limit agrees with every fixed sector. -/
theorem regular_window (A a h s : ℝ) (N : ℕ) (hN : phaseWindowSum h N ≠ 0) :
    (∀ᶠ B : ℝ in atTop, window A B a h N ≠ 0) ∧
    Tendsto (fun B => window A B (a+s) h N / window A B a h N) atTop
      (𝓝 (localGenerating A a h s)) := by
  have hd := window_scaled_limit A a h N
  have hz := mul_ne_zero hN (partition_ne A (a-h))
  constructor
  · filter_upwards [hd.eventually_ne hz] with B hB
    exact fun H => hB (by simp [H])
  · have hl := (window_scaled_limit A (a+s) h N).div hd hz
    rw [mul_div_mul_left _ _ hN, partition_ratio] at hl
    exact hl.congr fun B => div_div_div_cancel_right₀ (kernel_zero_ne B) _ _

end LeanHEP.Topics.StrongCP.Extensions.T001_185.GasSector
end

noncomputable section
/-! ## Unrestricted dilute gas with two local angles

The two Poisson count pairs are independent before conditioning. All moments below
are sums of these weights. The angles include the flavour sign as in T001-103.
-/

open Filter Topology LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_103

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.GasFull

abbrev Counts := ℕ × ℕ

def totalCharge (p : Counts × Counts) : ℤ := charge p.1 + charge p.2

/-- The two arguments A and B stand for κ times the respective regional volumes. -/
def weight (A B a b : ℝ) (p : Counts × Counts) : ℂ :=
  weighted A a p.1 * weighted B b p.2

def Z (A B a b : ℝ) : ℂ := ∑' p, weight A B a b p

theorem sum_weight (A B a b : ℝ) :
    HasSum (weight A B a b) ((partition A a : ℂ) * (partition B b : ℂ)) :=
  BesselKernel.product (full_sum A a) (full_sum B b)

/-- Absolute convergence permits regrouping the unrestricted four-count sum by total sector. -/
theorem by_total_sector {f : Counts × Counts → ℂ} {m : ℂ} (h : HasSum f m) :
    HasSum (fun d : ℤ => ∑' p : totalCharge ⁻¹' {d}, f p) m :=
  h.tsum_fiberwise totalCharge

lemma partition_nonzero (A a : ℝ) : (partition A a : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem Z_ne_zero (A B a b : ℝ) : Z A B a b ≠ 0 := by
  rw [Z, (sum_weight A B a b).tsum_eq]
  exact mul_ne_zero (partition_nonzero A a) (partition_nonzero B b)

/-- A source supported in the window shifts its angle alone. -/
theorem inserted_sum (A B a b s : ℝ) :
    HasSum (fun p : Counts × Counts => phaseExp s ^ charge p.1 * weight A B a b p)
      ((partition A (a+s) : ℂ) * (partition B b : ℂ)) := by
  have hadd : phaseExp (a+s) = phaseExp s * phaseExp a := by
    simp only [phaseExp, Complex.ofReal_add, mul_add, Complex.exp_add]
    exact mul_comm _ _
  refine (sum_weight A B (a+s) b).congr_fun fun p => ?_
  simp only [weight, weighted, hadd, mul_zpow]
  ring

def characteristic (A B a b s : ℝ) : ℂ :=
  (∑' p : Counts × Counts, phaseExp s ^ charge p.1 * weight A B a b p) / Z A B a b

theorem characteristic_eq (A B a b s : ℝ) :
    characteristic A B a b s = (Real.exp (2*A*(Real.cos (a+s) - Real.cos a)) : ℂ) := by
  rw [characteristic, (inserted_sum A B a b s).tsum_eq, Z, (sum_weight A B a b).tsum_eq,
    mul_div_mul_right _ _ (partition_nonzero B b), ← Complex.ofReal_div, partition, partition,
    ← Real.exp_sub, mul_sub]

def localMoment (A B a b : ℝ) (n : ℕ) : ℂ :=
  (∑' p : Counts × Counts, (charge p.1 : ℂ)^n * weight A B a b p) / Z A B a b

lemma factor_local {A a : ℝ} (B b : ℝ) {f : Counts → ℂ} {m : ℂ}
    (h : HasSum (fun p => f p * weighted A a p) m) :
    (∑' p : Counts × Counts, f p.1 * weight A B a b p) / Z A B a b =
      m / (partition A a : ℂ) := by
  have hprod := BesselKernel.product h (full_sum B b)
  simp only [mul_assoc] at hprod
  rw [show (∑' p : Counts × Counts, f p.1 * weight A B a b p) =
    m * (partition B b : ℂ) from hprod.tsum_eq, Z, (sum_weight A B a b).tsum_eq,
    mul_div_mul_right _ _ (partition_nonzero B b)]

theorem first_eq (A B a b : ℝ) :
    localMoment A B a b 1 = ((2*A*Real.sin a : ℝ) : ℂ) * Complex.I := by
  simpa only [localMoment, pow_one, mul_div_cancel_right₀ _ (partition_nonzero A a)] using
    factor_local B b (full_first A a)

theorem second_eq (A B a b : ℝ) :
    localMoment A B a b 2 = ((2*A*Real.cos a - (2*A*Real.sin a)^2 : ℝ) : ℂ) := by
  simpa only [localMoment, mul_div_cancel_right₀ _ (partition_nonzero A a)] using
    factor_local B b (full_second A a)

def meanDensity (κ V W a b : ℝ) : ℂ :=
  localMoment (κ*V) (κ*W) a b 1 / (V : ℂ)

def localConnected (κ V W a b : ℝ) : ℂ :=
  (localMoment (κ*V) (κ*W) a b 2 - localMoment (κ*V) (κ*W) a b 1 ^ 2) / (V : ℂ)

theorem mean_density_eq (κ W a b : ℝ) {V : ℝ} (hV : 0 < V) :
    meanDensity κ V W a b = ((2*κ*Real.sin a : ℝ) : ℂ) * Complex.I := by
  rw [meanDensity, first_eq]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hV.ne']

theorem connected_eq (κ W a b : ℝ) {V : ℝ} (hV : 0 < V) :
    localConnected κ V W a b = ((2*κ*Real.cos a : ℝ) : ℂ) := by
  simp only [localConnected, first_eq, second_eq, mul_pow, Complex.I_sq]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hV.ne']
  ring

theorem raw_susceptibility_eq (κ W a b : ℝ) {V : ℝ} (hV : 0 < V) :
    localMoment (κ*V) (κ*W) a b 2 / (V : ℂ) =
      ((2*κ*Real.cos a - 4*κ^2*V*(Real.sin a)^2 : ℝ) : ℂ) := by
  rw [second_eq, ← Complex.ofReal_div]
  congr 1
  field_simp
  ring

theorem local_response (κ W a b : ℝ) {V : ℝ} (hV : 0 < V) :
    HasDerivAt (fun x => meanDensity κ V W x b)
      (localConnected κ V W a b * Complex.I) a := by
  simp only [mean_density_eq _ _ _ _ hV, connected_eq _ _ _ _ hV]
  exact (((Real.hasDerivAt_sin a).const_mul (2*κ)).ofReal_comp).mul_const Complex.I

theorem exterior_mean (κ a b : ℝ) {V : ℝ} (hV : 0 < V) :
    Tendsto (fun W : ℝ => meanDensity κ V W a b) atTop
      (𝓝 (((2*κ*Real.sin a : ℝ) : ℂ) * Complex.I)) := by
  simp only [mean_density_eq _ _ _ _ hV]
  exact tendsto_const_nhds

theorem exterior_connected (κ a b : ℝ) {V : ℝ} (hV : 0 < V) :
    Tendsto (fun W : ℝ => localConnected κ V W a b) atTop (𝓝 ((2*κ*Real.cos a : ℝ) : ℂ)) := by
  simp only [connected_eq _ _ _ _ hV]
  exact tendsto_const_nhds

theorem response_after_exterior (κ a b : ℝ) {V : ℝ} (hV : 0 < V) :
    HasDerivAt (fun x => limUnder atTop (fun W : ℝ => meanDensity κ V W x b))
      (((2*κ*Real.cos a : ℝ) : ℂ) * Complex.I) a := by
  simp only [(exterior_mean _ _ _ hV).limUnder_eq]
  exact (((Real.hasDerivAt_sin a).const_mul (2*κ)).ofReal_comp).mul_const Complex.I

theorem uniform_window (A B a b s : ℝ) :
    characteristic A B a b s = characteristic A B a a s := by
  rw [characteristic_eq, characteristic_eq]

/-- At any exterior volume, the raw moment per growing window volume has an
unbounded negative real part when the interior mean density is nonzero. -/
theorem growing_raw_nonzero {κ : ℝ} (hk : 0 < κ) {a : ℝ} (ha : Real.sin a ≠ 0)
    (W : ℝ → ℝ) (b : ℝ) :
    Tendsto (fun V : ℝ => (localMoment (κ*V) (κ*W V) a b 2 / (V : ℂ)).re) atTop atBot := by
  refine tendsto_atBot.mpr fun M => ?_
  have hC : 0 < 4*κ^2*(Real.sin a)^2 := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop ((2*κ*Real.cos a - M) / (4*κ^2*(Real.sin a)^2))] with V hV hbound
  rw [raw_susceptibility_eq _ _ _ _ hV, Complex.ofReal_re]
  have h := (div_le_iff₀ hC).mp hbound
  linarith only [h]

theorem growing_raw_zero (κ : ℝ) {a : ℝ} (ha : Real.sin a = 0) (W : ℝ → ℝ) (b : ℝ) :
    Tendsto (fun V : ℝ => localMoment (κ*V) (κ*W V) a b 2 / (V : ℂ)) atTop
      (𝓝 ((2*κ*Real.cos a : ℝ) : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  simp [raw_susceptibility_eq _ _ _ _ hV, ha]

/-- Take the exterior volume to infinity first, then the interior volume. At every positive
interior volume the local connected susceptibility already equals 2κ cos(a). -/
theorem growing_window (κ a b : ℝ) :
    Tendsto (fun V : ℝ => limUnder atTop (fun W : ℝ => localConnected κ V W a b))
      atTop (𝓝 ((2*κ*Real.cos a : ℝ) : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  symm
  apply Filter.Tendsto.limUnder_eq
  simpa only [connected_eq _ _ _ _ hV] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => ((2*κ*Real.cos a : ℝ) : ℂ)) atTop _)

/-- The source s is varied throughout both regions in the global response. -/
def uniformLogZ (A B a b s : ℝ) : ℝ := Real.log (Z A B (a+s) (b+s)).re

theorem uniform_log_eq (A B a b s : ℝ) :
    uniformLogZ A B a b s = 2*A*Real.cos (a+s) + 2*B*Real.cos (b+s) := by
  rw [uniformLogZ, Z, (sum_weight A B (a+s) (b+s)).tsum_eq, ← Complex.ofReal_mul,
    Complex.ofReal_re, partition, partition, ← Real.exp_add, Real.log_exp]

lemma uniform_slope (A B a b : ℝ) :
    deriv (uniformLogZ A B a b) =
      fun s => 2*A*(-Real.sin (a+s)) + 2*B*(-Real.sin (b+s)) := by
  simp only [funext (uniform_log_eq A B a b)]
  funext s
  have cosine (x : ℝ) : HasDerivAt (fun y => Real.cos (x+y)) (-Real.sin (x+s)) s := by
    simpa using ((hasDerivAt_id' s).const_add x).cos
  exact (((cosine a).const_mul (2*A)).add ((cosine b).const_mul (2*B))).deriv

def globalConnected (κ V W a b : ℝ) : ℝ :=
  -deriv (deriv (uniformLogZ (κ*V) (κ*W) a b)) 0 / (V+W)

theorem global_eq (κ V W a b : ℝ) (hvol : V+W ≠ 0) :
    globalConnected κ V W a b =
      2*κ*Real.cos b + (2*κ*V*(Real.cos a - Real.cos b)) / (V+W) := by
  have sine (x : ℝ) : HasDerivAt (fun y => -Real.sin (x+y)) (-Real.cos x) 0 := by
    simpa [Pi.neg_def] using! ((hasDerivAt_id' (0 : ℝ)).const_add x).sin.neg
  have h2 : deriv (fun s : ℝ => 2*(κ*V)*(-Real.sin (a+s)) +
      2*(κ*W)*(-Real.sin (b+s))) 0 =
      2*(κ*V)*(-Real.cos a) + 2*(κ*W)*(-Real.cos b) :=
    (((sine a).const_mul (2*(κ*V))).add ((sine b).const_mul (2*(κ*W)))).deriv
  rw [globalConnected, uniform_slope, h2]
  field_simp
  ring

theorem global_limit (κ V a b : ℝ) :
    Tendsto (fun W : ℝ => globalConnected κ V W a b) atTop (𝓝 (2*κ*Real.cos b)) := by
  have h := (tendsto_id.const_div_atTop (2*κ*V*(Real.cos a - Real.cos b))).comp
    (tendsto_atTop_add_const_left atTop V tendsto_id)
  have h' := h.const_add (2*κ*Real.cos b)
  rw [add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (-V)] with W hW
  exact (global_eq κ V W a b (by linarith)).symm

/-- In the global moments the observable is the sum of the two integer charges. -/
def totalMoment (A B a b : ℝ) (n : ℕ) : ℂ :=
  (∑' p : Counts × Counts, (totalCharge p : ℂ)^n * weight A B a b p) / Z A B a b

theorem total_first_sum (A B a b : ℝ) :
    HasSum (fun p : Counts × Counts => (totalCharge p : ℂ) * weight A B a b p)
      (((2*A*Real.sin a + 2*B*Real.sin b : ℝ) : ℂ) * Complex.I * Z A B a b) := by
  have h := (BesselKernel.product (full_first A a) (full_sum B b)).add
    (BesselKernel.product (full_sum A a) (full_first B b))
  rw [Z, (sum_weight A B a b).tsum_eq]
  convert h using 1
  · ext p : 1
    simp only [totalCharge, Int.cast_add, weight]
    ring
  · push_cast
    ring

theorem total_second_sum (A B a b : ℝ) :
    HasSum (fun p : Counts × Counts => (totalCharge p : ℂ)^2 * weight A B a b p)
      (((2*A*Real.cos a + 2*B*Real.cos b - (2*A*Real.sin a + 2*B*Real.sin b)^2 : ℝ) : ℂ) *
        Z A B a b) := by
  have h := ((BesselKernel.product (full_second A a) (full_sum B b)).add
    ((BesselKernel.product (full_first A a) (full_first B b)).mul_left 2)).add
    (BesselKernel.product (full_sum A a) (full_second B b))
  rw [Z, (sum_weight A B a b).tsum_eq]
  convert h using 1
  · ext p : 1
    simp only [totalCharge, Int.cast_add, weight]
    ring
  · push_cast
    ring_nf
    simp [Complex.I_sq]
    ring

theorem total_first_eq (A B a b : ℝ) :
    totalMoment A B a b 1 = ((2*A*Real.sin a + 2*B*Real.sin b : ℝ) : ℂ) * Complex.I := by
  simp only [totalMoment, pow_one, (total_first_sum A B a b).tsum_eq,
    mul_div_cancel_right₀ _ (Z_ne_zero A B a b)]

theorem total_second_eq (A B a b : ℝ) :
    totalMoment A B a b 2 =
      ((2*A*Real.cos a + 2*B*Real.cos b - (2*A*Real.sin a + 2*B*Real.sin b)^2 : ℝ) : ℂ) := by
  rw [totalMoment, (total_second_sum A B a b).tsum_eq, mul_div_cancel_right₀ _ (Z_ne_zero A B a b)]

theorem global_moment_eq (κ V W a b : ℝ) (hvol : V+W ≠ 0) :
    (totalMoment (κ*V) (κ*W) a b 2 - totalMoment (κ*V) (κ*W) a b 1 ^ 2) /
      ((V+W : ℝ) : ℂ) = (globalConnected κ V W a b : ℂ) := by
  rw [total_second_eq, total_first_eq, mul_pow _ Complex.I, Complex.I_sq, global_eq _ _ _ _ _ hvol]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_one,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_inj]
  field_simp
  ring

/-- In the exterior limit the local and global connected responses agree exactly
on the stated angular locus for positive activity. -/
theorem local_global_agree_iff {κ V : ℝ} (hk : 0 < κ) (hV : 0 < V) (W a b : ℝ) :
    localConnected κ V W a b = ((limUnder atTop (fun E : ℝ => globalConnected κ V E a b) : ℝ) : ℂ)
      ↔ Real.cos a = Real.cos b := by
  rw [connected_eq _ _ _ _ hV, (global_limit κ V a b).limUnder_eq, Complex.ofReal_inj]
  exact mul_right_inj' (by positivity)

end LeanHEP.Topics.StrongCP.Extensions.T001_185.GasFull
end

noncomputable section
open Filter Topology LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.GasRoot
open GasSector T001_103

/-- Sum a tilted count moment along each integer charge fiber. -/
lemma regroup_moment (A t : ℝ) (f : ℤ → ℂ) {m : ℂ}
    (hm : HasSum (fun p => f (charge p) * weighted A t p) m) :
    HasSum (fun j : ℤ => f j * (phaseExp t ^ j * T001_103.kernel j A)) m := by
  have hf := (BesselKernel.regroup charge (T001_92.poissonWeight A) (2*A) (full_sum A)).1
  refine (hm.tsum_fiberwise charge).congr_fun fun j => ?_
  unfold T001_103.kernel
  rw [← (hf j).tsum_eq, Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun p => by simp only [weighted, show charge p = j from p.property]

def linearMoment (A t : ℝ) : ℂ := ((2*A*Real.sin t : ℝ) : ℂ) * Complex.I
def quadraticMoment (A t : ℝ) : ℂ := ((2*A*Real.cos t - (2*A*Real.sin t)^2 : ℝ) : ℂ)

def correction (A a h : ℝ) (d : ℤ) : ℂ :=
  phaseExp h ^ d * (partition A (a-h) : ℂ) *
    ((d : ℂ)^2 - 2*(d : ℂ)*linearMoment A (a-h) + quadraticMoment A (a-h))

lemma correction_sum (A a h : ℝ) (d : ℤ) :
    HasSum (fun j : ℤ => ((d-j : ℤ) : ℂ)^2 * localTerm A a h d j)
      (correction A a h d) := by
  let t := a-h
  have h0 := BesselKernel.transform (2*A) t
  have h1 := regroup_moment A t (fun j => (j : ℂ)) (full_first A t)
  have h2 := regroup_moment A t (fun j => (j : ℂ)^2) (full_second A t)
  have hp := ((((h0.mul_left ((d : ℂ)^2)).sub (h1.mul_left (2*(d : ℂ)))).add h2).mul_left
    (phaseExp h ^ d))
  convert hp.congr_fun (g := fun j : ℤ => ((d-j : ℤ) : ℂ)^2 * localTerm A a h d j)
    (fun j => ?_) using 1
  · unfold correction T001_103.partition linearMoment quadraticMoment
    dsimp only [t]
    ring
  · rw [localTerm_factor, Int.cast_sub]
    dsimp only [t, T001_103.kernel]
    ring

lemma scaled_difference_limit (k : ℤ) :
    Tendsto (fun B : ℝ => (B : ℂ) * (normalized k (2*B) - 1)) atTop
      (𝓝 (-((k : ℂ)^2)/4)) := by
  have ht : Tendsto (fun B : ℝ => 2 * B) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hl := (((normalized_asymptotic.subleading_quad k).comp ht).div_const (2 : ℂ))
  convert hl using 1
  · funext B
    simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  · congr 1
    ring

lemma scaled_difference_bound (k : ℤ) {B : ℝ} (hB : 0 < B) :
    ‖(B : ℂ) * (normalized k (2*B) - 1)‖ ≤ (k : ℝ)^2 := by
  obtain ⟨hl, hu⟩ := T001_98.bessel_order_error k (show 0 < 2*B by positivity)
  rw [norm_mul, normalized, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hB.le, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hl]
  have h := (le_div_iff₀ (by positivity : 0 < 2*B)).mp hu
  linarith

lemma sector_correction_limit (A a h : ℝ) (d : ℤ) :
    Tendsto (fun B : ℝ => (B : ℂ) *
      (sector A B a h d / T001_103.kernel 0 B - phaseExp h ^ d * (partition A (a-h) : ℂ)))
      atTop (𝓝 (correction A a h d * (-1/4))) := by
  have H := correction_sum A a h d
  have hh := H.mul_right (-1/4 : ℂ)
  rw [← hh.tsum_eq]
  have he (B : ℝ) : (B : ℂ) *
      (sector A B a h d / T001_103.kernel 0 B - phaseExp h ^ d * (partition A (a-h) : ℂ)) =
      ∑' j : ℤ, localTerm A a h d j * ((B : ℂ) * (normalized (d-j) (2*B) - 1)) := by
    have hs : Summable (fun j : ℤ => localTerm A a h d j * normalized (d-j) (2*B)) := by
      simpa only [normalized, T001_103.kernel, Complex.ofReal_div, mul_div_assoc] using
        (sector_summable A B a h d).div_const (T001_103.kernel 0 B)
    rw [sector_scaled, ← (localTerm_sum A a h d).tsum_eq, ← hs.tsum_sub (localTerm_sum A a h d).summable,
      ← tsum_mul_left]
    exact tsum_congr fun j => by ring
  simp_rw [he]
  refine tendsto_tsum_of_dominated_convergence H.summable.norm ?_ ?_
  · intro j
    convert (scaled_difference_limit (d-j)).const_mul (localTerm A a h d j) using 1
    congr 1
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB j
    rw [norm_mul (localTerm A a h d j), norm_mul (((d-j : ℤ) : ℂ)^2), norm_pow,
      Complex.norm_intCast, sq_abs, mul_comm (((d-j : ℤ) : ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (scaled_difference_bound (d-j) hB)
      (norm_nonneg (localTerm A a h d j))

/-- This factor can vanish in addition to the Dirichlet sum itself. -/
def rootFactor (A a h : ℝ) : ℝ :=
  1 - 4*A*Real.sin (a-h)*Real.tan (h/2)

lemma correction_window (A a h : ℝ) (N : ℕ) (hN : phaseWindowSum h N = 0) :
    ∑ d ∈ sectorWindow N, correction A a h d =
      moment2 h N * (T001_103.partition A (a-h) : ℂ) * (rootFactor A a h : ℂ) := by
  have hS : ∑ d ∈ sectorWindow N, phaseExp h ^ d = 0 := by rwa [← phaseWindowSum_eq_zpow]
  have hrel := (div_eq_iff (moment2_ne_zero_of_phaseWindowSum_eq_zero hN)).mp
    (moment1_div_moment2_eq_neg_I_tan hN)
  calc
    _ = (moment2 h N - 2*linearMoment A (a-h)*moment1 h N +
          quadraticMoment A (a-h) * (∑ d ∈ sectorWindow N, phaseExp h ^ d)) *
          (T001_103.partition A (a-h) : ℂ) := by
      simp only [moment1, moment2, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      unfold correction
      ring
    _ = _ := by
      rw [hS, hrel, mul_zero, add_zero, rootFactor, linearMoment]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
      linear_combination 4 * (A : ℂ) * (Real.sin (a-h) : ℂ) * (Real.tan (h/2) : ℂ) *
        moment2 h N * (T001_103.partition A (a-h) : ℂ) * Complex.I_sq

/-- At a zero of the finite phase sum, multiplication by the exterior activity isolates the
first inverse-activity coefficient. This coefficient vanishes at tuning. -/
theorem root_scaled_limit (A a h : ℝ) (N : ℕ) (hN : phaseWindowSum h N = 0) :
    Tendsto (fun B : ℝ => (B : ℂ) * (window A B a h N / T001_103.kernel 0 B)) atTop
      (𝓝 ((moment2 h N * (-1/4)) *
        ((T001_103.partition A (a-h) : ℂ) * (rootFactor A a h : ℂ)))) := by
  have hl := tendsto_finsetSum (sectorWindow N) fun d _ => sector_correction_limit A a h d
  have hS : ∑ d ∈ sectorWindow N, phaseExp h ^ d = 0 := by rwa [← phaseWindowSum_eq_zpow]
  simp only [← Finset.sum_mul, correction_window A a h N hN, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hS, zero_mul, sub_zero, ← Finset.sum_div] at hl
  rw [show (moment2 h N * (-1/4)) *
    ((T001_103.partition A (a-h) : ℂ) * (rootFactor A a h : ℂ)) =
    moment2 h N * (T001_103.partition A (a-h) : ℂ) * (rootFactor A a h : ℂ) * (-1/4) by ring]
  exact hl

/-- At an untuned Dirichlet root the denominator is nonzero on a tail and
the normalized generating function acquires the ratio of the two first-order factors. -/
theorem root_window (A a h s : ℝ) (N : ℕ) (hN : phaseWindowSum h N = 0)
    (hr : rootFactor A a h ≠ 0) :
    (∀ᶠ B : ℝ in atTop, window A B a h N ≠ 0) ∧
    Tendsto (fun B => window A B (a+s) h N / window A B a h N) atTop
      (𝓝 (localGenerating A a h s * ((rootFactor A (a+s) h : ℂ) / (rootFactor A a h : ℂ)))) := by
  have hc : moment2 h N * (-1/4 : ℂ) ≠ 0 :=
    mul_ne_zero (moment2_ne_zero_of_phaseWindowSum_eq_zero hN) (by norm_num)
  have hz := mul_ne_zero hc (mul_ne_zero (partition_ne A (a-h)) (Complex.ofReal_ne_zero.mpr hr))
  have hd := root_scaled_limit A a h N hN
  constructor
  · filter_upwards [hd.eventually_ne hz] with B hB
    exact fun H => hB (by simp [H])
  · have hl := (root_scaled_limit A (a+s) h N hN).div hd hz
    rw [mul_div_mul_left _ _ hc, mul_div_mul_comm, partition_ratio] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    change (B : ℂ) * _ / ((B : ℂ) * _) = _
    rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hB.ne'),
      div_div_div_cancel_right₀ (kernel_zero_ne B)]

/-- If the denominator loses its first nonzero scale while the numerator keeps
it, eventual ordinary normalization and a finite limit are incompatible. -/
theorem tuned_root_obstruction (A a h s : ℝ) (N : ℕ) (hN : phaseWindowSum h N = 0)
    (hd : rootFactor A a h = 0) (hn : rootFactor A (a+s) h ≠ 0) (L : ℂ) :
    ¬ ((∀ᶠ B : ℝ in atTop, window A B a h N ≠ 0) ∧
      Tendsto (fun B => window A B (a+s) h N / window A B a h N) atTop (𝓝 L)) := by
  rintro ⟨he, hL⟩
  have hden := root_scaled_limit A a h N hN
  rw [hd, Complex.ofReal_zero, mul_zero, mul_zero] at hden
  have hp := hL.mul hden
  rw [mul_zero] at hp
  have hz : Tendsto (fun B : ℝ => (B : ℂ) * (window A B (a+s) h N / T001_103.kernel 0 B))
      atTop (𝓝 0) := by
    apply hp.congr'
    filter_upwards [he] with B hB
    field_simp [hB, kernel_zero_ne B]
  have hne := mul_ne_zero (mul_ne_zero (moment2_ne_zero_of_phaseWindowSum_eq_zero hN)
    (by norm_num : (-1/4 : ℂ) ≠ 0))
    (mul_ne_zero (partition_ne A (a+s-h)) (Complex.ofReal_ne_zero.mpr hn))
  exact hne (tendsto_nhds_unique (root_scaled_limit A (a+s) h N hN) hz)

/-- In particular, a tuned root does not give a finite, eventually well-defined
generating function for all insertions. Shifting the local angle to the exterior
angle retains the first-order numerator. -/
theorem tuned_root_source (A a h : ℝ) (N : ℕ) (hN : phaseWindowSum h N = 0)
    (hd : rootFactor A a h = 0) (L : ℂ) :
    ¬ ((∀ᶠ B : ℝ in atTop, window A B a h N ≠ 0) ∧
      Tendsto (fun B => window A B h h N / window A B a h N) atTop (𝓝 L)) := by
  have ha : a + (h-a) = h := by ring
  simpa only [ha] using tuned_root_obstruction A a h (h-a) N hN hd
    (by simp [ha, rootFactor]) L

end LeanHEP.Topics.StrongCP.Extensions.T001_185.GasRoot
end

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.ChargeWindow

noncomputable section
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification

/-- Finite Fourier moments of the symmetric charge cutoff. -/
def moment (h : ℝ) (N k : ℕ) : ℂ :=
  ∑ j ∈ sectorWindow N, (j : ℂ)^k * phaseExp h ^ j

theorem telescoping (F : ℤ → ℂ) (N : ℕ) :
    ∑ j ∈ sectorWindow N, (F (j+1) - F j) = F ((N : ℤ)+1) - F (-(N : ℤ)) := by
  induction N with
  | zero => simp [sectorWindow]
  | succ N ih =>
    have hw : sectorWindow (N+1) =
        insert (-((N+1 : ℕ) : ℤ)) (insert ((N+1 : ℕ) : ℤ) (sectorWindow N)) := by
      ext j
      simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hw, Finset.sum_insert, Finset.sum_insert, ih]
    · push_cast
      rw [show -((N : ℤ)+1)+1 = -N by omega]
      ring
    · simp only [sectorWindow, Finset.mem_Icc]; omega
    · simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert]; omega

theorem powers (h : ℝ) (N : ℕ) (k : ℕ) (hD : phaseWindowSum h N = 0) :
    ∑ j ∈ sectorWindow N,
      (((j : ℂ)+1)^k * phaseExp h - (j : ℂ)^k) * phaseExp h ^ j =
      (((N : ℂ)+1)^k - (-(N : ℂ))^k) * phaseExp h ^ (-(N : ℤ)) := by
  have H := telescoping (fun j => (j : ℂ)^k * phaseExp h ^ j) N
  simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_neg] at H
  have he := phaseExp_zpow_succ_eq_neg hD
  push_cast at he
  rw [he, ← sub_mul] at H
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) H
  rw [zpow_add_one₀ (phaseExp_ne_zero h)]
  ring

/-- The third and fourth charge moments are related at every Dirichlet zero.
Here μ is the (purely imaginary) tilted first local moment at double cancellation. -/
theorem fourth_identity {h : ℝ} {N : ℕ} (hD : phaseWindowSum h N = 0) (μ : ℂ)
    (ht : moment2 h N = 2*μ*moment1 h N) :
    moment h N 4 + moment2 h N = 4*μ*moment h N 3 := by
  let z := phaseExp h
  let u := z ^ (-(N : ℤ))
  let M := moment1 h N
  let M₂ := moment2 h N
  let M₃ := moment h N 3
  let M₄ := moment h N 4
  have m0 : ∑ j ∈ sectorWindow N, z ^ j = 0 := by rwa [← phaseWindowSum_eq_zpow]
  have H1 : (z-1)*M = (2*(N : ℂ)+1)*u := by
    simpa [z,u,M] using moment1_mul_sub_one_of_eq_zero hD
  have HR : (z-1)*M₂ = -(z+1)*M := moment2_rel_moment1_of_eq_zero hD
  have ht' : M₂ = 2*μ*M := ht
  have hM : M ≠ 0 := moment1_ne_zero_of_phaseWindowSum_eq_zero hD
  have hz : z-1 ≠ 0 := sub_ne_zero.mpr ((phaseWindowSum_eq_zero_iff h N).mp hD).1
  have hμ : 2*μ*(z-1) = -(z+1) := by
    apply mul_right_cancel₀ hM
    rw [← HR, ht']
    ring
  have H3 : (z-1)*M₃ + 3*z*M₂ + 3*z*M =
      (((N : ℂ)+1)^3 - (-(N : ℂ))^3)*u := by
    rw [← powers h N 3 hD]
    dsimp only [M₃, M₂, M, moment, moment1, moment2]
    calc
      _ = ∑ j ∈ sectorWindow N, (((z-1)*(j : ℂ)^3 + 3*z*j^2 + 3*z*j + z) * z^j) := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, m0, mul_zero,
          add_zero]
        rfl
      _ = _ := Finset.sum_congr rfl fun j _ => by dsimp [z]; ring
  have H4 : (z-1)*M₄ + 4*z*M₃ + 6*z*M₂ + 4*z*M =
      (((N : ℂ)+1)^4 - (-(N : ℂ))^4)*u := by
    rw [← powers h N 4 hD]
    dsimp only [M₄, M₃, M₂, M, moment, moment1, moment2]
    calc
      _ = ∑ j ∈ sectorWindow N,
          (((z-1)*(j : ℂ)^4 + 4*z*j^3 + 6*z*j^2 + 4*z*j + z) * z^j) := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, m0, mul_zero,
          add_zero]
        rfl
      _ = _ := Finset.sum_congr rfl fun j _ => by dsimp [z]; ring
  change M₄ + M₂ = 4*μ*M₃
  apply mul_left_cancel₀ hz
  linear_combination H4 - 2*H3 + H1 - 2*M₃*hμ + HR

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.ChargeWindow

noncomputable section
open Filter Topology LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.GasSecond
open GasRoot GasSector

/-- Exterior relative remainder on the scale of the inverse squared Bessel argument. -/
def remainder (k : ℤ) (x : ℝ) : ℝ :=
  x^2 * (besselI k x / besselI 0 x - 1 + (k : ℝ)^2 / (2*x))

lemma remainder_step (k : ℤ) {x : ℝ} (hx : 0 < x) :
    remainder (k+1) x = remainder (k-1) x +
      2*(k : ℝ)*x*(1 - besselI k x / besselI 0 x) := by
  have hr := T001_92.besselI_recurrence k hx
  have hstep := (div_mul_eq_mul_div (2 * (k : ℝ)) x (besselI k x))
  rw [hstep] at hr
  have hmul := (eq_div_iff hx.ne').mp hr
  unfold remainder
  push_cast
  field_simp [hx.ne', (besselI_zero_pos x).ne']
  linear_combination -2*hmul

lemma remainder_bound_nat {x : ℝ} (hx : 0 < x) (he : |remainder 1 x| < 1)
    (n : ℕ) : |remainder n x| ≤ 1 + (n : ℝ)^4 := by
    induction n using Nat.twoStepInduction with
    | zero => simp [remainder, (besselI_zero_pos x).ne']
    | one => simpa only [Nat.cast_one, one_pow] using (show |remainder 1 x| ≤ 1+1 by linarith)
    | more n h _ =>
      let k : ℤ := n+1
      have hk : 0 ≤ (k : ℝ) := by dsimp [k]; positivity
      have ⟨hl,hu⟩ := T001_98.bessel_order_error k hx
      have hlim := (le_div_iff₀ hx).mp hu
      have hk1 : k-1 = (n : ℤ) := by dsimp [k]; omega
      have hk2 : ((n+2 : ℕ) : ℤ) = k+1 := by dsimp [k]; omega
      rw [hk2, remainder_step k hx, hk1]
      refine (abs_add_le ..).trans ?_
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk) hx.le) hl)]
      have hmul := mul_le_mul_of_nonneg_left hlim (show 0 ≤ 2*(k : ℝ) by positivity)
      dsimp [k] at hmul
      dsimp [k]
      push_cast at hmul ⊢
      nlinarith [sq_nonneg (n : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]

lemma remainder_bound :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℤ, |remainder k x| ≤ 1 + (k : ℝ)^4 := by
  have h1 := (BesselHigherOrder.bessel_order_two 1).abs
  have he : ∀ᶠ x : ℝ in atTop, |remainder 1 x| < 1 :=
    h1.eventually_lt_const (by norm_num)
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with x he hx
  intro k
  have hk := remainder_bound_nat hx he k.natAbs
  unfold remainder at hk ⊢
  rw [SmallVolumeConverse.besselI_natAbs k x, Int.cast_natCast, Nat.cast_natAbs,
    Int.cast_abs, sq_abs, Even.pow_abs (by decide : Even 4)] at hk
  exact hk

def quartic (x : ℝ) : ℝ := x^2*(x^2-2)/8

theorem remainder_sum_limit {A : ℝ} (hA : 0 < A) (a h : ℝ) (d : ℤ) :
    Tendsto (fun x : ℝ => ∑' j : ℤ, localTerm A a h d j * (remainder (d-j) x : ℂ)) atTop
      (𝓝 (∑' j : ℤ, localTerm A a h d j * (quartic (d-j : ℤ) : ℂ))) := by
  have h0 := T001_118.moment_summable hA 0
  have h4 := T001_118.moment_summable hA 4
  let bound (j : ℤ) := (1+8*|(d : ℝ)|^4)*T001_92.sectorZ j A +
    8*(|(j : ℝ)|^4*T001_92.sectorZ j A)
  have hs : Summable bound := by
    simpa [bound] using (h0.mul_left (1+8*|(d : ℝ)|^4)).add (h4.mul_left 8)
  refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
  · intro j
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (BesselHigherOrder.bessel_order_two (d-j))).const_mul (localTerm A a h d j)
  · filter_upwards [remainder_bound] with x hx j
    have hsZ := T001_118.weight_pos hA j
    have hphase (θ : ℝ) : ‖phaseExp θ‖ = 1 := by simp [phaseExp, Complex.norm_exp]
    have horder : |((d-j : ℤ) : ℝ)|^4 ≤ 8*(|(d : ℝ)|^4 + |(j : ℝ)|^4) := by
      rw [Int.cast_sub]
      calc
        _ ≤ (|(d : ℝ)|+|(j : ℝ)|)^4 := by gcongr; exact abs_sub _ _
        _ ≤ _ := by
          convert add_pow_le (abs_nonneg (d : ℝ)) (abs_nonneg (j : ℝ)) 4 using 1
          norm_num
    rw [Even.pow_abs (by decide : Even 4)] at horder
    simp only [localTerm, norm_mul, norm_zpow, hphase, one_zpow, one_mul, T001_103.kernel,
      Complex.norm_real, Real.norm_eq_abs, ← T001_92.sectorZ_eq_besselI, abs_of_pos hsZ]
    calc
      _ ≤ T001_92.sectorZ j A * (1+8*(|(d : ℝ)|^4+|(j : ℝ)|^4)) :=
        mul_le_mul_of_nonneg_left ((hx (d-j)).trans (by linarith)) hsZ.le
      _ = _ := by unfold bound; ring

def secondCoefficient (A a h : ℝ) (N : ℕ) : ℂ :=
  ∑ d ∈ sectorWindow N, ∑' j : ℤ, localTerm A a h d j * (quartic (d-j : ℤ) : ℂ)

lemma sector_remainder (A a h : ℝ) (d : ℤ) {B : ℝ} (hB : 0 < B) :
    ∑' j : ℤ, localTerm A a h d j * (remainder (d-j) (2*B) : ℂ) =
      ((2*B : ℝ) : ℂ)^2 * (sector A B a h d / T001_103.kernel 0 B -
        phaseExp h ^ d * (T001_103.partition A (a-h) : ℂ)) +
      (B : ℂ)*correction A a h d := by
  have hr : HasSum (fun j : ℤ => localTerm A a h d j * normalized (d-j) (2*B))
      (sector A B a h d / T001_103.kernel 0 B) := by
    simpa only [sector, T001_103.kernel, normalized, Complex.ofReal_div, mul_div_assoc] using
      (sector_summable A B a h d).hasSum.div_const (T001_103.kernel 0 B)
  have hs := ((hr.sub (localTerm_sum A a h d)).mul_left (((2*B : ℝ) : ℂ)^2)).add
    ((correction_sum A a h d).mul_left (B : ℂ))
  apply HasSum.tsum_eq
  refine hs.congr_fun fun j => ?_
  simp only [remainder, normalized]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hB.ne']
/-- At the doubly tuned point the rescaled window has the quartic Bessel
coefficient, summed against the local weight. -/
theorem root_second_limit {A : ℝ} (hA : 0 < A) (a h : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N = 0) (hd : rootFactor A a h = 0) :
    Tendsto (fun B : ℝ => ((2*B : ℝ) : ℂ)^2 * (window A B a h N / T001_103.kernel 0 B))
      atTop (𝓝 (secondCoefficient A a h N)) := by
  have ht : Tendsto (fun B : ℝ => 2 * B) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hl := tendsto_finsetSum (sectorWindow N) fun d _ => (remainder_sum_limit hA a h d).comp ht
  have hS : ∑ d ∈ sectorWindow N, phaseExp h ^ d = 0 := by rwa [← phaseWindowSum_eq_zpow]
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  simp only [Function.comp_apply, sector_remainder A a h _ hB, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, hS,
    zero_mul, sub_zero, correction_window A a h N hN, hd, Complex.ofReal_zero,
    mul_zero, add_zero, window]

theorem tuned_defined_on_tail {A : ℝ} (hA : 0 < A) (a h : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N = 0) (hd : rootFactor A a h = 0)
    (hc : secondCoefficient A a h N ≠ 0) :
    ∀ᶠ B : ℝ in atTop, window A B a h N ≠ 0 := by
  filter_upwards [(root_second_limit hA a h N hN hd).eventually_ne hc] with B hB
  exact fun H => hB (by simp [H])

/-- Two tuned angles select the quotient of their second-order coefficients. -/
theorem both_tuned_ratio {A : ℝ} (hA : 0 < A) (a h s : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N = 0) (hd : rootFactor A a h = 0)
    (hn : rootFactor A (a+s) h = 0) (hc : secondCoefficient A a h N ≠ 0) :
    Tendsto (fun B => window A B (a+s) h N / window A B a h N) atTop
      (𝓝 (secondCoefficient A (a+s) h N / secondCoefficient A a h N)) := by
  have hl := (root_second_limit hA (a+s) h N hN hn).div (root_second_limit hA a h N hN hd) hc
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  change (((2*B : ℝ) : ℂ)^2 * _) / (((2*B : ℝ) : ℂ)^2 * _) = _
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))),
    div_div_div_cancel_right₀ (kernel_zero_ne B)]

/-- If the shifted source retains its first-order coefficient, the ratio
divided by the exterior activity has a nonzero limit. -/
theorem tuned_linear_growth {A : ℝ} (hA : 0 < A) (a h s : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N = 0) (hd : rootFactor A a h = 0)
    (hn : rootFactor A (a+s) h ≠ 0) (hc : secondCoefficient A a h N ≠ 0) :
    ∃ C : ℂ, C ≠ 0 ∧ Tendsto
      (fun B : ℝ => (window A B (a+s) h N / window A B a h N) / (B : ℂ)) atTop (𝓝 C) := by
  have hu := root_scaled_limit A (a+s) h N hN
  have hl := ((hu.div (root_second_limit hA a h N hN hd) hc).const_mul (4 : ℂ))
  refine ⟨_, mul_ne_zero (by norm_num) (div_ne_zero (mul_ne_zero
    (mul_ne_zero (moment2_ne_zero_of_phaseWindowSum_eq_zero hN) (by norm_num))
    (mul_ne_zero (partition_ne A _) (Complex.ofReal_ne_zero.mpr hn))) hc), hl.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), tuned_defined_on_tail hA a h N hN hd hc]
    with B hB hW
  change 4 * (((B : ℂ) * _) / (((2*B : ℝ) : ℂ)^2 * _)) = _
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hB.ne', kernel_zero_ne B, hW]
  ring

end LeanHEP.Topics.StrongCP.Extensions.T001_185.GasSecond
end

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.GasResponse

open Filter Topology LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open GasSector GasRoot T001_103

/-- Insertion into the fixed-sector numerator, before the exterior limit. -/
def inserted (f : ℤ → ℂ) (A B a h : ℝ) (d : ℤ) : ℂ :=
  ∑' j : ℤ, (f j * localTerm A a h d j) * T001_103.kernel (d-j) B

def cutInserted (f : ℤ → ℂ) (A B a h : ℝ) (N : ℕ) : ℂ :=
  ∑ d ∈ sectorWindow N, inserted f A B a h d

lemma inserted_scaled_limit (f : ℤ → ℂ) (A a h : ℝ) (d : ℤ) {m : ℂ}
    (hm : HasSum (fun p => f (charge p) * weighted A (a-h) p) m) :
    Tendsto (fun B => inserted f A B a h d / T001_103.kernel 0 B) atTop
      (𝓝 (phaseExp h ^ d * m)) := by
  have hsum : HasSum (fun j => f j * localTerm A a h d j) (phaseExp h ^ d * m) := by
    refine ((regroup_moment A (a-h) f hm).mul_left (phaseExp h ^ d)).congr_fun fun j => ?_
    rw [localTerm_factor]
    ring
  have heq (B : ℝ) : inserted f A B a h d / T001_103.kernel 0 B =
      ∑' j : ℤ, (f j * localTerm A a h d j) * normalized (d-j) (2*B) := by
    rw [inserted, ← tsum_div_const]
    simp only [T001_103.kernel, normalized, Complex.ofReal_div, mul_div_assoc]
  simp only [heq, ← hsum.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence hsum.summable.norm ?_ ?_
  · intro j
    have ht : Tendsto (fun B : ℝ => 2 * B) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
    simpa only [Function.comp_apply, mul_one] using
      (((normalized_asymptotic.tendsto_one (d-j)).comp ht).const_mul (f j * localTerm A a h d j))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB j
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_normalized_le _ (by positivity))

lemma fixed_integrable_moment (f : ℤ → ℂ) (A a h : ℝ) (d : ℤ) {m : ℂ}
    (hm : HasSum (fun p => f (charge p) * weighted A (a-h) p) m) :
    Tendsto (fun B => inserted f A B a h d / sector A B a h d) atTop
      (𝓝 (m / (partition A (a-h) : ℂ))) := by
  have hp := zpow_ne_zero d (phaseExp_ne_zero h)
  have hl := (inserted_scaled_limit f A a h d hm).div (sector_scaled_limit A a h d)
    (mul_ne_zero hp (partition_ne A (a-h)))
  rw [mul_div_mul_left _ _ hp] at hl
  exact hl.congr fun B => div_div_div_cancel_right₀ (kernel_zero_ne B) _ _

lemma regular_integrable_moment (f : ℤ → ℂ) (A a h : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N ≠ 0) {m : ℂ}
    (hm : HasSum (fun p => f (charge p) * weighted A (a-h) p) m) :
    Tendsto (fun B => cutInserted f A B a h N / window A B a h N) atTop
      (𝓝 (m / (partition A (a-h) : ℂ))) := by
  have hi : Tendsto (fun B => cutInserted f A B a h N / T001_103.kernel 0 B) atTop
      (𝓝 (phaseWindowSum h N * m)) := by
    simp only [cutInserted, Finset.sum_div, phaseWindowSum_eq_zpow, Finset.sum_mul]
    exact tendsto_finsetSum _ fun d _ => inserted_scaled_limit f A a h d hm
  have hl := hi.div (window_scaled_limit A a h N) (mul_ne_zero hN (partition_ne A (a-h)))
  rw [mul_div_mul_left _ _ hN] at hl
  exact hl.congr fun B => div_div_div_cancel_right₀ (kernel_zero_ne B) _ _

/-- At fixed charge and at a regular cutoff, the first two moments of the
finite-source ensemble converge individually to the moments at the angle difference. -/
theorem first_limits (A a h : ℝ) (d : ℤ) (N : ℕ) (hN : phaseWindowSum h N ≠ 0) :
    Tendsto (fun B => inserted (fun j => (j : ℂ)) A B a h d / sector A B a h d) atTop
      (𝓝 (linearMoment A (a-h))) ∧
    Tendsto (fun B => cutInserted (fun j => (j : ℂ)) A B a h N / window A B a h N) atTop
      (𝓝 (linearMoment A (a-h))) := by
  have h1 := full_first A (a-h)
  simpa only [linearMoment, mul_div_cancel_right₀ _ (partition_ne A (a-h))] using
    And.intro (fixed_integrable_moment _ A a h d h1) (regular_integrable_moment _ A a h N hN h1)

theorem second_limits (A a h : ℝ) (d : ℤ) (N : ℕ) (hN : phaseWindowSum h N ≠ 0) :
    Tendsto (fun B => inserted (fun j => (j : ℂ)^2) A B a h d / sector A B a h d) atTop
      (𝓝 (quadraticMoment A (a-h))) ∧
    Tendsto (fun B => cutInserted (fun j => (j : ℂ)^2) A B a h N / window A B a h N) atTop
      (𝓝 (quadraticMoment A (a-h))) := by
  have h2 := full_second A (a-h)
  simpa only [quadraticMoment, mul_div_cancel_right₀ _ (partition_ne A (a-h))] using
    And.intro (fixed_integrable_moment (fun j => (j : ℂ)^2) A a h d h2)
      (regular_integrable_moment (fun j => (j : ℂ)^2) A a h N hN h2)

/-- The derivative at zero of the exterior-limit generating function equals `I` times the
limiting first interior charge moment. `first_limits` gives that moment in a fixed sector and
at a regular cutoff. -/
theorem characteristic_response (A a h : ℝ) :
    HasDerivAt (localGenerating A a h) (linearMoment A (a-h) * Complex.I) 0 := by
  have hder := (((((hasDerivAt_id' (0 : ℝ)).const_add a).sub_const h).cos.sub_const
    (Real.cos (a-h))).const_mul (2*A)).exp.ofReal_comp
  unfold localGenerating
  simpa [linearMoment, Complex.ofReal_mul, Complex.I_sq, mul_assoc] using! hder

theorem density_eq (κ a h : ℝ) {V : ℝ} (hV : 0 < V) :
    linearMoment (κ*V) (a-h) / (V : ℂ) = ((2*κ*Real.sin (a-h) : ℝ) : ℂ)*Complex.I := by
  simp only [linearMoment, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr hV.ne']

theorem connected_density (κ a h : ℝ) {V : ℝ} (hV : 0 < V) :
    (quadraticMoment (κ*V) (a-h) - linearMoment (κ*V) (a-h)^2) / (V : ℂ) =
      ((2*κ*Real.cos (a-h) : ℝ) : ℂ) := by
  simp only [quadraticMoment, linearMoment, mul_pow, Complex.I_sq]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hV.ne']
  ring

theorem raw_density (κ a h : ℝ) {V : ℝ} (hV : 0 < V) :
    quadraticMoment (κ*V) (a-h) / (V : ℂ) =
      ((2*κ*Real.cos (a-h) - 4*κ^2*V*(Real.sin (a-h))^2 : ℝ) : ℂ) := by
  rw [quadraticMoment, ← Complex.ofReal_div]
  congr 1
  field_simp
  ring

theorem local_density_response (κ a h : ℝ) {V : ℝ} (hV : 0 < V) :
    HasDerivAt (fun x => linearMoment (κ*V) (x-h) / (V : ℂ))
      (((quadraticMoment (κ*V) (a-h) - linearMoment (κ*V) (a-h)^2) / (V : ℂ)) * Complex.I) a := by
  simp only [density_eq _ _ _ hV, connected_density _ _ _ hV]
  simpa only [mul_one] using
    (((((hasDerivAt_id' a).sub_const h).sin).const_mul (2*κ)).ofReal_comp).mul_const Complex.I

theorem uniform_shift (κ V a h : ℝ) :
    HasDerivAt (fun s : ℝ => linearMoment (κ*V) ((a+s) - (h+s)) / (V : ℂ)) 0 0 := by
  simpa only [add_sub_add_right_eq_sub] using
    (hasDerivAt_const (0 : ℝ) (linearMoment (κ*V) (a-h) / (V : ℂ)))

theorem growing_density (κ a h : ℝ) :
    Tendsto (fun V : ℝ => linearMoment (κ*V) (a-h) / (V : ℂ)) atTop
      (𝓝 (((2*κ*Real.sin (a-h) : ℝ) : ℂ) * Complex.I)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  exact (density_eq _ _ _ hV).symm

theorem growing_connected (κ a h : ℝ) :
    Tendsto (fun V : ℝ => (quadraticMoment (κ*V) (a-h) - linearMoment (κ*V) (a-h)^2) / (V : ℂ))
      atTop (𝓝 ((2*κ*Real.cos (a-h) : ℝ) : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  exact (connected_density _ _ _ hV).symm

theorem uniform_after_exterior (κ h : ℝ) {V : ℝ} (hV : 0 < V) :
    linearMoment (κ*V) (h-h) / (V : ℂ) = 0 ∧
    (quadraticMoment (κ*V) (h-h) - linearMoment (κ*V) (h-h)^2) / (V : ℂ) = 2*(κ : ℂ) := by
  rw [density_eq _ _ _ hV, connected_density _ _ _ hV]
  simp

theorem growing_raw_nonzero {κ : ℝ} (hk : 0 < κ) {a h : ℝ} (ha : Real.sin (a-h) ≠ 0) :
    Tendsto (fun V : ℝ => (quadraticMoment (κ*V) (a-h) / (V : ℂ)).re) atTop atBot := by
  refine tendsto_atBot.mpr fun M => ?_
  have hC : 0 < 4*κ^2*(Real.sin (a-h))^2 := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop ((2*κ*Real.cos (a-h) - M) / (4*κ^2*(Real.sin (a-h))^2))] with V hV hbound
  rw [raw_density _ _ _ hV, Complex.ofReal_re]
  have hb := (div_le_iff₀ hC).mp hbound
  linarith only [hb]

theorem growing_raw_zero (κ : ℝ) {a h : ℝ} (ha : Real.sin (a-h) = 0) :
    Tendsto (fun V : ℝ => quadraticMoment (κ*V) (a-h) / (V : ℂ)) atTop
      (𝓝 ((2*κ*Real.cos (a-h) : ℝ) : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  simp [raw_density _ _ _ hV, ha]

/-- The sum over all total sectors gives the same product as the four-count partition. -/
theorem unrestricted_sectors (A B a h : ℝ) :
    HasSum (sector A B a h) ((partition A a : ℂ) * (partition B h : ℂ)) := by
  let total (p : ℤ × ℤ) := p.1 + p.2
  have hs := (BesselKernel.product (BesselKernel.transform (2*A) a)
    (BesselKernel.transform (2*B) h)).tsum_fiberwise total
  refine hs.congr_fun fun d => ?_
  let e : ℤ ≃ total ⁻¹' {d} :=
    { toFun := fun j => ⟨(j, d-j), show j+(d-j)=d by abel⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨j,l⟩, hl⟩
        have hdl : j+l = d := hl
        exact Subtype.ext (Prod.ext rfl (by dsimp; omega)) }
  rw [← e.tsum_eq]
  exact tsum_congr fun j => by
    change (phaseExp a ^ j * phaseExp h ^ (d-j) * T001_103.kernel j A) *
      T001_103.kernel (d-j) B =
      (phaseExp a ^ j * T001_103.kernel j A) * (phaseExp h ^ (d-j) * T001_103.kernel (d-j) B)
    ring

def totalCutMoment (f : ℤ → ℂ) (A B a h : ℝ) (N : ℕ) : ℂ :=
  (∑ d ∈ sectorWindow N, f d * sector A B a h d) / window A B a h N

theorem total_cut_limit (f : ℤ → ℂ) (A a h : ℝ) (N : ℕ) (hN : phaseWindowSum h N ≠ 0) :
    Tendsto (fun B => totalCutMoment f A B a h N) atTop
      (𝓝 ((∑ d ∈ sectorWindow N, f d * phaseExp h ^ d) / phaseWindowSum h N)) := by
  have hnum := tendsto_finsetSum (sectorWindow N) fun d _ =>
    (sector_scaled_limit A a h d).const_mul (f d)
  have hlim := hnum.div (window_scaled_limit A a h N) (mul_ne_zero hN (partition_ne A (a-h)))
  simp only [← mul_assoc, ← Finset.sum_mul, mul_div_mul_right _ _ (partition_ne A (a-h))] at hlim
  refine hlim.congr fun B => ?_
  simp only [totalCutMoment, Pi.div_apply, ← mul_div_assoc, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (kernel_zero_ne B) _ _

theorem global_cut_susceptibility {κ : ℝ} (hk : 0 < κ) (V a h : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N ≠ 0) :
    Tendsto (fun W : ℝ => (totalCutMoment (fun d => (d : ℂ)^2) (κ*V) (κ*W) a h N -
      totalCutMoment (fun d => (d : ℂ)) (κ*V) (κ*W) a h N ^ 2) / ((V+W : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun W : ℝ => κ*W) atTop atTop := tendsto_id.const_mul_atTop hk
  have hm := ((total_cut_limit (fun d => (d : ℂ)^2) (κ*V) a h N hN).sub
    ((total_cut_limit (fun d => (d : ℂ)) (κ*V) a h N hN).pow 2)).comp ht
  have hden := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_atTop_add_const_left atTop V tendsto_id)
  simpa only [Function.comp_apply, id_eq, Pi.sub_apply, Pi.pow_apply, mul_zero, Complex.ofReal_zero,
    Complex.ofReal_inv, div_eq_mul_inv] using hm.mul ((Complex.continuous_ofReal.tendsto _).comp hden)

/-- Conditioning fixes the total charge, so its connected variance vanishes at every
finite source for which the sector can be normalized. -/
theorem global_fixed_susceptibility (A B a h V W : ℝ) (d : ℤ) (hZ : sector A B a h d ≠ 0) :
    (((d : ℂ)^2 * sector A B a h d / sector A B a h d) -
      ((d : ℂ) * sector A B a h d / sector A B a h d)^2) / ((V+W : ℝ) : ℂ) = 0 := by
  rw [mul_div_cancel_right₀ _ hZ, mul_div_cancel_right₀ _ hZ, sub_self, zero_div]

end LeanHEP.Topics.StrongCP.Extensions.T001_185.GasResponse
end

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.GasQuartic

open Filter Topology LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open GasRoot GasSector T001_103

lemma poisson_cube (a : ℂ) : HasSum (fun n : ℕ => (n : ℂ)^3 * term a n)
    ((a^3 + 3*a^2 + a)*Complex.exp a) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), zero_mul, sub_zero]
  have hs := (((square_sum a).add ((first_sum a).mul_left 2)).add (exp_sum a)).mul_left a
  convert hs.congr_fun (g := fun n : ℕ => ((n+1 : ℕ) : ℂ)^3 * term a (n+1)) (fun n => ?_) using 1
  · ring
  · rw [show ((n+1 : ℕ) : ℂ)^3 * term a (n+1) =
        ((n+1 : ℕ) : ℂ)^2 * (((n+1 : ℕ) : ℂ) * term a (n+1)) by ring, term_succ]
    push_cast
    ring

lemma pair_cube (a b : ℂ) :
    HasSum (fun p : ℕ × ℕ => (charge p : ℂ)^3 * (term a p.1 * term b p.2))
      (((a-b)^3 + 3*(a-b)*(a+b) + (a-b))*Complex.exp (a+b)) := by
  have hs := (((BesselKernel.product (poisson_cube a) (exp_sum b)).sub
    ((BesselKernel.product (square_sum a) (first_sum b)).mul_left 3)).add
    ((BesselKernel.product (first_sum a) (square_sum b)).mul_left 3)).sub
    (BesselKernel.product (exp_sum a) (poisson_cube b))
  rw [Complex.exp_add]
  convert hs.congr_fun (g := fun p : ℕ × ℕ => (charge p : ℂ)^3 * (term a p.1 * term b p.2))
    (fun p => ?_) using 1
  · ring
  · unfold charge
    push_cast
    ring

def cosineMoment (A t : ℝ) : ℂ := ((2*A*Real.cos t : ℝ) : ℂ)

def third (A t : ℝ) : ℂ :=
  (linearMoment A t)^3 + 3*linearMoment A t*cosineMoment A t + linearMoment A t

theorem tilted_third (A t : ℝ) :
    HasSum (fun j : ℤ => (j : ℂ)^3 * (phaseExp t ^ j * T001_103.kernel j A))
      (third A t * (partition A t : ℂ)) := by
  apply regroup_moment A t (fun j => (j : ℂ)^3)
  have h := pair_cube (phaseExp t * A) ((phaseExp t)⁻¹ * A)
  rw [(phase_values A t).1, (phase_values A t).2, ← Complex.ofReal_exp] at h
  exact h.congr_fun fun p => by rw [factor_weight]

def fourthSum (A t : ℝ) : ℂ :=
  ∑' j : ℤ, (j : ℂ)^4 * (phaseExp t ^ j * T001_103.kernel j A)

theorem tilted_fourth {A : ℝ} (hA : 0 < A) (t : ℝ) :
    HasSum (fun j : ℤ => (j : ℂ)^4 * (phaseExp t ^ j * T001_103.kernel j A)) (fourthSum A t) := by
  apply Summable.hasSum
  apply Summable.of_norm
  have hu : ‖phaseExp t‖ = 1 := by simp [phaseExp, Complex.norm_exp]
  simpa only [norm_mul, norm_pow, norm_zpow, hu, one_zpow, one_mul, T001_103.kernel,
    ← T001_92.sectorZ_eq_besselI, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast,
    abs_of_pos (T001_118.weight_pos hA _)] using T001_118.moment_summable hA 4

/-- Polynomial in the total charge after summing the interior insertion. -/
def sectorPolynomial (d μ q₂ q₃ : ℂ) : ℂ :=
  (d^4-2*d^2) + (-4*d^3+4*d)*μ + (6*d^2-2)*q₂ - 4*d*q₃

theorem sector_quartic_sum {A : ℝ} (hA : 0 < A) (a h : ℝ) (d : ℤ) :
    HasSum (fun j : ℤ => localTerm A a h d j * (GasSecond.quartic (d-j : ℤ) : ℂ))
      ((phaseExp h ^ d / 8) * (sectorPolynomial (d : ℂ) (linearMoment A (a-h))
        (quadraticMoment A (a-h)) (third A (a-h)) * (partition A (a-h) : ℂ) + fourthSum A (a-h))) := by
  let t := a-h
  have h0 := BesselKernel.transform (2*A) t
  have h1 := regroup_moment A t (fun j => (j : ℂ)) (full_first A t)
  have h2 := regroup_moment A t (fun j => (j : ℂ)^2) (full_second A t)
  have h3 := tilted_third A t
  have h4 := tilted_fourth hA t
  let k := (d : ℂ)
  have H := (((((h0.mul_left (k^4-2*k^2)).add (h1.mul_left (-4*k^3+4*k))).add
    (h2.mul_left (6*k^2-2))).sub (h3.mul_left (4*k))).add h4).mul_left (phaseExp h ^ d / 8)
  convert H.congr_fun (g := fun j : ℤ => localTerm A a h d j * (GasSecond.quartic (d-j : ℤ) : ℂ))
    (fun j => ?_) using 1
  · dsimp only [t, k, sectorPolynomial, linearMoment, quadraticMoment, T001_103.partition]
    ring
  · rw [localTerm_factor]
    simp only [k, t, T001_103.kernel, GasSecond.quartic, Int.cast_sub, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_intCast]
    ring

lemma second_eq (A t : ℝ) : quadraticMoment A t = cosineMoment A t + (linearMoment A t)^2 := by
  rw [quadraticMoment, cosineMoment, linearMoment, mul_pow _ Complex.I, Complex.I_sq]
  push_cast
  ring

theorem tuned_coefficient {A : ℝ} (hA : 0 < A) (a h : ℝ) (N : ℕ)
    (hD : phaseWindowSum h N = 0)
    (ht : moment2 h N = 2*linearMoment A (a-h)*moment1 h N)
    (h4 : ChargeWindow.moment h N 4 + moment2 h N =
      4*linearMoment A (a-h)*ChargeWindow.moment h N 3) :
    GasSecond.secondCoefficient A a h N =
      (partition A (a-h) : ℂ) * moment1 h N * linearMoment A (a-h) *
        (4*(linearMoment A (a-h))^2-3)/4 := by
  let μ := linearMoment A (a-h)
  let q := quadraticMoment A (a-h)
  let q₃ := third A (a-h)
  let z := (partition A (a-h) : ℂ)
  let m₄ := fourthSum A (a-h)
  have h0 : ∑ d ∈ sectorWindow N, phaseExp h ^ d = 0 := by rwa [← phaseWindowSum_eq_zpow]
  calc
    GasSecond.secondCoefficient A a h N =
      ((ChargeWindow.moment h N 4 - 2*moment2 h N + (-4*ChargeWindow.moment h N 3 +
        4*moment1 h N)*μ + (6*moment2 h N - 2*(∑ d ∈ sectorWindow N, phaseExp h ^ d))*q -
        4*moment1 h N*q₃)*z + (∑ d ∈ sectorWindow N, phaseExp h ^ d)*m₄)/8 := by
      simp only [GasSecond.secondCoefficient, (sector_quartic_sum hA a h _).tsum_eq,
        ChargeWindow.moment, moment1, moment2, Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [sectorPolynomial, μ, q, q₃, z, m₄]
      ring
    _ = _ := by
      rw [h0, mul_zero, sub_zero, zero_mul, add_zero]
      change _ = z * moment1 h N * μ * (4*μ^2-3)/4
      have hfour : ChargeWindow.moment h N 4 = 4*μ*ChargeWindow.moment h N 3 - moment2 h N := by
        linear_combination h4
      rw [hfour, ht]
      dsimp only [μ, q, q₃]
      rw [second_eq, third]
      ring

theorem tuned_coefficient_ne {A : ℝ} (hA : 0 < A) (a h : ℝ) (N : ℕ)
    (hD : phaseWindowSum h N = 0)
    (ht : moment2 h N = 2*linearMoment A (a-h)*moment1 h N) :
    GasSecond.secondCoefficient A a h N ≠ 0 := by
  rw [tuned_coefficient hA a h N hD ht (ChargeWindow.fourth_identity hD _ ht)]
  have hM := moment2_ne_zero_of_phaseWindowSum_eq_zero hD
  have hμ : linearMoment A (a-h) ≠ 0 := fun hμ => hM (by simpa [hμ] using ht)
  have h1 : moment1 h N ≠ 0 := fun h1 => hM (by simpa [h1] using ht)
  have hneg : 4*(linearMoment A (a-h))^2-3 ≠ 0 := by
    rw [linearMoment, mul_pow _ Complex.I, Complex.I_sq]
    have he (v : ℝ) : 4*((v : ℂ)^2 * -1)-3 = ((-4*v^2-3 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith [sq_nonneg (2*A*Real.sin (a-h))])
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (partition_ne _ _) h1) hμ) hneg)
    (by norm_num)

theorem root_moment {A a h : ℝ} {N : ℕ} (hD : phaseWindowSum h N = 0)
    (hd : rootFactor A a h = 0) :
    moment2 h N = 2*linearMoment A (a-h)*moment1 h N := by
  have hr : (1 : ℝ) = 4*A*Real.sin (a-h)*Real.tan (h/2) := sub_eq_zero.mp hd
  have hc := congrArg Complex.ofReal hr
  have hrel := (div_eq_iff (moment2_ne_zero_of_phaseWindowSum_eq_zero hD)).mp
    (moment1_div_moment2_eq_neg_I_tan hD)
  rw [hrel, linearMoment]
  simp only [Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat] at hc ⊢
  linear_combination moment2 h N * hc + 4*(A : ℂ)*(Real.sin (a-h) : ℂ)*
    (Real.tan (h/2) : ℂ)*moment2 h N * Complex.I_sq

theorem root_coefficient_ne {A : ℝ} (hA : 0 < A) {a h : ℝ} {N : ℕ}
    (hD : phaseWindowSum h N = 0) (hd : rootFactor A a h = 0) :
    GasSecond.secondCoefficient A a h N ≠ 0 :=
  tuned_coefficient_ne hA a h N hD (root_moment hD hd)

theorem both_tuned_generating {A : ℝ} (hA : 0 < A) (a h s : ℝ) (N : ℕ)
    (hD : phaseWindowSum h N = 0) (hd : rootFactor A a h = 0)
    (hn : rootFactor A (a+s) h = 0) :
    Tendsto (fun B => window A B (a+s) h N / window A B a h N) atTop
      (𝓝 (localGenerating A a h s)) := by
  have td := root_moment hD hd
  have tn := root_moment hD hn
  have h1 : moment1 h N ≠ 0 := fun h1 =>
    moment2_ne_zero_of_phaseWindowSum_eq_zero hD (by simpa [h1] using td)
  have hμ : linearMoment A (a+s-h) = linearMoment A (a-h) :=
    mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (mul_right_cancel₀ h1 (tn.symm.trans td))
  let g := moment1 h N * linearMoment A (a-h) * (4*(linearMoment A (a-h))^2-3)/4
  have hdg : GasSecond.secondCoefficient A a h N = (partition A (a-h) : ℂ) * g := by
    rw [tuned_coefficient hA a h N hD td (ChargeWindow.fourth_identity hD _ td)]
    dsimp only [g]
    ring
  have hng : GasSecond.secondCoefficient A (a+s) h N = (partition A (a+s-h) : ℂ) * g := by
    rw [tuned_coefficient hA (a+s) h N hD tn (ChargeWindow.fourth_identity hD _ tn), hμ]
    dsimp only [g]
    ring
  have hc := root_coefficient_ne hA hD hd
  have hg : g ≠ 0 := fun hzero => hc (by simp [hdg, hzero])
  have hl := GasSecond.both_tuned_ratio hA a h s N hD hd hn hc
  rwa [hdg, hng, mul_div_mul_right _ _ hg, partition_ratio] at hl

end LeanHEP.Topics.StrongCP.Extensions.T001_185.GasQuartic
end

noncomputable section
open Filter Topology LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.GasGlobal
open GasRoot GasSector

/-- Unnormalized finite-cutoff moment of the total charge. -/
def totalMoment (n : ℕ) (A B a h : ℝ) (N : ℕ) : ℂ :=
  ∑ d ∈ sectorWindow N, (d : ℂ)^n * sector A B a h d

/-- Total charge moment divided by the partition function and the total volume.
The activities in the two regions are A = κV and B = κW. -/
def perVolume (n : ℕ) (κ A B a h : ℝ) (N : ℕ) : ℂ :=
  (κ : ℂ) * (totalMoment n A B a h N / window A B a h N) / ((A+B : ℝ) : ℂ)

def phaseMoment (n : ℕ) (h : ℝ) (N : ℕ) : ℂ :=
  ∑ d ∈ sectorWindow N, (d : ℂ)^n * phaseExp h ^ d

lemma total_scaled (n : ℕ) (A a h : ℝ) (N : ℕ) :
    Tendsto (fun B => totalMoment n A B a h N / T001_103.kernel 0 B) atTop
      (𝓝 (phaseMoment n h N * (T001_103.partition A (a-h) : ℂ))) := by
  have hl := tendsto_finsetSum (sectorWindow N) fun d _ =>
    (sector_scaled_limit A a h d).const_mul ((d : ℂ)^n)
  simpa only [totalMoment, phaseMoment, Finset.sum_div, Finset.sum_mul, mul_div_assoc, mul_assoc]
    using hl

lemma fraction_limit (A : ℝ) : Tendsto (fun B : ℝ => (B : ℂ) / ((A+B : ℝ) : ℂ)) atTop
    (𝓝 1) := by
  have ht := (tendsto_id.const_div_atTop A).const_add 1
  rw [add_zero] at ht
  have h := (Complex.continuous_ofReal.tendsto _).comp (ht.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0))
  rw [inv_one, Complex.ofReal_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  change (((1 + A/B)⁻¹ : ℝ) : ℂ) = _
  rw [← Complex.ofReal_div]
  congr 1
  rw [← div_self hB.ne' (a := B)]
  rw [← add_div, inv_div, add_comm B A]

theorem root_perVolume (n : ℕ) (κ A a h : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N = 0) (hr : rootFactor A a h ≠ 0) :
    Tendsto (fun B => perVolume n κ A B a h N) atTop
      (𝓝 (-4*(κ : ℂ)*(phaseMoment n h N / moment2 h N) / (rootFactor A a h : ℂ))) := by
  have hM := moment2_ne_zero_of_phaseWindowSum_eq_zero hN
  have hR := Complex.ofReal_ne_zero.mpr hr
  have hP := partition_ne A (a-h)
  have hz := mul_ne_zero (mul_ne_zero hM (by norm_num : (-1/4 : ℂ) ≠ 0)) (mul_ne_zero hP hR)
  have hm := (total_scaled n A a h N).div (root_scaled_limit A a h N hN) hz
  have hl := ((fraction_limit A).mul hm).const_mul (κ : ℂ)
  rw [one_mul, show (κ : ℂ) * (phaseMoment n h N * (T001_103.partition A (a-h) : ℂ) /
    (moment2 h N * (-1/4) * ((T001_103.partition A (a-h) : ℂ) * (rootFactor A a h : ℂ)))) = _
      from (by field_simp [hM,hP,hR] : _ = -4*(κ : ℂ)*(phaseMoment n h N / moment2 h N) /
        (rootFactor A a h : ℂ))] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), (root_window A a h 0 N hN hr).1] with B hB hW
  change (κ : ℂ) * (((B : ℂ) / ((A+B : ℝ) : ℂ)) *
    ((totalMoment n A B a h N / T001_103.kernel 0 B) /
      ((B : ℂ) * (window A B a h N / T001_103.kernel 0 B)))) = _
  unfold perVolume
  field_simp [Complex.ofReal_ne_zero.mpr hB.ne', kernel_zero_ne B, hW]

/-- Global raw susceptibility at an untuned Dirichlet root. -/
theorem root_raw (κ A a h : ℝ) (N : ℕ) (hN : phaseWindowSum h N = 0)
    (hr : rootFactor A a h ≠ 0) :
    Tendsto (fun B => perVolume 2 κ A B a h N) atTop
      (𝓝 (-4*(κ : ℂ)/(rootFactor A a h : ℂ))) := by
  simpa only [show phaseMoment 2 h N = moment2 h N from rfl,
    div_self (moment2_ne_zero_of_phaseWindowSum_eq_zero hN), mul_one] using
    root_perVolume 2 κ A a h N hN hr

def meanLimit (κ A a h : ℝ) : ℂ :=
  -4*(κ : ℂ)*(-Complex.I*(Real.tan (h/2) : ℂ)) / (rootFactor A a h : ℂ)

theorem root_density (κ A a h : ℝ) (N : ℕ) (hN : phaseWindowSum h N = 0)
    (hr : rootFactor A a h ≠ 0) :
    Tendsto (fun B => perVolume 1 κ A B a h N) atTop (𝓝 (meanLimit κ A a h)) := by
  have he : phaseMoment 1 h N = moment1 h N := by simp only [phaseMoment, moment1, pow_one]
  simpa only [meanLimit, he, moment1_div_moment2_eq_neg_I_tan hN] using
    root_perVolume 1 κ A a h N hN hr

/-- The connected global susceptibility subtracts the squared mean charge
before dividing by the total volume. -/
def connected (κ A B a h : ℝ) (N : ℕ) : ℂ :=
  perVolume 2 κ A B a h N - (((A+B)/κ : ℝ) : ℂ)*(perVolume 1 κ A B a h N)^2

theorem root_connected_linear (κ A a h : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N = 0) (hr : rootFactor A a h ≠ 0) :
    Tendsto (fun B : ℝ => connected κ A B a h N / (B : ℂ)) atTop
      (𝓝 (-(meanLimit κ A a h)^2 / (κ : ℂ))) := by
  have inv : Tendsto (fun B : ℝ => (B : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have ht := ((fraction_limit A).inv₀ one_ne_zero).div_const (κ : ℂ)
  have hm := (root_density κ A a h N hN hr).pow 2
  have hl := ((root_raw κ A a h N hN hr).mul inv).sub (ht.mul hm)
  rw [mul_zero, zero_sub, inv_one, one_div, ← neg_mul] at hl
  have he : -(κ : ℂ)⁻¹ * (meanLimit κ A a h)^2 = -(meanLimit κ A a h)^2 / (κ : ℂ) := by ring
  rw [he] at hl
  apply hl.congr
  intro B
  unfold connected
  rw [inv_div, sub_div]
  push_cast
  ring

theorem root_connected_unbounded {κ : ℝ} (hk : 0 < κ) (A a h : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N = 0) (hr : rootFactor A a h ≠ 0) :
    Tendsto (fun B : ℝ => ‖connected κ A B a h N‖) atTop atTop := by
  have ht : (Real.tan (h/2) : ℂ) ≠ 0 := by
    intro ht
    exact one_sub_two_I_tan_ne_one hN (by simp [ht])
  have hm : meanLimit κ A a h ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hk.ne'))
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ht)) (Complex.ofReal_ne_zero.mpr hr)
  have hc := (root_connected_linear κ A a h N hN hr).norm
  have hp := norm_pos_iff.mpr (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hm))
    (Complex.ofReal_ne_zero.mpr hk.ne'))
  apply (tendsto_id.atTop_mul_pos hp hc).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB.le]
  field_simp [hB.ne']
  exact mul_comm _ _

end LeanHEP.Topics.StrongCP.Extensions.T001_185.GasGlobal
end

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

noncomputable section

open LeanHEP Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

/-- Truncated sector sum with an additional factor w(q) on the total charge. -/
def weightedTrunc (n m N : ℕ) (β g : ℝ) (c : Fin n → ℂ) (w : ℤ → ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w q * Complex.exp (Complex.I * (g : ℂ) * (q : ℂ)) *
    windowSectorInt n m β q (expObs c)

/-- Raw total-charge second moment per plaquette at a fixed sector cutoff. -/
def globalRawTrunc (n m N : ℕ) (β gIn gOut : ℝ) : ℂ :=
  weightedTrunc n m N β gOut (localPhaseCoupling n (gIn - gOut)) (fun q => (q : ℂ)^2) /
    ZWindowTrunc n m N β gOut (localPhaseObs n (gIn - gOut)) / ((n+m : ℕ) : ℂ)

theorem weightedTrunc_limit {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {β : ℝ} (hb : 0 < β)
    (g : ℝ) (c : Fin n → ℂ) (w : ℤ → ℂ) :
    Tendsto (fun m => weightedTrunc n m N β g c w / (gVillainPer (n+m) β 0 : ℂ)) atTop
      (𝓝 ((∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w q * Complex.exp (Complex.I * (g : ℂ) * (q : ℂ))) *
        windowOpenExp n β 0 (expObs c))) := by
  unfold weightedTrunc
  simp_rw [Finset.sum_div]
  rw [Finset.sum_mul]
  apply tendsto_finset_sum_complex
  intro q _
  let a := w q * Complex.exp (Complex.I * (g : ℂ) * (q : ℂ))
  have hg := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_gVillainPer_ratio_one hb q).comp (tendsto_add_const_left_nat n))
  have H := (hg.mul (tendsto_E_fixedQ_expObs hn hb q c)).const_mul a
  simp only [Complex.ofReal_one, one_mul] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  change a * (((gVillainPer (n+m) β q / gVillainPer (n+m) β 0 : ℝ) : ℂ) *
    E_fixedQ n m β q (expObs c)) = a * windowSectorInt n m β q (expObs c) / _
  rw [E_fixedQ_expObs hn hm hb, windowSectorInt_expObs hn hm hb]
  push_cast
  ring

theorem weighted_one (n m N : ℕ) (β g : ℝ) (c : Fin n → ℂ) :
    weightedTrunc n m N β g c (fun _ => 1) = ZWindowTrunc n m N β g (expObs c) := by
  simp [weightedTrunc, ZWindowTrunc]

/-- At every regular cutoff the global raw susceptibility tends to zero. -/
theorem global_raw_trunc_regular {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {β g : ℝ} (hb : 0 < β)
    (hD : dirichletKernel N g ≠ 0) (gIn : ℝ) :
    Tendsto (fun m => globalRawTrunc n m N β gIn g) atTop (𝓝 0) := by
  let c := localPhaseCoupling n (gIn - g)
  have hnum := weightedTrunc_limit hn N hb g c (fun q => (q : ℂ)^2)
  have hden := weightedTrunc_limit hn N hb g c (fun _ => 1)
  simp only [one_mul, weighted_one] at hden
  have H := divide_limits hnum hden (mul_ne_zero hD (open_ne hb 0 c))
  have ht := H.2.mul ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_const_left_nat n))
  rw [mul_zero] at ht
  apply ht.congr
  intro m
  change _ * (1 / _) = _
  rw [mul_one_div]
  rfl

theorem scaled_den_root {n N j : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hj₁ : 1 ≤ j)
    (hj₂ : j ≤ 2*N) {β : ℝ} (hb : 0 < β) (c : Fin n → ℂ) :
    let g := 2 * Real.pi * (j : ℝ) / (2 * (N : ℝ) + 1)
    Tendsto (fun m => ((n+m : ℕ) : ℂ) * (ZWindowTrunc n m N β g (expObs c) /
      (gVillainPer (n+m) β 0 : ℂ))) atTop (𝓝 (windowOpenExp n β 0 (expObs c) *
        (-(2 * (Real.pi : ℂ)^2 * (β : ℂ)) * dirichletMom2 N g * rootWeight β g c))) := by
  intro g
  obtain ⟨hD, hM, hrat⟩ := dirichlet_at_root hN hj₁ hj₂
  have hm : dirichletMom1 N g = -Complex.I * (Real.tan (g / 2) : ℂ) * dirichletMom2 N g := by
    have H := (div_eq_iff (neg_ne_zero.mpr hM)).mp hrat
    linear_combination H
  have heq : -(2 * (Real.pi : ℂ)^2 * (β : ℂ)) * dirichletMom2 N g +
        2 * (Real.pi : ℂ) * cSum c * dirichletMom1 N g =
      -(2 * (Real.pi : ℂ)^2 * (β : ℂ)) * dirichletMom2 N g * rootWeight β g c := by
    rw [hm, rootWeight]
    field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero,
      show (β : ℂ) ≠ 0 by exact_mod_cast hb.ne']
    ring
  have H := tendsto_P_mul_ZWindowTrunc_at_root hn hb hD c
  rw [← open_zero hb, heq] at H
  exact H

/-- At a Dirichlet root with nonzero tilted leading coefficient the global raw
susceptibility retains the inverse of that coefficient. -/
theorem global_raw_trunc_root {n N j : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hj₁ : 1 ≤ j)
    (hj₂ : j ≤ 2*N) {β : ℝ} (hb : 0 < β) (gIn : ℝ) :
    let g := 2 * Real.pi * (j : ℝ) / (2 * (N : ℝ) + 1)
    let c := localPhaseCoupling n (gIn - g)
    rootWeight β g c ≠ 0 → Tendsto (fun m => globalRawTrunc n m N β gIn g) atTop
      (𝓝 (-1 / (2 * (Real.pi : ℂ)^2 * (β : ℂ) * rootWeight β g c))) := by
  intro g c hF
  have hnum := weightedTrunc_limit hn N hb g c (fun q => (q : ℂ)^2)
  have hden := scaled_den_root hn hN hj₁ hj₂ hb c
  have hM : dirichletMom2 N g ≠ 0 := (dirichlet_at_root hN hj₁ hj₂).2.1
  have hL : 2 * (Real.pi : ℂ)^2 * (β : ℂ) ≠ 0 := by
    exact_mod_cast (show 2 * Real.pi^2 * β ≠ 0 by positivity)
  have ho := open_ne hb 0 c
  have H := hnum.div hden (mul_ne_zero ho (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hL) hM) hF))
  change Tendsto _ _ (𝓝 ((dirichletMom2 N g * windowOpenExp n β 0 (expObs c)) / _)) at H
  have heq : (dirichletMom2 N g * windowOpenExp n β 0 (expObs c)) /
      (windowOpenExp n β 0 (expObs c) * (-(2 * (Real.pi : ℂ)^2 * (β : ℂ)) * dirichletMom2 N g * rootWeight β g c)) =
      -1 / (2 * (Real.pi : ℂ)^2 * (β : ℂ) * rootWeight β g c) := by field_simp
  rw [heq] at H
  apply H.congr
  intro m
  have hG : (gVillainPer (n+m) β 0 : ℂ) ≠ 0 := by exact_mod_cast (gVillainPer_pos (by omega : 1 ≤ n+m) hb 0).ne'
  change (weightedTrunc n m N β g c (fun q => (q : ℂ)^2) / (gVillainPer (n+m) β 0 : ℂ)) /
    (((n+m : ℕ) : ℂ) * (ZWindowTrunc n m N β g (expObs c) / (gVillainPer (n+m) β 0 : ℂ))) =
    weightedTrunc n m N β g c (fun q => (q : ℂ)^2) / ZWindowTrunc n m N β g (expObs c) / ((n+m : ℕ) : ℂ)
  rw [mul_div_assoc', div_div_div_cancel_right₀ hG]
  ring

/-- At the tuned root the raw global susceptibility has no finite limit: the
weighted q² numerator has a surviving moment, whereas the scaled denominator vanishes. -/
theorem global_raw_trunc_tuned {n N j : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hj₁ : 1 ≤ j)
    (hj₂ : j ≤ 2*N) {β : ℝ} (hb : 0 < β) (gIn : ℝ) :
    let g := 2 * Real.pi * (j : ℝ) / (2 * (N : ℝ) + 1)
    let c := localPhaseCoupling n (gIn - g)
    rootWeight β g c = 0 → ∀ L : ℂ, ¬ Tendsto (fun m => globalRawTrunc n m N β gIn g) atTop (𝓝 L) := by
  intro g c hF L hL
  have hnum := weightedTrunc_limit hn N hb g c (fun q => (q : ℂ)^2)
  have hden := scaled_den_root hn hN hj₁ hj₂ hb c
  change Tendsto _ _ (𝓝 (windowOpenExp n β 0 (expObs c) * (_ * rootWeight β g c))) at hden
  rw [hF, mul_zero, mul_zero] at hden
  have H := hL.mul hden
  rw [mul_zero] at H
  have hz : Tendsto (fun m => weightedTrunc n m N β g c (fun q => (q : ℂ)^2) /
      (gVillainPer (n+m) β 0 : ℂ)) atTop (𝓝 0) := by
    apply H.congr'
    filter_upwards [trunc_phase_eventually_ne hn N hb g (gIn-g)] with m hD
    have hp : ((n+m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n+m ≠ 0 by omega)
    change (_ / ZWindowTrunc n m N β g (expObs c) / ((n+m : ℕ) : ℂ)) *
      (((n+m : ℕ) : ℂ) * (ZWindowTrunc n m N β g (expObs c) / _)) = _
    change ZWindowTrunc n m N β g (expObs c) ≠ 0 at hD
    rw [← mul_assoc, div_mul_cancel₀ _ hp, div_mul_div_cancel₀ hD]
  exact mul_ne_zero (dirichlet_at_root hN hj₁ hj₂).2.1 (open_ne hb 0 c) (tendsto_nhds_unique hnum hz)

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

noncomputable section

open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

/-- Uniform-angle moment generating function for the total charge density.
The total volume is 1+m, with one plaquette used to recover its derivatives. -/
def totalDensitySource (m : ℕ) (β g t : ℝ) : ℂ :=
  (∑' q : ℤ, ZVillainSector (1+m) β g q *
    Complex.exp ((t : ℂ) * (q : ℂ) / ((1+m : ℕ) : ℂ))) / (ZVillainPer (1+m) β g : ℂ)

def gaussianCorrection (m : ℕ) (β : ℝ) : ℂ :=
  -(m : ℂ) / (8 * (Real.pi : ℂ)^2 * (β : ℂ) * ((1+m : ℕ) : ℂ))

theorem totalDensity_source_eq {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hb : 0 < β) (g t : ℝ) :
    totalDensitySource m β g t =
      Complex.exp (gaussianCorrection m β * (t : ℂ)^2) *
      EWindowFull 1 m β g (chargeSourceObs 1 (t : ℂ)) := by
  unfold totalDensitySource EWindowFull
  rw [ZWindowFull_one_eq_ZVillainPer (by decide) hm hb, ← mul_div_assoc]
  apply congrArg (· / (ZVillainPer (1+m) β g : ℂ))
  unfold ZWindowFull
  rw [← tsum_mul_left]
  apply tsum_congr
  intro q
  rw [chargeSourceObs, windowSectorInt_expObs (by decide) hm hb, cSqSum_chargeSource, cSum_chargeSource]
  unfold ZVillainSector
  let G := (gVillainPer (1+m) β q : ℂ)
  let A := Complex.exp (Complex.I * (g : ℂ) * (q : ℂ))
  have hr (u v w : ℂ) (h : u = v + w) : G * A * Complex.exp u =
      Complex.exp v * (A * (G * Complex.exp w)) := by rw [h, Complex.exp_add]; ring
  apply hr
  unfold gaussianCorrection
  push_cast
  have hp : (1:ℂ) + m ≠ 0 := by exact_mod_cast (show 1+m ≠ 0 by omega)
  field_simp [hp, show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero,
    show (β : ℂ) ≠ 0 by exact_mod_cast hb.ne']
  ring

theorem windowSource_diff {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hb : 0 < β) (g : ℝ) :
    Differentiable ℝ (fun t : ℝ => EWindowFull 1 m β g (chargeSourceObs 1 (t : ℂ))) := by
  let z : ℤ → ℂ := fun q => Complex.I * ((-(1/(2*Real.pi*β)) * ((q:ℝ) - g/(2*Real.pi)) : ℝ) : ℂ)
  let f (t : ℝ) := ∑' q : ℤ, ((villainMode β q g)^(1+m) : ℂ) *
    (z q)^0 * Complex.exp (z q * (t : ℂ))
  have heq : (fun t : ℝ => EWindowFull 1 m β g (chargeSourceObs 1 (t : ℂ))) =
      fun t : ℝ => Complex.exp (0 + 0 * (t : ℂ) + (1 / (8 * (Real.pi : ℂ)^2 * (β : ℂ))) * (t : ℂ)^2) *
      f t / (ZVillainPer (1+m) β g : ℂ) := by
    funext t
    rw [EWindowFull_chargeSource_eq (by decide) hm hb]
    apply congrArg (· / (ZVillainPer (1+m) β g : ℂ))
    apply congrArg₂ (· * ·)
    · congr 1; push_cast; ring
    · apply tsum_congr
      intro q
      simp only [pow_zero, mul_one]
      congr 2
      dsimp [z]
      push_cast
      ring
  rw [heq]
  intro t
  have hd : DifferentiableAt ℝ f t :=
    (hasDerivAt_dual_osc_series (by omega : 1 ≤ 1+m) hb g (-(1/(2*Real.pi*β))) 0 t).differentiableAt
  exact (((hasDerivAt_cexp_quad 0 0 _ t).differentiableAt).mul hd).div_const _

theorem totalDensity_source_zero {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hb : 0 < β) (g : ℝ) :
    EWindowFull 1 m β g (chargeSourceObs 1 (0:ℂ)) = 1 := by
  have hf : chargeSourceObs 1 (0:ℂ) = (fun _ => 1) := by funext x; simp [chargeSourceObs, expObs, chargeSourceCoupling]
  rw [hf, EWindowFull, div_self]
  rw [ZWindowFull_one_eq_ZVillainPer (by decide) hm hb]
  exact_mod_cast (ZVillainPer_pos (by omega : 1 ≤ 1+m) hb g).ne'

theorem totalDensity_derivatives {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hb : 0 < β) (g : ℝ) :
    let E := fun t : ℝ => EWindowFull 1 m β g (chargeSourceObs 1 (t : ℂ))
    deriv (totalDensitySource m β g) 0 = deriv E 0 ∧
      deriv (deriv (totalDensitySource m β g)) 0 = 2 * gaussianCorrection m β + deriv (deriv E) 0 := by
  intro E
  let h := gaussianCorrection m β
  let A (t : ℝ) := Complex.exp (0 + 0 * (t : ℂ) + h * (t : ℂ)^2)
  have heq : totalDensitySource m β g = fun t => A t * E t := by
    funext t; simpa [A,E,h] using totalDensity_source_eq hm hb g t
  have hA (t : ℝ) : HasDerivAt A (A t * (2*h*(t:ℂ))) t := by
    simpa [A] using hasDerivAt_cexp_quad 0 0 h t
  have hE (t : ℝ) : HasDerivAt E (deriv E t) t := (windowSource_diff hm hb g t).hasDerivAt
  have hd : deriv (totalDensitySource m β g) = fun t => (A t * (2*h*(t:ℂ))) * E t + A t * deriv E t := by
    funext t; rw [heq]; exact ((hA t).fun_mul (hE t)).deriv
  have hA0 : A 0 = 1 := by simp [A]
  have hE0 : E 0 = 1 := by simpa [E] using totalDensity_source_zero hm hb g
  have hl : HasDerivAt (fun t : ℝ => 2*h*(t:ℂ)) (2*h) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul (2*h)
  have hE2 : HasDerivAt (deriv E) (deriv (deriv E) 0) 0 :=
    (hasSecondDerivAt_EWindowFull_chargeSource (by decide) hm hb g).differentiableAt.hasDerivAt
  rw [hd]
  constructor
  · simp [hA0]
  · have H := ((((hA 0).fun_mul hl).fun_mul (hE 0)).fun_add ((hA 0).fun_mul hE2)).deriv
    simpa only [hE0,hA0,Complex.ofReal_zero,mul_zero,zero_mul,zero_add,add_zero,one_mul,mul_one] using H

/-- Uniform-angle raw susceptibility, expressed as the second total-density
source derivative times the total number of plaquettes. -/
def uniformRaw (m : ℕ) (β g : ℝ) : ℂ :=
  ((1+m : ℕ) : ℂ) * deriv (deriv (totalDensitySource m β g)) 0

def uniformConnected (m : ℕ) (β g : ℝ) : ℂ :=
  uniformRaw m β g - ((1+m : ℕ) : ℂ) * (deriv (totalDensitySource m β g) 0)^2

theorem correction_limit (β : ℝ) :
    Tendsto (fun m => 2 * gaussianCorrection m β) atTop (𝓝 (-1 / (4 * (Real.pi : ℂ)^2 * (β : ℂ)))) := by
  have H := (tendsto_natCast_div_add_atTop (1:ℂ)).mul_const (-1 / (4*(Real.pi:ℂ)^2*(β:ℂ)))
  rw [one_mul] at H
  apply H.congr
  intro m
  unfold gaussianCorrection
  push_cast
  rw [add_comm (m : ℂ) 1]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Linear growth coefficient of the raw uniform-angle global susceptibility
in the interior of a branch. -/
theorem uniform_raw_slope {β g : ℝ} (hb : 0 < β) (hl : -Real.pi < g) (hh : g < Real.pi) :
    Tendsto (fun m => uniformRaw m β g / ((1+m : ℕ) : ℂ)) atTop
      (𝓝 (-((g : ℂ)^2) / (16 * (Real.pi : ℂ)^4 * (β : ℂ)^2))) := by
  have H := (correction_limit β).add (tendsto_secondDeriv_EWindowFull_chargeSource (by decide : 1 ≤ 1) hb hl hh)
  have he : -1 / (4 * (Real.pi : ℂ)^2 * (β : ℂ)) +
      ((1:ℂ) / (4 * (Real.pi : ℂ)^2 * (β : ℂ)) - (1:ℂ)^2 * (g:ℂ)^2 / (16 * (Real.pi:ℂ)^4 * (β:ℂ)^2)) =
      -((g:ℂ)^2) / (16 * (Real.pi:ℂ)^4 * (β:ℂ)^2) := by ring
  simp only [Nat.cast_one] at H
  rw [he] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [uniformRaw, mul_div_cancel_left₀ _ (by exact_mod_cast (show 1+m ≠ 0 by omega)),
    (totalDensity_derivatives hm hb g).2]

/-- At the uniform crossing both the raw and connected global susceptibilities
have the same strictly negative linear growth coefficient. -/
theorem uniform_crossing_slopes {β : ℝ} (hb : 0 < β) :
    let L := -1 / (16 * (Real.pi : ℂ)^2 * (β : ℂ)^2)
    Tendsto (fun m => uniformRaw m β Real.pi / ((1+m : ℕ) : ℂ)) atTop (𝓝 L) ∧
    Tendsto (fun m => uniformConnected m β Real.pi / ((1+m : ℕ) : ℂ)) atTop (𝓝 L) := by
  intro L
  obtain ⟨h0,h2⟩ := tendsto_deriv_and_secondDeriv_EWindowFull_chargeSource_pi (by decide : 1 ≤ 1) hb
  have H := (correction_limit β).add h2
  have he : -1 / (4 * (Real.pi : ℂ)^2 * (β : ℂ)) +
      ((1:ℂ) / (4 * (Real.pi : ℂ)^2 * (β : ℂ)) - (1:ℂ)^2 / (16 * (Real.pi:ℂ)^2 * (β:ℂ)^2)) = L := by
    dsimp [L]; ring
  simp only [Nat.cast_one] at H
  rw [he] at H
  have hr : Tendsto (fun m => uniformRaw m β Real.pi / ((1+m : ℕ) : ℂ)) atTop (𝓝 L) := by
    apply H.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [uniformRaw, mul_div_cancel_left₀ _ (by exact_mod_cast (show 1+m ≠ 0 by omega)),
      (totalDensity_derivatives hm hb Real.pi).2]
  refine ⟨hr, hr.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [uniformConnected, (totalDensity_derivatives hm hb Real.pi).1, h0 m hm]
  simp

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

noncomputable section

open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

def dualMean (P : ℕ) (β g : ℝ) (w : ℤ → ℂ) : ℂ :=
  (∑' q, w q * ((villainMode β q g : ℂ)^P)) / (ZVillainPer P β g : ℂ)

theorem fast_mode_concentration {β g : ℝ} (hb : 0 < β) (hl : -Real.pi < g) (hh : g < Real.pi)
    (w : ℤ → ℂ) (hs : ∀ P : ℕ, 1 ≤ P → Summable (fun q => ‖w q‖ * (villainMode β q g)^P)) :
    Tendsto (fun m : ℕ => ((1+m : ℕ) : ℂ) * (dualMean (1+m) β g w - w 0)) atTop (𝓝 0) := by
  let v (q : ℤ) := villainMode β q g
  let gap := (1 - |g| / Real.pi) / (2*β)
  have hg : 0 < gap := div_pos (sub_pos.mpr ((div_lt_one Real.pi_pos).mpr (abs_lt.mpr ⟨hl,hh⟩))) (by positivity)
  let r := Real.exp (-gap)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hg)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hv (q) : 0 < v q := villainMode_pos hb q g
  have hrq (q : ℤ) (hq : q ≠ 0) : v q / v 0 ≤ r := by
    obtain ⟨hn,hbnd⟩ := mode_gap_of_mem_Ioo hb hl hh q (by simpa using hq)
    have hna : (1:ℝ) ≤ ((q-0).natAbs:ℝ) := by exact_mod_cast hn
    have H := le_trans (le_mul_of_one_le_left hg.le hna) hbnd
    dsimp [v, r, villainMode]
    rw [mul_div_mul_left _ _ (by positivity : 1 / Real.sqrt (2*Real.pi*β) ≠ 0), ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    dsimp only [gap] at *
    calc
      _ = -((((q : ℝ) - g/(2*Real.pi))^2 - (0 - g/(2*Real.pi))^2)/(2*β)) := by push_cast; ring
      _ ≤ _ := neg_le_neg H
  let b (q : ℤ) := (‖w q‖ + ‖w 0‖) * v q / v 0
  have hsum : Summable b := by
    have hw := hs 1 (by decide)
    have h := (hw.add ((summable_villainMode_pow (by decide : 1 ≤ 1) hb g).mul_left ‖w 0‖)).mul_right (v 0)⁻¹
    simpa [b, v, add_mul, div_eq_mul_inv] using h
  have hp (m : ℕ) := ZVillainPer_pos (by omega : 1 ≤ 1+m) hb g
  have hbound (m : ℕ) :
      ‖dualMean (1+m) β g w - w 0‖ ≤ (∑' q, b q) * r^m := by
    let P := 1+m
    have hV : 0 < ZVillainPer P β g := hp m
    have hVC : (ZVillainPer P β g : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
    have hsplit : dualMean P β g w - w 0 =
        (∑' q, (w q - w 0) * (v q : ℂ)^P) / (ZVillainPer P β g : ℂ) := by
      unfold dualMean
      rw [div_sub' hVC]
      have hsum₁ : Summable (fun q => w q * (v q : ℂ)^P) := by
        apply Summable.of_norm
        simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv _)] using hs P (by dsimp [P]; omega)
      have hsum₂ : Summable (fun q => w 0 * (v q : ℂ)^P) := by
        apply Summable.of_norm
        simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv _)] using
          (summable_villainMode_pow (by omega : 1 ≤ 1+m) hb g).mul_left ‖w 0‖
      congr 1
      rw [ZVillainPer, Complex.ofReal_tsum, mul_comm _ (w 0), ← tsum_mul_left]
      simp_rw [Complex.ofReal_pow]
      rw [← hsum₁.tsum_sub hsum₂]
      apply tsum_congr; intro q; ring
    rw [hsplit, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV]
    apply (div_le_iff₀ hV).mpr
    have hbnd : ‖∑' q, (w q - w 0) * (v q : ℂ)^P‖ ≤ (∑' q, b q) * (r^m * (v 0)^P) := by
      apply tsum_of_norm_bounded (hsum.hasSum.mul_right _)
      intro q
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv q)]
      have hb₀ : 0 ≤ b q := div_nonneg (mul_nonneg (by positivity) (hv _).le) (hv _).le
      by_cases hq : q = 0
      · subst q
        simp only [sub_self, norm_zero, zero_mul]
        exact mul_nonneg hb₀ (mul_nonneg (pow_nonneg hr0 m) (pow_nonneg (hv _).le _))
      · have ht := pow_le_pow_left₀ (div_nonneg (hv q).le (hv 0).le) (hrq q hq) m
        apply le_trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg (hv q).le P))
        calc
          _ = b q * ((v q / v 0)^m * (v 0)^P) := by
            dsimp only [b,P]
            rw [pow_add, pow_add, pow_one, pow_one, div_pow]
            field_simp [(hv 0).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ht (pow_nonneg (hv _).le _)) hb₀
    apply hbnd.trans
    have hZ : (v 0)^P ≤ ZVillainPer P β g :=
      (summable_villainMode_pow (by omega : 1 ≤ 1+m) hb g).le_tsum 0 (fun q _ => pow_nonneg (hv q).le _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hZ (mul_nonneg (tsum_nonneg fun q =>
      div_nonneg (mul_nonneg (by positivity) (hv q).le) (hv 0).le) (pow_nonneg hr0 m))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun m : ℕ => ((1+m : ℕ) : ℝ) * ((∑' q, b q)*r^m)) atTop (𝓝 0) := by
    have H := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).add
      (tendsto_self_mul_const_pow_of_lt_one hr0 hr)).mul_const (∑' q, b q)
    rw [zero_add, zero_mul] at H
    exact H.congr fun m => by push_cast; ring
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hlim
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hbound m) (Nat.cast_nonneg _)

def modeSlope (β g : ℝ) (q : ℤ) : ℂ :=
  -Complex.I * (1 / (2 * (Real.pi : ℂ) * (β : ℂ))) * (((q : ℝ) - g/(2*Real.pi) : ℝ) : ℂ)

theorem modeSlope_summable {β : ℝ} (hb : 0 < β) (g : ℝ) (i : ℕ) (P : ℕ) (hP : 1 ≤ P) :
    Summable (fun q => ‖modeSlope β g q ^ i‖ * (villainMode β q g)^P) := by
  have H := (summable_shift_pow_mul_villainMode_pow hP hb g i).mul_left
    (‖-Complex.I * (1/(2*(Real.pi:ℂ)*(β:ℂ)))‖^i)
  apply H.congr
  intro q
  simp only [modeSlope, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  ring

theorem density_dual {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hb : 0 < β) (g : ℝ) :
    let p : ℂ := ((1+m : ℕ) : ℂ)
    let w := modeSlope β g
    deriv (totalDensitySource m β g) 0 = dualMean (1+m) β g w ∧
    deriv (deriv (totalDensitySource m β g)) 0 =
      1 / (4 * (Real.pi : ℂ)^2 * (β : ℂ) * p) + dualMean (1+m) β g (fun q => w q ^ 2) := by
  intro p w
  rw [(totalDensity_derivatives hm hb g).1, (totalDensity_derivatives hm hb g).2,
    (hasDerivAt_EWindowFull_chargeSource (by decide) hm hb g).deriv,
    (hasSecondDerivAt_EWindowFull_chargeSource (by decide) hm hb g).deriv]
  simp only [Nat.cast_one]
  have hs (i : ℕ) : (∑' q, ((villainMode β q g : ℂ)^(1+m)) * (w q)^i) =
      (∑' q, (w q)^i * ((villainMode β q g : ℂ)^(1+m))) := tsum_congr fun _ => mul_comm _ _
  constructor
  · unfold dualMean; congr 1; apply tsum_congr; intro q; exact mul_comm _ _
  · unfold dualMean; change 2 * gaussianCorrection m β + (_ + ((∑' q, ((villainMode β q g : ℂ)^(1+m)) * (w q)^2) / _)) = _
    rw [hs]
    have hbase : 2 * gaussianCorrection m β + 1 / (4 * (Real.pi : ℂ)^2 * (β : ℂ)) =
        1 / (4 * (Real.pi : ℂ)^2 * (β : ℂ) * p) := by
      unfold gaussianCorrection; dsimp only [p]; push_cast
      field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero,
        show (β : ℂ) ≠ 0 by exact_mod_cast hb.ne',
        show (1:ℂ) + m ≠ 0 by exact_mod_cast (show 1+m ≠ 0 by omega)]
      ring
    rw [← add_assoc, hbase]

/-- At every uniform angle strictly inside a branch the connected global
susceptibility converges to the Gaussian susceptibility. At zero angle
the raw global susceptibility has the same limit. -/
theorem uniform_connected_central {β g : ℝ} (hb : 0 < β) (hl : -Real.pi < g) (hh : g < Real.pi) :
    Tendsto (fun m => uniformConnected m β g) atTop (𝓝 (1 / (4 * (Real.pi:ℂ)^2 * (β:ℂ)))) ∧
    (g = 0 → Tendsto (fun m => uniformRaw m β g) atTop (𝓝 (1 / (4 * (Real.pi:ℂ)^2 * (β:ℂ))))) := by
  let w := modeSlope β g
  let a (m : ℕ) := dualMean (1+m) β g w
  let b (m : ℕ) := dualMean (1+m) β g (fun q => w q ^ 2)
  let p (m : ℕ) : ℂ := ((1+m : ℕ) : ℂ)
  let C := 1 / (4 * (Real.pi:ℂ)^2 * (β:ℂ))
  have hp (m : ℕ) : p m ≠ 0 := by dsimp [p]; exact_mod_cast (show 1+m ≠ 0 by omega)
  have h1 : Tendsto (fun m => p m * (a m - w 0)) atTop (𝓝 0) := by
    simpa only [pow_one] using fast_mode_concentration hb hl hh (fun q => w q ^ 1) (modeSlope_summable hb g 1)
  have h2 : Tendsto (fun m => p m * (b m - (w 0)^2)) atTop (𝓝 0) :=
    fast_mode_concentration hb hl hh _ (modeSlope_summable hb g 2)
  have ha : Tendsto a atTop (𝓝 (w 0)) := by
    have H := (h1.mul ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).comp
      (tendsto_add_const_left_nat 1))).add_const (w 0)
    rw [mul_zero, zero_add] at H
    apply H.congr
    intro m
    change p m * (a m - w 0) * (1 / p m) + w 0 = _
    field_simp [hp m]
    ring
  have hraw (m : ℕ) (hm : 1 ≤ m) : uniformRaw m β g = C + p m * b m := by
    rw [uniformRaw, (density_dual hm hb g).2, mul_add]
    change p m * (1 / (_ * p m)) + p m * b m = C + p m * b m
    unfold C
    field_simp [hp m]
  constructor
  · have H := (h2.sub (h1.mul (ha.add_const (w 0)))).const_add C
    rw [zero_mul, sub_zero, add_zero] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [uniformConnected, hraw m hm, (density_dual hm hb g).1]
    change C + (_ - _) = C + p m * b m - p m * (a m)^2
    ring
  · intro hg
    have hz : w 0 = 0 := by simp [w,modeSlope,hg]
    simp only [hz, zero_pow (by decide : 2 ≠ 0), sub_zero] at h2
    have H := h2.const_add C
    rw [add_zero] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (hraw m hm).symm

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

noncomputable section

open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

/-- Exact normalized total-charge density source for nonuniform angles. -/
def tiltedTotalSource (n m : ℕ) (β gIn gOut t : ℝ) : ℂ :=
  (∑' q : ℤ, (Complex.exp (Complex.I * (gOut : ℂ) * (q : ℂ)) *
    windowSectorInt n m β q (localPhaseObs n (gIn - gOut))) *
    Complex.exp ((t : ℂ) * (q : ℂ) / ((n+m : ℕ) : ℂ))) /
    ZWindowFull n m β gOut (localPhaseObs n (gIn - gOut))

/-- All global moment sources, and hence all source derivatives, coincide
at finite volume with those of the uniform system at the volume-weighted angle. -/
theorem tiltedTotalSource_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {β : ℝ} (hb : 0 < β)
    (gIn gOut : ℝ) : tiltedTotalSource n m β gIn gOut =
      totalDensitySource (n+m-1) β (gOut + n * (gIn - gOut) / ((n+m : ℕ) : ℝ)) := by
  let p := n+m
  let d := gIn - gOut
  let c := localPhaseCoupling n d
  let θ := gOut + n * d / (p : ℝ)
  let A := cSqSum c / (2 * (β : ℂ)) - (cSum c)^2 / (2 * (β : ℂ) * (p : ℂ))
  have hterm (q : ℤ) : Complex.exp (Complex.I * (gOut : ℂ) * (q : ℂ)) *
      windowSectorInt n m β q (localPhaseObs n d) = Complex.exp A * ZVillainSector p β θ q := by
    rw [localPhaseObs, windowSectorInt_expObs hn hm hb]
    have harg : Complex.I * (gOut : ℂ) * (q : ℂ) +
        (cSqSum c / (2 * (β : ℂ)) + ((2 * Real.pi * (q : ℝ) / (p : ℝ) : ℝ) : ℂ) * cSum c -
          (cSum c)^2 / (2 * (β : ℂ) * (p : ℂ))) = A + Complex.I * (θ : ℂ) * (q : ℂ) := by
      dsimp only [A,θ,c]
      rw [cSum_localPhase]
      push_cast
      have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp [hπ, show (p : ℂ) ≠ 0 by exact_mod_cast (show p ≠ 0 by dsimp [p]; omega),
        show (β : ℂ) ≠ 0 by exact_mod_cast hb.ne']
      ring
    let G := (gVillainPer p β q : ℂ)
    calc
      _ = G * Complex.exp (Complex.I * (gOut : ℂ) * (q : ℂ) +
          (cSqSum c / (2 * (β : ℂ)) + ((2 * Real.pi * (q : ℝ) / (p : ℝ) : ℝ) : ℂ) * cSum c -
          (cSum c)^2 / (2 * (β : ℂ) * (p : ℂ)))) := by rw [Complex.exp_add]; ring
      _ = _ := by unfold ZVillainSector; rw [harg, Complex.exp_add]; ring
  funext t
  change (∑' q : ℤ, (Complex.exp (Complex.I * (gOut : ℂ) * (q : ℂ)) *
    windowSectorInt n m β q (localPhaseObs n d)) * Complex.exp ((t : ℂ) * (q : ℂ) / (p : ℂ))) /
    ZWindowFull n m β gOut (localPhaseObs n d) = totalDensitySource (p-1) β θ t
  have hp : 1+(p-1) = p := by dsimp [p]; omega
  unfold totalDensitySource ZWindowFull
  rw [hp]
  simp_rw [hterm, mul_assoc (Complex.exp A), tsum_mul_left]
  rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _),
    ← ZVillainPer_eq_tsum_gVillainPer (by dsimp [p]; omega : 1 ≤ p) hb θ]

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

noncomputable section
open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

def effective (n m : ℕ) (a h : ℝ) : ℝ := h + n*(a-h) / ((n+m : ℕ) : ℝ)

def regionWeight (n m : ℕ) (β a h : ℝ) (q : ℤ) : ℝ :=
  (villainMode β q a)^n * (villainMode β q h / villainMode β 0 h)^m

theorem split_modes {n m : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β) (a h : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℤ, (villainMode β q (effective n m a h))^(n+m) =
      C * regionWeight n m β a h q := by
  let e := (n : ℝ)*m / ((n+m : ℕ) : ℝ) * ((a-h)/(2*Real.pi))^2 / (2*β)
  refine ⟨Real.exp e * (villainMode β 0 h)^m,
    mul_pos (Real.exp_pos _) (pow_pos (villainMode_pos hb _ _) _), fun q => ?_⟩
  have hr : (villainMode β 0 h)^m * regionWeight n m β a h q =
      (villainMode β q a)^n * (villainMode β q h)^m := by
    rw [regionWeight, div_pow]
    field_simp [(villainMode_pos hb 0 h).ne']
  rw [mul_assoc, hr]
  let E (g : ℝ) := -(1/(2*β)) * ((q : ℝ) - g/(2*Real.pi))^2
  have hex : ((n+m : ℕ) : ℝ)*E (effective n m a h) = e + (n : ℝ)*E a + (m : ℝ)*E h := by
    dsimp only [E,e,effective]
    push_cast
    have hp : (n : ℝ)+m ≠ 0 := by exact_mod_cast (show n+m ≠ 0 by omega)
    field_simp [Real.pi_ne_zero,hb.ne',hp]
    ring
  let pref := 1/Real.sqrt (2*Real.pi*β)
  change (pref*Real.exp (E (effective n m a h)))^(n+m) =
    Real.exp e * ((pref*Real.exp (E a))^n * (pref*Real.exp (E h))^m)
  simp only [mul_pow, ← Real.exp_natCast_mul]
  rw [hex, Real.exp_add, Real.exp_add, pow_add]
  ring

theorem dual_mean_split {n m : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β) (a h : ℝ)
    (w : ℤ → ℂ) : dualMean (n+m) β (effective n m a h) w =
      (∑' q, w q * (regionWeight n m β a h q : ℂ)) / ∑' q, (regionWeight n m β a h q : ℂ) := by
  obtain ⟨C,hC,hfac⟩ := split_modes (m := m) hn hb a h
  simp only [dualMean, ZVillainPer, Complex.ofReal_tsum, ← Complex.ofReal_pow, hfac, Complex.ofReal_mul]
  simp_rw [mul_left_comm _ (C : ℂ), tsum_mul_left]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hC.ne')

theorem effective_limit (n : ℕ) (a h : ℝ) :
    Tendsto (fun m : ℕ => effective n m a h) atTop (𝓝 h) := by
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_const_left_nat n)).const_div_atTop
    ((n : ℝ)*(a-h))
  simpa only [effective, Function.comp_apply, add_zero] using ht.const_add h

theorem slope_shift (β a g : ℝ) (q : ℤ) :
    modeSlope β g q = modeSlope β a q + (modeSlope β g 0 - modeSlope β a 0) := by
  simp only [modeSlope, Complex.ofReal_sub]
  ring

theorem project_modes {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β) (a h : ℝ)
    (S : Finset ℤ) (hs : ∀ q ∈ S, villainMode β q h = villainMode β 0 h)
    (ht : ∀ q ∉ S, villainMode β q h < villainMode β 0 h) (i : ℕ) :
    Tendsto (fun m : ℕ => ∑' q : ℤ,
      (modeSlope β (effective n m a h) q)^i * (regionWeight n m β a h q : ℂ))
      atTop (𝓝 (∑ q ∈ S, (modeSlope β h q)^i * ((villainMode β q a : ℂ)^n))) := by
  let z (m : ℕ) (q : ℤ) := modeSlope β (effective n m a h) q
  have hz (q : ℤ) : Tendsto (fun m => z m q) atTop (𝓝 (modeSlope β h q)) :=
    (show Continuous (fun x : ℝ => modeSlope β x q) by unfold modeSlope; fun_prop).continuousAt.tendsto.comp
      (effective_limit n a h)
  let K := ‖modeSlope β h 0 - modeSlope β a 0‖ + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbound : ∀ᶠ m : ℕ in atTop, ‖z m 0 - modeSlope β a 0‖ < K :=
    ((hz 0).sub_const (modeSlope β a 0)).norm.eventually_lt_const (by dsimp [K]; linarith)
  let B (q : ℤ) := (2:ℝ)^(i-1) * (‖modeSlope β a q‖^i + K^i) * (villainMode β q a)^n
  have hbase := (modeSlope_summable hb a i n hn).add
    ((summable_villainMode_pow hn hb a).mul_left (K^i))
  have hB : Summable B := by
    simpa only [B, norm_pow, mul_assoc, add_mul] using hbase.mul_left ((2:ℝ)^(i-1))
  let f (q : ℤ) := if q ∈ S then (modeSlope β h q)^i * ((villainMode β q a : ℂ)^n) else 0
  have hf : ∑' q, f q = ∑ q ∈ S, (modeSlope β h q)^i * ((villainMode β q a : ℂ)^n) := by
    rw [tsum_eq_sum (s := S) (fun q hq => by simp [f,hq])]
    exact Finset.sum_congr rfl fun q hq => by simp [f,hq]
  rw [← hf]
  refine tendsto_tsum_of_dominated_convergence hB ?_ ?_
  · intro q
    by_cases hq : q ∈ S
    · simpa only [f,ite_eq_left hq,regionWeight,hs q hq,div_self (villainMode_pos hb 0 h).ne',
        one_pow,mul_one,Complex.ofReal_pow] using ((hz q).pow i).mul_const ((villainMode β q a : ℂ)^n)
    · have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (villainMode_pos hb q h).le (villainMode_pos hb 0 h).le)
        ((div_lt_one (villainMode_pos hb 0 h)).mpr (ht q hq))
      have hR := ((Complex.continuous_ofReal.tendsto _).comp hp).const_mul ((villainMode β q a : ℂ)^n)
      simpa only [f,ite_eq_right hq,regionWeight,Complex.ofReal_mul,Complex.ofReal_pow,Function.comp_apply,
        Complex.ofReal_zero,mul_zero] using ((hz q).pow i).mul hR
  · filter_upwards [hbound] with m hm q
    have hv (r : ℤ) : 0 < villainMode β r h := villainMode_pos hb _ _
    have hr : villainMode β q h / villainMode β 0 h ≤ 1 :=
      (div_le_one (hv 0)).mpr (by by_cases hq : q ∈ S; exact (hs q hq).le; exact (ht q hq).le)
    have hr0 := div_nonneg (hv q).le (hv 0).le
    have hW : 0 ≤ regionWeight n m β a h q := mul_nonneg (pow_nonneg (villainMode_pos hb q a).le _) (pow_nonneg hr0 _)
    have hle : regionWeight n m β a h q ≤ (villainMode β q a)^n :=
      mul_le_of_le_one_right (pow_nonneg (villainMode_pos hb q a).le _) (pow_le_one₀ hr0 hr)
    have hzle : ‖z m q‖ ≤ ‖modeSlope β a q‖ + K := by
      rw [show z m q = modeSlope β a q + (z m 0-modeSlope β a 0) from slope_shift _ _ _ _]
      exact (norm_add_le ..).trans (add_le_add_right hm.le _)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hW]
    exact mul_le_mul (le_trans (pow_le_pow_left₀ (norm_nonneg _) hzle i)
      (add_pow_le (norm_nonneg _) hK i)) hle hW (by positivity)

theorem normalized_projection {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β) (a h : ℝ)
    (S : Finset ℤ) (hs : ∀ q ∈ S, villainMode β q h = villainMode β 0 h)
    (ht : ∀ q ∉ S, villainMode β q h < villainMode β 0 h)
    (hD : (∑ q ∈ S, (villainMode β q a : ℂ)^n) ≠ 0) (i : ℕ) :
    Tendsto (fun m : ℕ => dualMean (n+m) β (effective n m a h)
      (fun q => (modeSlope β (effective n m a h) q)^i)) atTop
      (𝓝 ((∑ q ∈ S, (modeSlope β h q)^i * (villainMode β q a : ℂ)^n) /
        ∑ q ∈ S, (villainMode β q a : ℂ)^n)) := by
  have hd := project_modes hn hb a h S hs ht 0
  simp only [pow_zero, one_mul] at hd
  simpa only [dual_mean_split hn hb, Pi.div_def] using (project_modes hn hb a h S hs ht i).div hd hD

theorem outside_gap {β h : ℝ} (hb : 0 < β) (S : Finset ℤ) {gap : ℝ} (hg : 0 < gap)
    (H : ∀ q : ℤ, q ∉ S → 1 ≤ (q-0).natAbs ∧ ((q-0).natAbs : ℝ)*gap ≤
      (((q : ℝ)-h/(2*Real.pi))^2 - ((0 : ℝ)-h/(2*Real.pi))^2)/(2*β)) :
    ∀ q ∉ S, villainMode β q h < villainMode β 0 h := by
  intro q hq
  obtain ⟨hl,hu⟩ := H q hq
  have hpos : 0 < ((q-0).natAbs : ℝ)*gap :=
    mul_pos (by exact_mod_cast (show 0 < (q-0).natAbs by omega)) hg
  unfold villainMode
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply Real.exp_lt_exp.mpr
  push_cast
  apply sub_pos.mp
  convert hpos.trans_le hu using 1
  ring

def projected (n : ℕ) (β a h : ℝ) (S : Finset ℤ) (i : ℕ) : ℂ :=
  (∑ q ∈ S, (modeSlope β h q)^i * (villainMode β q a : ℂ)^n) / ∑ q ∈ S, (villainMode β q a : ℂ)^n

theorem source_projection {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β) (a h : ℝ)
    (S : Finset ℤ) (hs : ∀ q ∈ S, villainMode β q h = villainMode β 0 h)
    (ht : ∀ q ∉ S, villainMode β q h < villainMode β 0 h)
    (hD : (∑ q ∈ S, (villainMode β q a : ℂ)^n) ≠ 0) :
    Tendsto (fun m => deriv (tiltedTotalSource n m β a h) 0) atTop (𝓝 (projected n β a h S 1)) ∧
    Tendsto (fun m => deriv (deriv (tiltedTotalSource n m β a h)) 0) atTop (𝓝 (projected n β a h S 2)) := by
  have hd (m : ℕ) (hm : 1 ≤ m) := density_dual (m := n+m-1) (by omega) hb (effective n m a h)
  have hp (m : ℕ) (hm : 1 ≤ m) : 1+(n+m-1) = n+m := by omega
  constructor
  · have H := normalized_projection hn hb a h S hs ht hD 1
    unfold projected
    simp only [pow_one]
    simp only [pow_one] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [tiltedTotalSource_eq hn hm hb]
    simpa only [hp m hm,effective] using (hd m hm).1.symm
  · have H := normalized_projection hn hb a h S hs ht hD 2
    have hC := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).comp
      (tendsto_add_const_left_nat n)).div_const (4*(Real.pi : ℂ)^2*(β : ℂ))
    have hl := hC.add H
    rw [zero_div, zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [tiltedTotalSource_eq hn hm hb]
    have h2 := (hd m hm).2
    simp only [hp m hm,effective] at h2
    rw [h2]
    change 1 / ((n+m : ℕ) : ℂ) / _ + _ = _
    congr 1
    ring

/-- In an open exterior branch, the total-density mean and raw second moment
approach the single surviving mode for every fixed interior angle. -/
theorem tilted_global_branch {n : ℕ} (hn : 1 ≤ n) {β h : ℝ} (hb : 0 < β)
    (hl : -Real.pi < h) (hh : h < Real.pi) (a : ℝ) :
    let M := Complex.I*(h : ℂ)/(4*(Real.pi : ℂ)^2*(β : ℂ))
    Tendsto (fun m => deriv (tiltedTotalSource n m β a h) 0) atTop (𝓝 M) ∧
    Tendsto (fun m => deriv (deriv (tiltedTotalSource n m β a h)) 0) atTop (𝓝 (M^2)) := by
  intro M
  have hgap := outside_gap hb {0}
    (div_pos (sub_pos.mpr ((div_lt_one Real.pi_pos).mpr (abs_lt.mpr ⟨hl,hh⟩))) (by positivity))
    (mode_gap_of_mem_Ioo hb hl hh)
  have hne : (villainMode β 0 a : ℂ)^n ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (villainMode_pos hb 0 a).ne')
  have H := source_projection hn hb a h {0} (by simp) hgap (by simpa using hne)
  have he : modeSlope β h 0 = M := by
    unfold modeSlope M
    push_cast
    ring
  simpa only [projected,Finset.sum_singleton,mul_div_cancel_right₀ _ hne,pow_one,he] using H

/-- At an exterior crossing the surviving modes carry the interior weights
u and v. The raw total-density square is independent of those weights, while
the connected total-density square retains their contribution through the mean. -/
theorem tilted_global_crossing {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β) (a : ℝ) :
    let u := (villainMode β 0 a : ℂ)^n
    let v := (villainMode β 1 a : ℂ)^n
    let b := Complex.I / (4*(Real.pi : ℂ)*(β : ℂ))
    let M := b*(u-v)/(u+v)
    Tendsto (fun m => deriv (tiltedTotalSource n m β a Real.pi) 0) atTop (𝓝 M) ∧
    Tendsto (fun m => deriv (deriv (tiltedTotalSource n m β a Real.pi)) 0) atTop (𝓝 (b^2)) ∧
    Tendsto (fun m => deriv (deriv (tiltedTotalSource n m β a Real.pi)) 0 -
      (deriv (tiltedTotalSource n m β a Real.pi) 0)^2) atTop (𝓝 (b^2-M^2)) := by
  intro u v b M
  have half : Real.pi/(2*Real.pi) = 1/2 := by field_simp
  have tie : villainMode β 1 Real.pi = villainMode β 0 Real.pi := by
    unfold villainMode
    rw [half]
    norm_num
  have huv : u+v ≠ 0 := by
    dsimp only [u,v]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos (pow_pos (villainMode_pos hb _ _) _) (pow_pos (villainMode_pos hb _ _) _)).ne'
  have H := source_projection hn hb a Real.pi {0,1}
    (by intro q hq; simp only [Finset.mem_insert,Finset.mem_singleton] at hq; rcases hq with rfl|rfl; rfl; exact tie)
    (outside_gap hb {0,1} (by positivity) (mode_gap_at_pi hb))
    (by simpa only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),Finset.sum_singleton] using huv)
  have h0 : modeSlope β Real.pi 0 = b := by
    simp only [modeSlope,half,b]
    push_cast
    ring
  have h1 : modeSlope β Real.pi 1 = -b := by
    simp only [modeSlope,half,b]
    push_cast
    ring
  simp only [projected,Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),Finset.sum_singleton,h0,h1,pow_one,
    neg_sq] at H
  change Tendsto _ _ (𝓝 ((b*u + -b*v)/(u+v))) ∧ Tendsto _ _ (𝓝 ((b^2*u+b^2*v)/(u+v))) at H
  rw [show (b*u + -b*v)/(u+v) = M by unfold M; ring,
    ← mul_add, mul_div_cancel_right₀ _ huv] at H
  exact ⟨H.1,H.2,H.2.sub (H.1.pow 2)⟩

/-- Translating the two angles together transfers the branch and crossing formulas
to every exterior angle while preserving the offset of the interior angle. -/
theorem tilted_total_period (n m : ℕ) (β a h : ℝ) (k : ℤ) :
    tiltedTotalSource n m β (a+2*Real.pi*k) (h+2*Real.pi*k) = tiltedTotalSource n m β a h := by
  funext t
  unfold tiltedTotalSource
  rw [add_sub_add_right_eq_sub,partition_period]
  apply congrArg (· / ZWindowFull n m β h (localPhaseObs n (a-h)))
  apply tsum_congr
  intro q
  have heq : Complex.I * ((h + 2 * Real.pi * k : ℝ) : ℂ) * (q : ℂ) =
      Complex.I * (h : ℂ) * (q : ℂ) + ((k * q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [heq,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- Ratio of the two interior weights that survive at the exterior crossing.
It is one at a uniform angle and changes exponentially with the interior offset. -/
theorem tilted_crossing_odds (n : ℕ) {β : ℝ} (hb : 0 < β) (a : ℝ) :
    (villainMode β 1 a)^n / (villainMode β 0 a)^n =
      Real.exp ((n : ℝ)*(a-Real.pi)/(2*Real.pi*β)) := by
  rw [← div_pow]
  unfold villainMode
  rw [mul_div_mul_left _ _ (by positivity : 1/Real.sqrt (2*Real.pi*β) ≠ 0),
    ← Real.exp_sub, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero,hb.ne']
  ring

theorem size_times_geometric (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (fun m : ℕ => ((n+m : ℕ) : ℝ)*r^m) atTop (𝓝 0) := by
  have H := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (n : ℝ)).add
    (tendsto_self_mul_const_pow_of_lt_one hr hr')
  simpa only [Nat.cast_add,add_mul,mul_zero,zero_add] using H

theorem central_fast {n : ℕ} (hn : 1 ≤ n) {β h : ℝ} (hb : 0 < β)
    (hl : -Real.pi < h) (hh : h < Real.pi) (a : ℝ) (w : ℤ → ℂ) (hw : w 0 = 0)
    (hwSum : Summable (fun q => ‖w q‖ * (villainMode β q a)^n)) :
    Tendsto (fun m : ℕ => ((n+m : ℕ) : ℂ)*dualMean (n+m) β (effective n m a h) w)
      atTop (𝓝 0) := by
  let gap := (1-|h|/Real.pi)/(2*β)
  let R := Real.exp (-gap)
  let r (q : ℤ) := villainMode β q h / villainMode β 0 h
  have hgap : 0 < gap := div_pos (sub_pos.mpr ((div_lt_one Real.pi_pos).mpr (abs_lt.mpr ⟨hl,hh⟩))) (by positivity)
  have hR : R < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgap)
  have hr0 (q : ℤ) : 0 ≤ r q := div_nonneg (villainMode_pos hb q h).le (villainMode_pos hb 0 h).le
  have hr (q : ℤ) (hq : q ≠ 0) : r q ≤ R := by
    obtain ⟨hna,hu⟩ := mode_gap_of_mem_Ioo hb hl hh q (by simpa using hq)
    have hbnd := (le_mul_of_one_le_left hgap.le (show 1 ≤ ((q-0).natAbs : ℝ) by exact_mod_cast hna)).trans hu
    dsimp only [r,R,villainMode]
    rw [mul_div_mul_left _ _ (by positivity : 1 / Real.sqrt (2*Real.pi*β) ≠ 0), ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    convert neg_le_neg hbnd using 1
    push_cast
    ring
  have H : Tendsto (fun m : ℕ => ∑' q : ℤ, w q * ((villainMode β q a : ℂ)^n) *
      ((((n+m : ℕ) : ℝ)*(r q)^m : ℝ) : ℂ)) atTop (𝓝 0) := by
    have zeroSum : (∑' _q : ℤ, (0 : ℂ)) = 0 := tsum_zero
    rw [← zeroSum]
    refine tendsto_tsum_of_dominated_convergence hwSum ?_ ?_
    · intro q
      by_cases hq : q = 0
      · simp [hq,hw]
      · have ht := (Complex.continuous_ofReal.tendsto _).comp
          (size_times_geometric n (hr0 q) ((hr q hq).trans_lt hR))
        simpa only [Function.comp_apply,Complex.ofReal_zero,mul_zero] using
          ht.const_mul (w q * (villainMode β q a : ℂ)^n)
    · filter_upwards [(size_times_geometric n (Real.exp_pos _).le hR).eventually_lt_const
        (by norm_num : (0 : ℝ) < 1)] with m hm q
      by_cases hq : q = 0
      · simp [hq,hw]
      · have hc : ((n+m : ℕ) : ℝ)*(r q)^m ≤ 1 :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr0 q) (hr q hq) m) (Nat.cast_nonneg _)).trans hm.le
        simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (villainMode_pos hb q a).le,
          Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg (n+m)) (pow_nonneg (hr0 q) m))]
        exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (pow_nonneg (villainMode_pos hb q a).le n)) hc
  have ht := outside_gap hb {0} hgap (mode_gap_of_mem_Ioo hb hl hh)
  have hden := project_modes hn hb a h {0} (by simp) ht 0
  simp only [pow_zero,one_mul,Finset.sum_singleton] at hden
  have hz := pow_ne_zero n (Complex.ofReal_ne_zero.mpr (villainMode_pos hb 0 a).ne')
  have hlim := H.div hden hz
  rw [zero_div] at hlim
  refine hlim.congr fun m => ?_
  simp only [Pi.div_apply]
  rw [dual_mean_split hn hb, ← mul_div_assoc, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun q => by
    simp only [regionWeight,r,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
    ring

def slopeDifference (β a : ℝ) (q : ℤ) : ℂ := modeSlope β a q-modeSlope β a 0

theorem difference_summable {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β) (a : ℝ) (i : ℕ) :
    Summable (fun q : ℤ => ‖slopeDifference β a q ^ i‖ * (villainMode β q a)^n) := by
  have H := (((modeSlope_summable hb a i n hn).add
    ((summable_villainMode_pow hn hb a).mul_left (‖modeSlope β a 0‖^i))).mul_left ((2:ℝ)^(i-1)))
  apply H.of_nonneg_of_le (fun q => mul_nonneg (norm_nonneg _) (pow_nonneg (villainMode_pos hb q a).le _))
  intro q
  simp only [slopeDifference,norm_pow,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) i).trans
    (add_pow_le (norm_nonneg _) (norm_nonneg _) i)) (pow_nonneg (villainMode_pos hb q a).le _)

theorem center_moments {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hb : 0 < β) (a g : ℝ) :
    dualMean P β g (modeSlope β g) = dualMean P β g (slopeDifference β a) + modeSlope β g 0 ∧
    dualMean P β g (fun q => modeSlope β g q ^ 2) - (dualMean P β g (modeSlope β g))^2 =
    dualMean P β g (fun q => slopeDifference β a q ^ 2) - (dualMean P β g (slopeDifference β a))^2 := by
  let W (q : ℤ) := (villainMode β q g : ℂ)^P
  let z := (ZVillainPer P β g : ℂ)
  let b := modeSlope β g 0
  have hW : HasSum W z := by
    simpa only [W,z,ZVillainPer,Complex.ofReal_pow] using
      Complex.hasSum_ofReal.mpr (summable_villainMode_pow hP hb g).hasSum
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (ZVillainPer_pos hP hb g).ne'
  have hi (i : ℕ) : Summable (fun q => (modeSlope β g q)^i * W q) := by
    apply Summable.of_norm
    simpa only [W,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (villainMode_pos hb _ _).le]
      using modeSlope_summable hb g i P hP
  have h1 := (hi 1).hasSum
  have h2 := (hi 2).hasSum
  simp only [pow_one] at h1
  have hdiff (q : ℤ) : slopeDifference β a q = modeSlope β g q - b := by
    rw [slope_shift β a g q]; unfold slopeDifference b; ring
  have hfirst := (h1.sub (hW.mul_left b)).congr_fun (g := fun q => slopeDifference β a q * W q)
    (fun q => by rw [hdiff]; ring)
  have hsecond := ((h2.sub (h1.mul_left (2*b))).add (hW.mul_left (b^2))).congr_fun
    (g := fun q => (slopeDifference β a q)^2 * W q) (fun q => by rw [hdiff]; ring)
  unfold dualMean
  constructor
  · change (∑' q, modeSlope β g q * W q) / z = (∑' q, slopeDifference β a q * W q)/z + b
    rw [hfirst.tsum_eq]
    field_simp [hz]
    ring
  · change _ / z - (_ / z)^2 = (∑' q, slopeDifference β a q ^2 * W q) / z -
      ((∑' q, slopeDifference β a q * W q)/z)^2
    rw [hfirst.tsum_eq,hsecond.tsum_eq]
    change (∑' q, modeSlope β g q ^ 2 * W q) / z - ((∑' q, modeSlope β g q * W q)/z)^2 = _
    field_simp [hz]
    ring

/-- In the interior of a branch the global connected susceptibility per total
volume has the Gaussian value even when the interior angle differs from the exterior. -/
theorem tilted_global_connected_branch {n : ℕ} (hn : 1 ≤ n) {β h : ℝ} (hb : 0 < β)
    (hl : -Real.pi < h) (hh : h < Real.pi) (a : ℝ) :
    Tendsto (fun m => ((n+m : ℕ) : ℂ) * (deriv (deriv (tiltedTotalSource n m β a h)) 0 -
      (deriv (tiltedTotalSource n m β a h) 0)^2)) atTop (𝓝 (1/(4*(Real.pi : ℂ)^2*(β : ℂ)))) := by
  let w := slopeDifference β a
  let A (m : ℕ) := dualMean (n+m) β (effective n m a h) w
  let B (m : ℕ) := dualMean (n+m) β (effective n m a h) (fun q => w q ^ 2)
  let p (m : ℕ) := ((n+m : ℕ) : ℂ)
  let C := 1/(4*(Real.pi : ℂ)^2*(β : ℂ))
  have h0 (i : ℕ) (hi : i ≠ 0) : w 0 ^ i = 0 := by simp [w,slopeDifference,hi]
  have h1 : Tendsto (fun m => p m*A m) atTop (𝓝 0) := by
    simpa only [pow_one] using central_fast hn hb hl hh a (fun q => w q ^ 1)
      (h0 1 (by decide)) (difference_summable hn hb a 1)
  have h2 := central_fast hn hb hl hh a (fun q => w q ^ 2) (h0 2 (by decide)) (difference_summable hn hb a 2)
  have hp (m : ℕ) : p m ≠ 0 := by dsimp only [p]; exact_mod_cast (show n+m ≠ 0 by omega)
  have hz := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_const_left_nat n)
  have hA : Tendsto A atTop (𝓝 0) := by
    have H := h1.mul hz
    rw [mul_zero] at H
    exact H.congr fun m => by change p m*A m*(1/p m) = _; field_simp [hp m]
  have H := (h2.sub (h1.mul hA)).const_add C
  rw [mul_zero,sub_zero,add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hP : 1+(n+m-1) = n+m := by omega
  have hd := density_dual (m := n+m-1) (by omega) hb (effective n m a h)
  simp only [hP] at hd
  rw [tiltedTotalSource_eq hn hm hb]
  change C + (p m*B m - p m*A m*A m) = p m * (deriv (deriv (totalDensitySource (n+m-1) β (effective n m a h))) 0 -
    (deriv (totalDensitySource (n+m-1) β (effective n m a h)) 0)^2)
  rw [hd.1,hd.2,add_sub_assoc,(center_moments (by omega : 1 ≤ n+m) hb a _).2]
  change C + (p m*B m - p m*A m*A m) = p m*(1/(4*(Real.pi : ℂ)^2*(β : ℂ)*p m) + (B m-(A m)^2))
  dsimp only [C]
  field_simp [hp m]

/-- With zero exterior angle the interior tilt leaves a finite total mean
and the raw total susceptibility per volume has the same limit as the connected one. -/
theorem tilted_global_zero_exterior {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β) (a : ℝ) :
    Tendsto (fun m => ((n+m : ℕ) : ℂ)*deriv (tiltedTotalSource n m β a 0) 0) atTop
      (𝓝 (Complex.I*n*a/(4*(Real.pi : ℂ)^2*(β : ℂ)))) ∧
    Tendsto (fun m => ((n+m : ℕ) : ℂ)*deriv (deriv (tiltedTotalSource n m β a 0)) 0) atTop
      (𝓝 (1/(4*(Real.pi : ℂ)^2*(β : ℂ)))) := by
  have hl := neg_lt_zero.mpr Real.pi_pos
  have h0 := central_fast hn hb hl Real.pi_pos a (slopeDifference β a) (by simp [slopeDifference])
    (by simpa only [pow_one] using difference_summable hn hb a 1)
  let c := Complex.I*(n : ℂ)*(a : ℂ)/(4*(Real.pi : ℂ)^2*(β : ℂ))
  have hm : Tendsto (fun m => ((n+m : ℕ) : ℂ)*deriv (tiltedTotalSource n m β a 0) 0) atTop (𝓝 c) := by
    have H := h0.add_const c
    rw [zero_add] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hd := (density_dual (m := n+m-1) (by omega) hb (effective n m a 0)).1
    rw [show 1+(n+m-1)=n+m by omega] at hd
    rw [tiltedTotalSource_eq hn hm hb]
    change _ = _ * deriv (totalDensitySource (n+m-1) β (effective n m a 0)) 0
    rw [hd,(center_moments (by omega : 1 ≤ n+m) hb a _).1,mul_add]
    congr 1
    simp only [c,modeSlope,effective,sub_zero,zero_add,Int.cast_zero,zero_sub,Complex.ofReal_neg,
      Complex.ofReal_natCast,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    generalize hsize : ((n+m : ℕ) : ℂ) = P
    have hP : P ≠ 0 := by rw [← hsize]; exact_mod_cast (show n+m ≠ 0 by omega)
    field_simp [hP]
    ring
  have hmean := (tilted_global_branch hn hb hl Real.pi_pos a).1
  simp only [Complex.ofReal_zero,mul_zero,zero_div] at hmean
  have H := (tilted_global_connected_branch hn hb hl Real.pi_pos a).add (hm.mul hmean)
  rw [mul_zero,add_zero] at H
  exact ⟨hm,H.congr fun m => by ring⟩


end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.LatticeLocal
noncomputable section
open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

/-- Local characteristic function obtained by shifting the interior angle
while holding the exterior angle and the finite sector cutoff fixed. -/
def source (n m N : ℕ) (β a h s : ℝ) : ℂ :=
  ZWindowTrunc n m N β h (localPhaseObs n (a+s-h)) /
    ZWindowTrunc n m N β h (localPhaseObs n (a-h))

def weight (n m : ℕ) (β a h : ℝ) (q : ℤ) : ℂ :=
  ((gVillainPer (n+m) β q / gVillainPer (n+m) β 0 : ℝ) : ℂ) * Fixed.sectorWeight n m β q a h

def average (N : ℕ) (w f : ℤ → ℂ) : ℂ :=
  (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w q * f q) /
    (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w q)

theorem sum_weight {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (N : ℕ) {β : ℝ}
    (hb : 0 < β) (a h : ℝ) :
    (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), weight n m β a h q) =
      ZWindowTrunc n m N β h (localPhaseObs n (a-h)) / (gVillainPer (n+m) β 0 : ℂ) := by
  unfold ZWindowTrunc
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [weight, Fixed.sectorWeight, localPhaseObs, E_fixedQ_expObs hn hm hb,
    windowSectorInt_expObs hn hm hb, Complex.ofReal_div]
  ring

theorem source_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (N : ℕ) {β : ℝ}
    (hb : 0 < β) (a h s : ℝ) :
    source n m N β a h s = average N (weight n m β a h)
      (fun q => Fixed.characteristic n m β q a h s) := by
  have hg : (gVillainPer (n+m) β 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (gVillainPer_pos (by omega : 1 ≤ n+m) hb 0).ne'
  have hw (q : ℤ) : weight n m β a h q * Fixed.characteristic n m β q a h s =
      weight n m β (a+s) h q := by
    rw [weight, Fixed.characteristic, weight, mul_assoc,
      mul_div_cancel₀ _ (Fixed.sectorWeight_ne_zero hn hm hb q a h)]
  simp only [average, hw, sum_weight hn hm N hb, source, div_div_div_cancel_right₀ hg]

lemma average_limit {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {β : ℝ} (hb : 0 < β) (a h : ℝ)
    (hD : dirichletKernel N h ≠ 0) {f : ℕ → ℤ → ℂ} {L : ℂ}
    (hf : ∀ q, Tendsto (fun m => f m q) atTop (𝓝 L)) :
    Tendsto (fun m => average N (weight n m β a h) (f m)) atTop (𝓝 L) := by
  let g (q : ℤ) := Complex.exp (I * (h : ℂ) * q)
  let U := windowOpenExp n β 0 (localPhaseObs n (a-h))
  have hw (q : ℤ) : Tendsto (fun m => weight n m β a h q) atTop (𝓝 (g q * U)) := by
    have hv := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_gVillainPer_ratio_one hb q).comp (tendsto_add_const_left_nat n))
    have hq := (tendsto_E_fixedQ_expObs hn hb q (localPhaseCoupling n (a-h))).const_mul (g q)
    simpa only [weight, Fixed.sectorWeight, Complex.ofReal_one, one_mul, Function.comp_apply,
      localPhaseObs, g, U] using hv.mul hq
  have hden := tendsto_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun q _ => hw q
  have hnum := tendsto_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun q _ => (hw q).mul (hf q)
  simp only [← Finset.sum_mul] at hnum hden
  have hU : U ≠ 0 := by
    dsimp [U, localPhaseObs]
    rw [windowOpenExp_expObs _ hb]
    exact Complex.exp_ne_zero _
  have hz : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g q) * U ≠ 0 := mul_ne_zero hD hU
  have hl := hnum.div hden hz
  rw [mul_div_cancel_left₀ L hz] at hl
  exact hl.congr fun m => rfl

def slope (n m : ℕ) (β a h : ℝ) (q : ℤ) : ℂ :=
  I*n*Fixed.meanDensity n m β q a h

def curvature (n m : ℕ) (β : ℝ) : ℂ := -(n : ℂ)*Fixed.response n m β/2

theorem source_derivatives {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (N : ℕ)
    {β : ℝ} (hb : 0 < β) (a h : ℝ) :
    deriv (source n m N β a h) 0 = average N (weight n m β a h) (slope n m β a h) ∧
    deriv (deriv (source n m N β a h)) 0 = average N (weight n m β a h)
      (fun q => (slope n m β a h q)^2 + 2 * curvature n m β) := by
  let w := weight n m β a h
  let b := slope n m β a h
  let c := curvature n m β
  let E (q : ℤ) (s : ℝ) := Complex.exp (0 + b q * (s : ℂ) + c * (s : ℂ)^2)
  have he (q : ℤ) (s : ℝ) : HasDerivAt (E q) (E q s * (b q + 2*c*(s : ℂ))) s :=
    hasDerivAt_cexp_quad 0 (b q) c s
  have hfun (s : ℝ) : source n m N β a h s = average N w (fun q => E q s) := by
    simp only [source_eq hn hm N hb, Fixed.characteristic_eq hn hm hb]
    rfl
  have hfirst (s : ℝ) : HasDerivAt (source n m N β a h)
      (average N w (fun q => E q s * (b q + 2*c*(s : ℂ)))) s := by
    rw [funext hfun]
    exact (HasDerivAt.fun_sum fun q _ => (he q s).const_mul (w q)).div_const _
  constructor
  · simpa [E] using (hfirst 0).deriv
  · have hs : deriv (source n m N β a h) = _ := funext fun s => (hfirst s).deriv
    rw [hs]
    have hr : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have hd (q : ℤ) : HasDerivAt (fun s : ℝ => E q s * (b q + 2*c*(s : ℂ)))
        ((b q)^2 + 2*c) 0 := by
      have hlin := ((hr.const_mul (2*c)).const_add (b q))
      simpa [E, sq] using (he q 0).fun_mul hlin
    exact ((HasDerivAt.fun_sum fun q _ => (hd q).const_mul (w q)).div_const _).deriv

def v (β : ℝ) : ℂ := 1/(4*(Real.pi : ℂ)^2*β)

/-- For a nonempty interior region, positive Gaussian coupling and nonzero Dirichlet kernel,
differentiate the normalized source before taking the exterior limit. The connected
susceptibility per plaquette is minus the second logarithmic derivative at zero divided by n.
-/
theorem regular_local_moments {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {β : ℝ} (hb : 0 < β)
    (a h : ℝ) (hD : dirichletKernel N h ≠ 0) :
    Tendsto (fun m => deriv (source n m N β a h) 0 / (I*n)) atTop
      (𝓝 (I*(1/(4*(Real.pi : ℂ)^2*β))*(a-h : ℝ))) ∧
    Tendsto (fun m => ((deriv (source n m N β a h) 0)^2 -
      deriv (deriv (source n m N β a h)) 0) / (n : ℂ)) atTop
      (𝓝 (1/(4*(Real.pi : ℂ)^2*β))) := by
  let M : ℂ := I*v β*(a-h : ℝ)
  let L : ℂ := I*n*M
  have hs (q : ℤ) : Tendsto (fun m => slope n m β a h q) atTop (𝓝 L) :=
    (Fixed.mean_density_limit n hb q a h).const_mul (I*n)
  have hc : Tendsto (fun m => 2 * curvature n m β) atTop (𝓝 (2 * (-(n : ℂ)*v β/2))) :=
    (((Fixed.response_limit n hb).const_mul (-(n : ℂ))).div_const 2).const_mul 2
  have h1 := average_limit hn N hb a h hD hs
  have h2 := average_limit hn N hb a h hD (fun q => ((hs q).pow 2).add hc)
  have d1 : Tendsto (fun m => deriv (source n m N β a h) 0) atTop (𝓝 L) := by
    apply h1.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (source_derivatives hn hm N hb a h).1.symm
  have d2 : Tendsto (fun m => deriv (deriv (source n m N β a h)) 0) atTop
      (𝓝 (L^2 + 2 * (-(n : ℂ)*v β/2))) := by
    apply h2.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (source_derivatives hn hm N hb a h).2.symm
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  constructor
  · have H := d1.div_const (I*n)
    have heq : L/(I*n) = M := mul_div_cancel_left₀ M (mul_ne_zero I_ne_zero hnC)
    rw [heq] at H
    exact H
  · convert ((d1.pow 2).sub d2).div_const (n : ℂ) using 1
    congr 1
    dsimp only [v]
    field_simp [hnC]
    ring

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.LatticeLocal

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.LatticeLocalFull
noncomputable section
open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

def term (c u : ℝ) (P j : ℕ) (t : ℝ) (k : ℤ) : ℝ :=
  (k : ℝ)^j * Real.exp (-(P : ℝ)*(c*(k : ℝ)^2-u*k) + t*k)

def series (c u : ℝ) (P j : ℕ) (t : ℝ) := ∑' k : ℤ, term c u P j t k

/-- Polynomial source insertions, uniformly on a bounded interval of sources,
admit a summable Gaussian majorant at positive width. -/
theorem envelope {c : ℝ} (hc : 0 < c) (u R : ℝ) (j : ℕ) :
    ∃ b : ℤ → ℝ, Summable b ∧ ∀ t, |t| ≤ R → ∀ k, |term c u 1 j t k| ≤ b k := by
  let A := |u|+R+1
  let C := (j.factorial : ℝ)*Real.exp (A^2/(2*c))
  refine ⟨fun k => C*Real.exp (-(c/2)*(k : ℝ)^2),
    (summable_exp_neg_mul_int_sq (by positivity : 0 < c/2)).mul_left C, ?_⟩
  intro t ht k
  have hpow := (div_le_iff₀ (Nat.cast_pos.mpr j.factorial_pos : (0 : ℝ) < j.factorial)).mp
    (Real.pow_div_factorial_le_exp _ (abs_nonneg (k : ℝ)) j)
  have hlin (v : ℝ) : v*(k : ℝ) ≤ |v| * |(k : ℝ)| := by
    rw [← abs_mul]; exact le_abs_self _
  have htlin := (hlin t).trans (mul_le_mul_of_nonneg_right ht (abs_nonneg (k : ℝ)))
  have hs : A*|(k : ℝ)| ≤ c/2*(k : ℝ)^2 + A^2/(2*c) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2*c), ← sq_abs (k : ℝ)]
    nlinarith [sq_nonneg (c*|(k : ℝ)| - A)]
  rw [term, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans ?_
  dsimp only [C]
  rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  dsimp only [A] at hs
  push_cast
  nlinarith [hlin u]

theorem series_deriv {c : ℝ} (hc : 0 < c) (u : ℝ) {P : ℕ} (hP : 0 < P)
    (j : ℕ) (t : ℝ) : HasDerivAt (series c u P j) (series c u P (j+1) t) t := by
  let R := |t|+1
  have hcp : 0 < (P : ℝ)*c := by positivity
  have he (r : ℕ) (y : ℝ) (k : ℤ) :
      term c u P r y k = term ((P : ℝ)*c) ((P : ℝ)*u) 1 r y k := by
    unfold term
    congr 2
    push_cast
    ring
  obtain ⟨b,hb,hdom⟩ := envelope hcp ((P : ℝ)*u) R (j+1)
  obtain ⟨b0,hb0,hdom0⟩ := envelope hcp ((P : ℝ)*u) R j
  have ht : t ∈ Set.Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith : |t| < R)
  refine hasDerivAt_tsum_of_isPreconnected (g := fun k y => term c u P j y k)
    (g' := fun k y => term c u P (j+1) y k) (t := Set.Ioo (-R) R) (y₀ := t)
    hb isOpen_Ioo isPreconnected_Ioo ?_ ?_ ht ?_ ht
  · intro k y _
    have H := ((((hasDerivAt_id' y).mul_const (k : ℝ)).const_add
      (-(P : ℝ)*(c*(k : ℝ)^2-u*k))).exp).const_mul ((k : ℝ)^j)
    change HasDerivAt _ ((k : ℝ)^(j+1) * Real.exp _) _
    convert H using 1
    simp only [term, pow_succ]
    ring
  · intro k y hy
    rw [Real.norm_eq_abs, he]
    exact hdom y (abs_lt.mpr hy).le k
  · exact Summable.of_norm_bounded hb0 fun k => by
      rw [Real.norm_eq_abs, he]; exact hdom0 t (abs_lt.mpr ht).le k

def finite (s : Finset ℤ) (j : ℕ) (t : ℝ) :=
  ∑ k ∈ s, (k : ℝ)^j * Real.exp (t*k)

theorem series_limit {c : ℝ} (hc : 0 < c) (u : ℝ) (s : Finset ℤ)
    (hzero : ∀ k ∈ s, c*(k : ℝ)^2-u*k = 0)
    (hpos : ∀ k ∉ s, 0 < c*(k : ℝ)^2-u*k) (j : ℕ) (t : ℝ) :
    Tendsto (fun P => series c u P j t) atTop (𝓝 (finite s j t)) := by
  classical
  obtain ⟨b,hb,hdom⟩ := envelope hc u |t| j
  rw [finite, sum_eq_tsum_indicator]
  simp only [Set.indicator_apply, Finset.mem_coe]
  refine tendsto_tsum_of_dominated_convergence hb ?_ ?_
  · intro k
    by_cases hk : k ∈ s
    · simp [term,hk,hzero k hk]
    · simp only [hk, ↓reduceIte]
      have H := tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (hpos k hk))
      simpa only [term, Function.comp_apply, neg_mul, zero_mul, mul_zero] using
        (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atTop (t*k) H)).const_mul ((k : ℝ)^j)
  · filter_upwards [eventually_ge_atTop 1] with P hP k
    apply le_trans _ (hdom t le_rfl k)
    simp only [term, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Nat.cast_one, neg_one_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    have hk : 0 ≤ c*(k : ℝ)^2-u*k := by
      by_cases h : k ∈ s
      · exact (hzero k h).ge
      · exact (hpos k h).le
    have hp : (1 : ℝ) ≤ P := by exact_mod_cast hP
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) hk]

def width (β : ℝ) := 1/(2*β)
def shift (β h : ℝ) := h/(2*Real.pi*β)
def coupling (n : ℕ) (β : ℝ) := n/(2*Real.pi*β)
def quad (n : ℕ) (β : ℝ) := -(n : ℝ)/(8*Real.pi^2*β)
def lin (n : ℕ) (β h : ℝ) := -coupling n β*h/(2*Real.pi)

def pref (n : ℕ) (β h x : ℝ) := Real.exp (quad n β*x^2 + lin n β h*x)

theorem raw_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {β : ℝ} (hb : 0 < β)
    (h x : ℝ) :
    ZWindowFull n m β h (localPhaseObs n x) / ((villainMode β 0 h)^(n+m) : ℂ) =
      ((pref n β h x * series (width β) (shift β h) (n+m) 0 (coupling n β*x) : ℝ) : ℂ) := by
  have hp := Real.pi_ne_zero
  have hv := (villainMode_pos hb 0 h).ne'
  rw [localPhaseObs, ZWindowFull_expObs_eq_dual hn hm hb, ← tsum_div_const, series,
    Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have he : cSqSum (localPhaseCoupling n x) / (2 * (β : ℂ)) -
      I * (cSum (localPhaseCoupling n x) / (β : ℂ)) * (((k : ℝ) - h / (2 * Real.pi) : ℝ) : ℂ) =
      ((quad n β*x^2 + lin n β h*x + coupling n β*x*k : ℝ) : ℂ) := by
    rw [cSqSum_localPhase,cSum_localPhase]
    unfold lin quad coupling
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hp, Complex.ofReal_ne_zero.mpr hb.ne']
    ring_nf
    simp [I_sq]
    ring
  rw [he, ← Complex.ofReal_exp]
  push_cast
  have hdiv (k : ℤ) : villainMode β k h / villainMode β 0 h =
      Real.exp (-(width β*(k : ℝ)^2-shift β h*k)) := by
    unfold villainMode width shift
    rw [mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
    congr 1
    push_cast
    field_simp
    ring
  norm_cast
  rw [mul_div_right_comm, ← div_pow, hdiv, ← Real.exp_natCast_mul]
  simp only [term, pow_zero, one_mul, pref, ← Real.exp_add]
  congr 1
  ring

/-- Local source in the unrestricted lattice partition. -/
def source (n m : ℕ) (β a h s : ℝ) : ℂ :=
  ZWindowFull n m β h (localPhaseObs n (a+s-h)) /
    ZWindowFull n m β h (localPhaseObs n (a-h))

def profile (C D b d : ℝ) (S : ℝ → ℝ) (s : ℝ) :=
  Real.exp (C*(d+s)^2+D*(d+s)) * S (b*(d+s)) /
    (Real.exp (C*d^2+D*d)*S (b*d))

theorem source_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {β : ℝ} (hb : 0 < β)
    (a h s : ℝ) :
    source n m β a h s = ((profile (quad n β) (lin n β h) (coupling n β) (a-h)
      (series (width β) (shift β h) (n+m) 0) s : ℝ) : ℂ) := by
  have hpos : ((villainMode β 0 h)^(n+m) : ℂ) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (villainMode_pos hb 0 h).ne')
  rw [source, ← div_div_div_cancel_right₀ hpos, raw_eq hn hm hb, raw_eq hn hm hb,
    ← Complex.ofReal_div, show a+s-h = a-h+s by ring]
  rfl

theorem profile_jets (C D b d : ℝ) (S T U : ℝ → ℝ)
    (hS : ∀ t, HasDerivAt S (T t) t) (hT : ∀ t, HasDerivAt T (U t) t)
    (hZ : S (b*d) ≠ 0) :
    let m := b*T (b*d)/S (b*d)
    let v := b^2*U (b*d)/S (b*d)
    deriv (profile C D b d S) 0 = 2*C*d+D+m ∧
      (deriv (profile C D b d S) 0)^2 - deriv (deriv (profile C D b d S)) 0 =
        -2*C + m^2 - v := by
  intro M V
  let F (s : ℝ) := Real.exp (C*(d+s)^2+D*(d+s))
  let H (s : ℝ) := 2*C*(d+s)+D
  let base := F 0*S (b*d)
  have hd (s : ℝ) : HasDerivAt (fun t => d+t) 1 s := (hasDerivAt_id' s).const_add d
  have hf (s : ℝ) : HasDerivAt F (F s*H s) s := by
    have h := ((((hd s).pow 2).const_mul C).add ((hd s).const_mul D)).exp
    convert h using 1
    dsimp [F,H]
    ring
  have hh (s : ℝ) : HasDerivAt H (2*C) s := by
    simpa [H] using (((hd s).const_mul (2*C)).add_const D)
  have shiftD (s : ℝ) : HasDerivAt (fun t => b*(d+t)) b s := by simpa using (hd s).const_mul b
  have hs (s : ℝ) : HasDerivAt (fun t => S (b*(d+t))) (T (b*(d+s))*b) s :=
    (hS _).comp _ (shiftD s)
  have ht (s : ℝ) : HasDerivAt (fun t => T (b*(d+t))) (U (b*(d+s))*b) s :=
    (hT _).comp _ (shiftD s)
  have h1 (s : ℝ) : HasDerivAt (profile C D b d S)
      ((F s*H s*S (b*(d+s)) + F s*(T (b*(d+s))*b))/base) s := by
    unfold profile
    simpa only [F, base, add_zero] using ((hf s).fun_mul (hs s)).div_const base
  have h2 := (((((hf 0).fun_mul (hh 0)).fun_mul (hs 0)).fun_add
    ((hf 0).fun_mul ((ht 0).mul_const b))).div_const base).deriv
  rw [show deriv (profile C D b d S) = _ from funext fun s => (h1 s).deriv, h2]
  simp only [add_zero, F, H, base, M, V]
  generalize S (b*d) = z at hZ ⊢
  have hE := (Real.exp_pos (C*d^2+D*d)).ne'
  generalize Real.exp (C*d^2+D*d) = e at hE ⊢
  constructor <;> field_simp [hZ,hE]
  ring

/-- The phase characteristic is real. Its first derivative per plaquette
is `i` times the local mean density. -/
def phaseSlope (n m : ℕ) (β a h : ℝ) :=
  deriv (fun s => (source n m β a h s).re) 0 / n

/-- Connected local susceptibility, formed from the normalized finite-volume
characteristic function before taking any exterior limit. -/
def susceptibility (n m : ℕ) (β a h : ℝ) :=
  let F := fun s => (source n m β a h s).re
  ((deriv F 0)^2 - deriv (deriv F) 0) / n

theorem dominant {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β) (a h : ℝ)
    (s : Finset ℤ) (hz : ∀ k ∈ s, width β*(k : ℝ)^2 - shift β h*k = 0)
    (hp : ∀ k ∉ s, 0 < width β*(k : ℝ)^2 - shift β h*k)
    (hF : finite s 0 (coupling n β*(a-h)) ≠ 0) :
    let b := coupling n β
    let t := b*(a-h)
    let M := b*finite s 1 t/finite s 0 t
    let V := b^2*finite s 2 t/finite s 0 t
    Tendsto (fun m => phaseSlope n m β a h) atTop
        (𝓝 ((2*quad n β*(a-h)+lin n β h+M)/n)) ∧
      Tendsto (fun m => susceptibility n m β a h) atTop
        (𝓝 ((-2*quad n β+M^2-V)/n)) := by
  intro b t M V
  let S (m j : ℕ) := series (width β) (shift β h) (n+m) j
  have hw : 0 < width β := by unfold width; positivity
  have ht (j : ℕ) : Tendsto (fun m => S m j t) atTop (𝓝 (finite s j t)) :=
    (series_limit hw (shift β h) s hz hp j t).comp (tendsto_add_const_left_nat n)
  have hM := ((ht 1).const_mul b).div (ht 0) hF
  have hV := ((ht 2).const_mul (b^2)).div (ht 0) hF
  have hforms (m : ℕ) (hm : 1 ≤ m) (he : S m 0 t ≠ 0) :
      phaseSlope n m β a h = (2*quad n β*(a-h)+lin n β h+b*S m 1 t/S m 0 t)/n ∧
      susceptibility n m β a h =
        (-2*quad n β+(b*S m 1 t/S m 0 t)^2-b^2*S m 2 t/S m 0 t)/n := by
    have H := profile_jets (quad n β) (lin n β h) b (a-h) (S m 0) (S m 1) (S m 2)
      (series_deriv hw _ (by omega : 0 < n+m) 0) (series_deriv hw _ (by omega : 0 < n+m) 1) he
    unfold phaseSlope susceptibility
    simp only [source_eq hn hm hb, Complex.ofReal_re]
    exact ⟨congrArg (· / (n : ℝ)) H.1, congrArg (· / (n : ℝ)) H.2⟩
  constructor
  · apply ((hM.const_add (2*quad n β*(a-h)+lin n β h)).div_const (n : ℝ)).congr'
    filter_upwards [eventually_ge_atTop 1,(ht 0).eventually_ne hF] with m hm he
    exact (hforms m hm he).1.symm
  · apply ((((hM.pow 2).const_add (-2*quad n β)).sub hV).div_const (n : ℝ)).congr'
    filter_upwards [eventually_ge_atTop 1,(ht 0).eventually_ne hF] with m hm he
    exact (hforms m hm he).2.symm

lemma gap_form (β h : ℝ) (k : ℤ) :
    width β*(k : ℝ)^2-shift β h*k =
      (((k : ℝ)-h/(2*Real.pi))^2-((0 : ℤ)-h/(2*Real.pi))^2)/(2*β) := by
  unfold width shift
  push_cast
  ring

/-- In the interior of the principal branch, differentiating first gives
the mean density `i a/(4π²β)` and the connected susceptibility `1/(4π²β)`. -/
theorem central {n : ℕ} (hn : 1 ≤ n) {β h : ℝ} (hb : 0 < β)
    (hlo : -Real.pi < h) (hhi : h < Real.pi) (a : ℝ) :
    Tendsto (fun m => phaseSlope n m β a h) atTop (𝓝 (-a/(4*Real.pi^2*β))) ∧
    Tendsto (fun m => susceptibility n m β a h) atTop (𝓝 (1/(4*Real.pi^2*β))) := by
  have Hg : 0 < (1-|h| / Real.pi)/(2*β) :=
    div_pos (sub_pos.mpr ((div_lt_one Real.pi_pos).mpr (abs_lt.mpr ⟨hlo,hhi⟩))) (by positivity)
  have H := dominant hn hb a h {0} (by simp) (fun k hk => by
    rw [gap_form]
    obtain ⟨h1,h2⟩ := mode_gap_of_mem_Ioo hb hlo hhi k hk
    exact lt_of_lt_of_le (mul_pos (by exact_mod_cast (show 0 < (k-0).natAbs by omega)) Hg) h2)
    (by simp [finite])
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [finite] at H
  convert H using 3 <;> simp only [quad, lin, coupling] <;> field_simp [hnr, hb.ne', Real.pi_ne_zero] <;> ring

set_option maxHeartbeats 600000 in
/-- At the crossing, the exterior retains two modes. Writing `p` for the
normalized weight of mode one, finite-volume source differentiation retains
its mean `p` and variance `p(1-p)` in the exterior limit. -/
theorem crossing {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β) (a : ℝ) :
    let b := (n : ℝ)/(2*Real.pi*β)
    let e := Real.exp (b*(a-Real.pi))
    let p := e/(1+e)
    Tendsto (fun m => phaseSlope n m β a Real.pi) atTop
        (𝓝 (-a/(4*Real.pi^2*β) + b*p/n)) ∧
      Tendsto (fun m => susceptibility n m β a Real.pi) atTop
        (𝓝 (1/(4*Real.pi^2*β) - b^2*p*(1-p)/n)) := by
  intro b e p
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : width β = shift β Real.pi := by
    unfold width shift
    field_simp [hb.ne', Real.pi_ne_zero]
  have H := dominant hn hb a Real.pi {0,1} (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hc]) (fun k hk => by
      rw [gap_form]
      obtain ⟨h1,h2⟩ := mode_gap_at_pi hb k hk
      exact lt_of_lt_of_le (mul_pos (by exact_mod_cast (show 0 < (k-0).natAbs by omega))
        (by positivity)) h2) (by simp [finite]; positivity)
  have he : 0 < e := Real.exp_pos _
  simp [finite] at H
  change Tendsto _ _ (𝓝 ((2*quad n β*(a-Real.pi) + lin n β Real.pi + b*e/(1+e))/n)) ∧
    Tendsto _ _ (𝓝 ((-(2*quad n β)+(b*e/(1+e))^2-b^2*e/(1+e))/n)) at H
  convert H using 3 <;> dsimp only [p, b, quad, lin, coupling] <;>
    field_simp [hnr, hb.ne', Real.pi_ne_zero, (show 1+e ≠ 0 by positivity)] <;> ring

theorem source_period (n m : ℕ) (β a h : ℝ) (k : ℤ) :
    source n m β a (h+2*Real.pi*k) = source n m β (a-2*Real.pi*k) h := by
  funext s
  simp only [source, Lattice.partition_period]
  rw [show a+s-(h+2*Real.pi*k) = a-2*Real.pi*k+s-h by ring,
    show a-(h+2*Real.pi*k) = a-2*Real.pi*k-h by ring]

/-- Every translated nondegenerate exterior branch has the same connected
response. Its local mean contains the interior angle shifted by the branch index. -/
theorem branch {n : ℕ} (hn : 1 ≤ n) {β h : ℝ} (hb : 0 < β)
    (hlo : -Real.pi < h) (hhi : h < Real.pi) (a : ℝ) (k : ℤ) :
    Tendsto (fun m => phaseSlope n m β a (h+2*Real.pi*k)) atTop
        (𝓝 (-(a-2*Real.pi*k)/(4*Real.pi^2*β))) ∧
      Tendsto (fun m => susceptibility n m β a (h+2*Real.pi*k)) atTop
        (𝓝 (1/(4*Real.pi^2*β))) := by
  simpa only [phaseSlope, susceptibility, source_period] using central hn hb hlo hhi (a-2*Real.pi*k)

theorem translated_crossing {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β) (a : ℝ) (k : ℤ) :
    let a' := a-2*Real.pi*k
    let b := (n : ℝ)/(2*Real.pi*β)
    let e := Real.exp (b*(a'-Real.pi))
    let p := e/(1+e)
    Tendsto (fun m => phaseSlope n m β a (Real.pi+2*Real.pi*k)) atTop
        (𝓝 (-a'/(4*Real.pi^2*β) + b*p/n)) ∧
      Tendsto (fun m => susceptibility n m β a (Real.pi+2*Real.pi*k)) atTop
        (𝓝 (1/(4*Real.pi^2*β) - b^2*p*(1-p)/n)) := by
  simpa only [phaseSlope, susceptibility, source_period] using crossing hn hb (a-2*Real.pi*k)

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.LatticeLocalFull

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Source

noncomputable section

open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_165
open LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

/-- Charge variance per plaquette for an unconstrained Gaussian window. -/
def variance (β : ℝ) : ℝ := 1 / (4 * Real.pi ^ 2 * β)

/-- Real characteristic function of the charge in an open, phase-weighted window. -/
def gaussian (n : ℕ) (v d s : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * v * (d*s + s^2/2))

theorem open_characteristic (n : ℕ) {β : ℝ} (hb : 0 < β) (d s : ℝ) :
    windowOpenExp n β d (localPhaseObs n s) = (gaussian n (variance β) d s : ℂ) := by
  rw [localPhaseObs, windowOpenExp_expObs _ hb, cSum_localPhase, cSqSum_localPhase,
    gaussian, Complex.ofReal_exp]
  congr 1
  unfold variance
  push_cast
  ring_nf
  simp [I_sq]
  ring

/-- At a crossing or a cutoff root, the extra factor is the ratio of the
surviving sector coefficients evaluated with and without the window source. -/
def weighted (n : ℕ) (v : ℝ) (W : ℝ → ℝ) (d s : ℝ) : ℝ :=
  gaussian n v d s * (W (s+d) / W d)

theorem add_phase (n : ℕ) (s d : ℝ) :
    tilt (localPhaseCoupling n s) d = localPhaseCoupling n (s+d) := by
  funext j
  simp only [tilt, localPhaseCoupling, Complex.ofReal_add]
  ring

def crossScale (n : ℕ) (β : ℝ) : ℝ := n / (4 * Real.pi * β)

theorem tie_phase (n : ℕ) (β d : ℝ) :
    tieWeight β (localPhaseCoupling n d) = (Real.cosh (crossScale n β * d) : ℂ) := by
  rw [tieWeight, cSum_localPhase, Complex.ofReal_cosh, ← Complex.cos_mul_I]
  congr 1
  unfold crossScale
  push_cast
  ring

/-- On a translated crossing the exterior-limit characteristic function has
a hyperbolic factor. Its denominator is strictly positive. -/
theorem crossing_characteristic {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β)
    (k : ℤ) (a s : ℝ) :
    let h := Real.pi + 2 * Real.pi * k
    Tendsto (fun m => full n m β a h (localPhaseCoupling n s)) atTop
      (𝓝 ((weighted n (variance β) (fun u => Real.cosh (crossScale n β*u)) (a-h) s : ℝ) : ℂ)) := by
  intro h
  have H := full_crossing hn hb k a (localPhaseCoupling n s)
  change Tendsto _ _ (𝓝 (windowOpenExp n β (a-h) (localPhaseObs n s) * _)) at H
  rwa [open_characteristic _ hb, add_phase, tie_phase, tie_phase, ← Complex.ofReal_div,
    ← Complex.ofReal_mul] at H

def rootScale (n : ℕ) (β h : ℝ) : ℝ := n / (2 * Real.pi^2 * β) * Real.tan (h / 2)

theorem root_phase (n : ℕ) (β h d : ℝ) :
    rootWeight β h (localPhaseCoupling n d) = ((1 - rootScale n β h * d : ℝ) : ℂ) := by
  rw [rootWeight_phase]
  unfold rootScale
  congr 1
  ring

/-- The factor left by the first nonvanishing coefficient at a cutoff root is
affine in the source. The assumption is the nonvanishing of that coefficient. -/
theorem root_characteristic {n N k : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ 2*N) {β : ℝ} (hb : 0 < β) (a s : ℝ) :
    let h := 2 * Real.pi * k / (2 * (N : ℝ) + 1)
    let d := a-h
    1 - rootScale n β h * d ≠ 0 →
    Tendsto (fun m => trunc n m N β a h (localPhaseCoupling n s)) atTop
      (𝓝 ((weighted n (variance β) (fun u => 1-rootScale n β h*u) d s : ℝ) : ℂ)) := by
  intro h d hd
  have hz : rootWeight β h (localPhaseCoupling n d) ≠ 0 := by
    rw [root_phase]
    exact Complex.ofReal_ne_zero.mpr hd
  have H := (trunc_root hn hN hk₁ hk₂ hb a (localPhaseCoupling n s) hz).2
  change Tendsto _ _ (𝓝 (windowOpenExp n β d (localPhaseObs n s) * _)) at H
  rwa [open_characteristic _ hb, add_phase, root_phase, root_phase, ← Complex.ofReal_div,
    ← Complex.ofReal_mul] at H

/-- The factor of `i` in the mean is removed here. For a normalized characteristic
function its negative real source slope per plaquette is the imaginary part of
the mean density. -/
theorem weighted_slope (n : ℕ) (v d : ℝ) {W : ℝ → ℝ} {w : ℝ}
    (hW : HasDerivAt W w d) (hz : W d ≠ 0) :
    HasDerivAt (weighted n v W d) (-(n : ℝ)*v*d + w / W d) 0 := by
  have H := (((hasDerivAt_id (0 : ℝ)).const_mul d).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2)).const_mul (-(n : ℝ)*v)
  have G : HasDerivAt (gaussian n v d) (-(n : ℝ)*v*d) 0 := by
    unfold gaussian
    simpa using H.exp
  have WS : HasDerivAt (fun s => W (s+d)) w 0 := by
    have hW' : HasDerivAt W w (id (0 : ℝ) + d) := by simpa using hW
    simpa [Function.comp_def] using hW'.comp 0 ((hasDerivAt_id (0 : ℝ)).add_const d)
  unfold weighted
  simpa [gaussian, hz] using G.fun_mul (WS.div_const (W d))

/-- At a mode crossing set k = n/(4πβ). For n ≥ 1 the imaginary part of the mean density is
minus the slope at zero of the limiting normalized source, divided by n. Its derivative in the
angle difference is the connected response. -/
def crossingMean (n : ℕ) (v k d : ℝ) : ℝ :=
  v*d - k/(n : ℝ) * (Real.sinh (k*d) / Real.cosh (k*d))

theorem crossing_slope {n : ℕ} (hn : 1 ≤ n) (v k d : ℝ) :
    HasDerivAt (weighted n v (fun u => Real.cosh (k*u)) d)
      (-(n : ℝ) * crossingMean n v k d) 0 := by
  have hw := (Real.hasDerivAt_cosh (k*d)).comp d ((hasDerivAt_id d).const_mul k)
  have H := weighted_slope n v d hw (Real.cosh_pos _).ne'
  convert H using 1 <;> try rfl
  change -(n : ℝ) * (v*d - k/n * (Real.sinh (k*d)/Real.cosh (k*d))) =
    -(n : ℝ)*v*d + Real.sinh (k*d)*(k*1)/Real.cosh (k*d)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn', (Real.cosh_pos _).ne']
  ring

theorem crossing_response (n : ℕ) (v k d : ℝ) :
    HasDerivAt (crossingMean n v k) (v - k/(n : ℝ) * (k / Real.cosh (k*d)^2)) d := by
  have hk := (hasDerivAt_id d).const_mul k
  have hr := ((Real.hasDerivAt_sinh (k*d)).comp d hk).div
    ((Real.hasDerivAt_cosh (k*d)).comp d hk) (Real.cosh_pos _).ne'
  have H := ((hasDerivAt_id d).const_mul v).sub (hr.const_mul (k/(n : ℝ)))
  convert H using 1 <;> try rfl
  simp only [mul_one, Function.comp_apply]
  rw [show Real.cosh (k*d) * k * Real.cosh (k*d) - Real.sinh (k*d) * (Real.sinh (k*d) * k) =
    k * (Real.cosh (k*d)^2 - Real.sinh (k*d)^2) by ring, Real.cosh_sq_sub_sinh_sq, mul_one]

/-- At a cutoff root, the response from the affine coefficient depends on both
the exterior angle (through `t`) and the angle difference. -/
def rootMean (n : ℕ) (v t d : ℝ) : ℝ :=
  v*d + t / (n : ℝ) / (1-t*d)

theorem root_slope {n : ℕ} (hn : 1 ≤ n) (v t d : ℝ) (hz : 1-t*d ≠ 0) :
    HasDerivAt (weighted n v (fun u => 1-t*u) d) (-(n : ℝ)*rootMean n v t d) 0 := by
  have hw := ((hasDerivAt_id d).const_mul t).const_sub 1
  have H := weighted_slope n v d hw hz
  convert H using 1 <;> try rfl
  change -(n : ℝ) * (v*d + t/n/(1-t*d)) = -(n : ℝ)*v*d + -(t*1)/(1-t*d)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn', hz]
  ring

theorem root_response (n : ℕ) (v t d : ℝ) (hz : 1-t*d ≠ 0) :
    HasDerivAt (rootMean n v t) (v + (t/(n : ℝ)) * t / (1-t*d)^2) d := by
  have hw := ((hasDerivAt_id d).const_mul t).const_sub 1
  have H := ((hasDerivAt_id d).const_mul v).add ((hasDerivAt_const d (t/(n : ℝ))).div hw hz)
  convert H using 1 <;> try rfl
  simp

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Source

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.LatticeLocal

noncomputable section

open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165
open LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

lemma average_quad (N : ℕ) (w : ℤ → ℂ)
    (hw : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w q) ≠ 0) (b c e : ℂ) :
    average N w (fun q => b + (q : ℂ)*c + (q : ℂ)^2*e) =
      b + average N w (fun q => (q : ℂ))*c + average N w (fun q => (q : ℂ)^2)*e := by
  unfold average
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
  field_simp [hw]

def chargeDensityMoment (n m N : ℕ) (β a h : ℝ) (k : ℕ) : ℂ :=
  average N (weight n m β a h) (fun q => (q : ℂ)^k) / ((n+m : ℕ) : ℂ)^k

lemma finite_local_moments {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (N : ℕ)
    {β : ℝ} (hb : 0 < β) (a h : ℝ)
    (hz : ZWindowTrunc n m N β h (localPhaseObs n (a-h)) ≠ 0) :
    let χ := source n m N β a h
    let Q := chargeDensityMoment n m N β a h
    deriv χ 0 / (I*n) = Q 1 + I*Fixed.response n m β*(a-h : ℝ) ∧
      ((deriv χ 0)^2 - deriv (deriv χ) 0) / (n : ℂ) =
        Fixed.response n m β + n*(Q 2 - (Q 1)^2) := by
  intro χ Q
  let w := weight n m β a h
  let p : ℂ := ((n+m : ℕ) : ℂ)
  let r := Fixed.response n m β
  let b := I*(n : ℂ)*(I*r*(a-h : ℝ))
  let c := I*(n : ℂ)/p
  have hw : (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w q) ≠ 0 := by
    rw [show w = weight n m β a h from rfl, sum_weight hn hm N hb]
    exact div_ne_zero hz (by exact_mod_cast (gVillainPer_pos (by omega : 1 ≤ n+m) hb 0).ne')
  have hs (q : ℤ) : slope n m β a h q = b + (q : ℂ)*c := by
    dsimp [slope, Fixed.meanDensity, b, c, r, p]
    push_cast
    ring
  have h₁ : deriv χ 0 = b + average N w (fun q => (q : ℂ))*c := by
    rw [(source_derivatives hn hm N hb a h).1]
    simpa only [funext hs, mul_zero, add_zero] using average_quad N w hw b c 0
  have h₂ : deriv (deriv χ) 0 = (b^2 + 2*curvature n m β) +
      average N w (fun q => (q : ℂ))*(2*b*c) + average N w (fun q => (q : ℂ)^2)*c^2 := by
    rw [(source_derivatives hn hm N hb a h).2, ← average_quad N w hw]
    congr 1
    funext q
    rw [hs]
    ring
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [h₁, h₂]
  dsimp only [Q, chargeDensityMoment, b, c, r, w, curvature, pow_one]
  change _ / (I*n) = _ ∧ _ / (n : ℂ) = _
  constructor
  · field_simp [I_ne_zero, hn']
    ring
  · ring_nf
    simp only [I_sq]
    field_simp [hn']
    ring


lemma scaled_sector_average_root {n N j : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ 2*N) {β : ℝ} (hb : 0 < β) (a : ℝ) (f : ℤ → ℂ) :
    let h := 2*Real.pi*(j : ℝ)/(2*(N : ℝ)+1)
    let c := localPhaseCoupling n (a-h)
    let C := -(2*(Real.pi : ℂ)^2*(β : ℂ))*dirichletMom2 N h*rootWeight β h c
    rootWeight β h c ≠ 0 →
    Tendsto (fun m => average N (weight n m β a h) f / ((n+m : ℕ) : ℂ)) atTop
      (𝓝 ((∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        f q * Complex.exp (I*(h : ℂ)*q)) / C)) := by
  intro h c C hF
  let w (m : ℕ) := weight n m β a h
  let g (q : ℤ) := Complex.exp (I*(h : ℂ)*q)
  let U := windowOpenExp n β 0 (expObs c)
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hw (q : ℤ) : Tendsto (fun m => w m q) atTop (𝓝 (g q * U)) := by
    have hv := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_gVillainPer_ratio_one hb q).comp (tendsto_add_const_left_nat n))
    have hq := (tendsto_E_fixedQ_expObs hn hb q c).const_mul (g q)
    simpa only [w, weight, Fixed.sectorWeight, Complex.ofReal_one, one_mul, Function.comp_apply,
      localPhaseObs, g, U, c] using hv.mul hq
  have hnumer : Tendsto (fun m => ∑ q ∈ S, w m q * f q) atTop
      (𝓝 ((∑ q ∈ S, f q*g q)*U)) := by
    rw [Finset.sum_mul]
    apply tendsto_finsetSum S
    intro q _
    simpa only [show g q*U*f q = f q*g q*U by ring] using (hw q).mul_const (f q)
  have hden : Tendsto (fun m => ((n+m : ℕ) : ℂ)*(∑ q ∈ S, w m q)) atTop (𝓝 (U*C)) := by
    apply (scaled_den_root hn hN hj₁ hj₂ hb c).congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [show (∑ q ∈ S, w m q) = _ from sum_weight hn hm N hb a h]
    rfl
  have hL : 2*(Real.pi : ℂ)^2*(β : ℂ) ≠ 0 := by
    exact_mod_cast (show 2*Real.pi^2*β ≠ 0 by positivity)
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hL)
      (dirichlet_at_root hN hj₁ hj₂).2.1) hF
  have hU : U ≠ 0 := open_ne hb 0 c
  have H := hnumer.div hden (mul_ne_zero hU hC)
  rw [show ((∑ q ∈ S, f q*g q)*U)/(U*C) = (∑ q ∈ S, f q*g q)/C by
    field_simp [hU, hC]] at H
  exact H.congr fun m => by simp only [Pi.div_apply, average, div_div, mul_comm ((n+m : ℕ) : ℂ), S, w]

/-- At a fixed Dirichlet root with a nonzero leading coefficient, the
finite-volume first and connected second derivatives give the same exterior
limits as differentiating the limiting characteristic function. -/
theorem root_local_moments {n N j : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ 2*N) {β : ℝ} (hb : 0 < β) (a : ℝ) :
    let h := 2*Real.pi*(j : ℝ)/(2*(N : ℝ)+1)
    let d := a-h
    let t := Source.rootScale n β h
    let v := Source.variance β
    1-t*d ≠ 0 →
    Tendsto (fun m => deriv (source n m N β a h) 0 / (I*n)) atTop
      (𝓝 (I*(Source.rootMean n v t d : ℂ))) ∧
    Tendsto (fun m => ((deriv (source n m N β a h) 0)^2 -
        deriv (deriv (source n m N β a h)) 0)/(n : ℂ)) atTop
      (𝓝 ((v + (t/n)*t/(1-t*d)^2 : ℝ) : ℂ)) := by
  intro h d t v hz
  let c := localPhaseCoupling n d
  let C := -(2*(Real.pi : ℂ)^2*(β : ℂ))*dirichletMom2 N h*rootWeight β h c
  let e := t/(n : ℝ)/(1-t*d)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hL : 2*(Real.pi : ℂ)^2*(β : ℂ) ≠ 0 := by
    exact_mod_cast (show 2*Real.pi^2*β ≠ 0 by positivity)
  have hF : rootWeight β h c ≠ 0 := by
    rw [Source.root_phase]
    exact Complex.ofReal_ne_zero.mpr hz
  obtain ⟨_, hM, hrat⟩ := dirichlet_at_root hN hj₁ hj₂
  have hm₁ : dirichletMom1 N h = I*(Real.tan (h/2) : ℂ)*(-dirichletMom2 N h) :=
    (div_eq_iff (neg_ne_zero.mpr hM)).mp hrat
  have he : dirichletMom1 N h / C = I*(e : ℂ) := by
    let L : ℝ := 2*Real.pi^2*β
    let T := Real.tan (h/2)
    let F := 1-t*d
    have hL₀ : L ≠ 0 := by dsimp [L]; positivity
    have halg (u M K D : ℂ) (hM' : M ≠ 0) (hK : K ≠ 0) (hD : D ≠ 0) :
        (I*u*(-M))/(-K*M*D) = I*(u/K/D) := by
      field_simp [hM', hK, hD]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hreal : T/L/F = e := by
      change T/L/F = ((n : ℝ)/L*T)/n/F
      field_simp [hL₀, hnR, show F ≠ 0 from hz]
    have hLC : (L : ℂ) = 2*(Real.pi : ℂ)^2*β := by norm_cast
    rw [hm₁]
    change (I*(T : ℂ)*(-dirichletMom2 N h))/(_*_*_) = _
    rw [Source.root_phase, ← hLC]
    change _ / (-(L : ℂ)*dirichletMom2 N h*(F : ℂ)) = _
    rw [halg _ _ _ _ hM (Complex.ofReal_ne_zero.mpr hL₀) (Complex.ofReal_ne_zero.mpr hz)]
    rw [← Complex.ofReal_div, ← Complex.ofReal_div, hreal]
  have h₁ : Tendsto (fun m => chargeDensityMoment n m N β a h 1) atTop (𝓝 (I*(e : ℂ))) := by
    rw [← he]
    simpa only [chargeDensityMoment, pow_one, h, C, c, d, dirichletMom1] using
      scaled_sector_average_root hn hN hj₁ hj₂ hb a (fun q => (q : ℂ)) hF
  have h₂ : Tendsto (fun m => chargeDensityMoment n m N β a h 2) atTop (𝓝 0) := by
    have hs := scaled_sector_average_root hn hN hj₁ hj₂ hb a (fun q => (q : ℂ)^2) hF
    have hp := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_const_left_nat n)
    have H := hs.mul hp
    rw [mul_zero] at H
    exact H.congr fun m => by simp only [Function.comp_apply, chargeDensityMoment,
      mul_one_div, div_div, sq, h]
  have hR : Tendsto (fun m => Fixed.response n m β) atTop (𝓝 (v : ℂ)) := by
    simpa only [v, Source.variance, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat] using Fixed.response_limit n hb
  have hevent := trunc_phase_eventually_ne hn N hb h d
  constructor
  · have H := h₁.add ((hR.const_mul I).mul_const (d : ℂ))
    have hval : I*(e : ℂ) + I*(v : ℂ)*(d : ℂ) = I*(Source.rootMean n v t d : ℂ) := by
      dsimp [Source.rootMean, e]
      push_cast
      ring
    rw [hval] at H
    apply H.congr'
    filter_upwards [hevent, eventually_ge_atTop 1] with m hm hm1
    exact (finite_local_moments hn hm1 N hb a h hm).1.symm
  · have H := hR.add ((h₂.sub (h₁.pow 2)).const_mul (n : ℂ))
    have hval : (v : ℂ) + n*(0-(I*(e : ℂ))^2) = ((v + t/n*t/(1-t*d)^2 : ℝ) : ℂ) := by
      rw [mul_pow, I_sq]
      dsimp only [e]
      push_cast
      have hzc : 1-(t : ℂ)*(d : ℂ) ≠ 0 := by exact_mod_cast hz
      field_simp [hn', hzc]
      ring
    rw [hval] at H
    apply H.congr'
    filter_upwards [hevent, eventually_ge_atTop 1] with m hm hm1
    exact (finite_local_moments hn hm1 N hb a h hm).2.symm

/-- Exterior-limit moments at any real Dirichlet zero with a nonvanishing
first denominator coefficient, including integer-period translates. -/
theorem any_root_local_moments {n N : ℕ} (hn : 1 ≤ n) {β h : ℝ} (hb : 0 < β)
    (hD : dirichletKernel N h = 0) (a : ℝ)
    (hz : 1-Source.rootScale n β h*(a-h) ≠ 0) :
    let d := a-h
    let t := Source.rootScale n β h
    let v := Source.variance β
    Tendsto (fun m => deriv (source n m N β a h) 0 / (I*n)) atTop
      (𝓝 (I*(Source.rootMean n v t d : ℂ))) ∧
    Tendsto (fun m => ((deriv (source n m N β a h) 0)^2 -
        deriv (deriv (source n m N β a h)) 0)/(n : ℂ)) atTop
      (𝓝 ((v + (t/n)*t/(1-t*d)^2 : ℝ) : ℂ)) := by
  obtain ⟨k,j,hk₁,hk₂,hg⟩ := (dirichlet_zero_iff N h).mp hD
  let g := 2*Real.pi*(k : ℝ)/(2*(N : ℝ)+1)
  let b := a-2*Real.pi*j
  have hd : a-h = b-g := by dsimp [b,g]; rw [hg]; ring
  have ht : Source.rootScale n β h = Source.rootScale n β g := by
    change h = g + 2*Real.pi*j at hg
    rw [hg, Source.rootScale, Source.rootScale, show (g+2*Real.pi*j)/2 = g/2+j*Real.pi by ring,
      Real.tan_add_int_mul_pi]
  have hs (m : ℕ) : source n m N β a h = source n m N β b g := by
    funext s
    have hds : a+s-h = b+s-g := by linear_combination hd
    change h = g + 2*Real.pi*j at hg
    unfold source
    rw [hds, hd, hg, trunc_partition_period, trunc_partition_period]
  rw [ht, hd] at hz
  dsimp only
  simp_rw [hs, ht, hd]
  exact root_local_moments hn (by omega : 1 ≤ N) hk₁ hk₂ hb b hz

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.LatticeLocal

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.LatticeLocal

noncomputable section

open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165
open LeanHEP.Topics.StrongCP.Extensions.T001_185.Lattice

/-- Connected second moment of total charge per plaquette at fixed cutoff. -/
def globalConnectedTrunc (n m N : ℕ) (β a h : ℝ) : ℂ :=
  let w := weight n m β a h
  (average N w (fun q => (q : ℂ)^2) - (average N w (fun q => (q : ℂ)))^2) /
    ((n+m : ℕ) : ℂ)

lemma regular_average_exists {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {β h : ℝ}
    (hb : 0 < β) (hD : dirichletKernel N h ≠ 0) (a : ℝ) (f : ℤ → ℂ) :
    ∃ L, Tendsto (fun m => average N (weight n m β a h) f) atTop (𝓝 L) := by
  let g (q : ℤ) := Complex.exp (I * (h : ℂ) * q)
  let U := windowOpenExp n β 0 (localPhaseObs n (a-h))
  have hw (q : ℤ) : Tendsto (fun m => weight n m β a h q) atTop (𝓝 (g q * U)) := by
    have hv := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_gVillainPer_ratio_one hb q).comp (tendsto_add_const_left_nat n))
    have hq := (tendsto_E_fixedQ_expObs hn hb q (localPhaseCoupling n (a-h))).const_mul (g q)
    simpa only [weight, Fixed.sectorWeight, Complex.ofReal_one, one_mul, Function.comp_apply,
      localPhaseObs, g, U] using hv.mul hq
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hd := tendsto_finsetSum S fun q _ => hw q
  have ha := tendsto_finsetSum S fun q _ => (hw q).mul_const (f q)
  have hU : U ≠ 0 := open_ne hb 0 (localPhaseCoupling n (a-h))
  rw [← Finset.sum_mul] at hd
  exact ⟨_, ha.div hd (mul_ne_zero hD hU)⟩

/-- At a regular fixed cutoff the connected total-charge susceptibility per unit volume tends
to zero as the exterior grows. -/
theorem global_connected_trunc_regular {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {β h : ℝ}
    (hb : 0 < β) (hD : dirichletKernel N h ≠ 0) (a : ℝ) :
    Tendsto (fun m => globalConnectedTrunc n m N β a h) atTop (𝓝 0) := by
  obtain ⟨_, h₁⟩ := regular_average_exists hn N hb hD a (fun q => (q : ℂ))
  obtain ⟨_, h₂⟩ := regular_average_exists hn N hb hD a (fun q => (q : ℂ)^2)
  have hp := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_const_left_nat n)
  simpa only [globalConnectedTrunc, mul_one_div, mul_zero, Function.comp_apply] using
    (h₂.sub (h₁.pow 2)).mul hp

/-- At an untuned fixed cutoff root the connected global susceptibility
grows linearly in total volume. Its coefficient is the negative square of
the limiting total-charge density, which is purely imaginary. -/
theorem global_connected_trunc_root {n N : ℕ} (hn : 1 ≤ n) {β h : ℝ}
    (hb : 0 < β) (hD : dirichletKernel N h = 0) (a : ℝ)
    (hz : 1 - Source.rootScale n β h * (a-h) ≠ 0) :
    let t := Source.rootScale n β h
    let d := a-h
    let μ : ℂ := I*((t/n/(1-t*d) : ℝ) : ℂ)
    μ ≠ 0 ∧ Tendsto (fun m => chargeDensityMoment n m N β a h 1) atTop (𝓝 μ) ∧
      Tendsto (fun m => globalConnectedTrunc n m N β a h / ((n+m : ℕ) : ℂ))
        atTop (𝓝 (-μ^2)) := by
  intro t d μ
  have hphase : PhaseFactorizedSectorModel.phaseWindowSum h N = 0 := by
    simpa only [PhaseFactorizedSectorModel.phaseWindowSum, PhaseFactorizedSectorModel.sectorWindow,
      dirichletKernel, mul_right_comm I] using hD
  have htan : (Real.tan (h / 2) : ℂ) ≠ 0 := by
    intro ht
    exact OddRootOfUnityClassification.one_sub_two_I_tan_ne_one hphase (by simp [ht])
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ht : t ≠ 0 := mul_ne_zero (div_ne_zero hnR (by positivity)) (Complex.ofReal_ne_zero.mp htan)
  refine ⟨mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (div_ne_zero ht hnR) hz)), ?_⟩
  let v := Source.variance β
  have hR : Tendsto (fun m => Fixed.response n m β) atTop (𝓝 (v : ℂ)) := by
    simpa only [v, Source.variance, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat] using Fixed.response_limit n hb
  obtain ⟨h₁,h₂⟩ := any_root_local_moments hn hb hD a hz
  have he := trunc_phase_eventually_ne hn N hb h d
  constructor
  · have H := h₁.sub ((hR.const_mul I).mul_const (d : ℂ))
    have heq : I*(Source.rootMean n v t d : ℂ) - I*(v : ℂ)*(d : ℂ) = μ := by
      dsimp [Source.rootMean, μ]
      push_cast
      ring
    rw [heq] at H
    apply H.congr'
    filter_upwards [he, eventually_ge_atTop 1] with m hm hm1
    exact sub_eq_of_eq_add (finite_local_moments hn hm1 N hb a h hm).1
  · have H := (h₂.sub hR).div_const (n : ℂ)
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hnR
    have heq : (((v + t/n*t/(1-t*d)^2 : ℝ) : ℂ)-(v : ℂ))/(n : ℂ) = -μ^2 := by
      dsimp only [μ]
      rw [mul_pow, I_sq]
      push_cast
      have hzc : 1-(t : ℂ)*(d : ℂ) ≠ 0 := by exact_mod_cast hz
      field_simp [hzc, hnc]
      ring
    rw [heq] at H
    apply H.congr'
    filter_upwards [he, eventually_ge_atTop 1] with m hm hm1
    rw [(finite_local_moments hn hm1 N hb a h hm).2, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hnc]
    dsimp only [globalConnectedTrunc, chargeDensityMoment, pow_one]
    have hp : ((n+m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n+m ≠ 0 by omega)
    field_simp [hp]

/-- At a tuned root the exterior limit of the characteristic function fails
to exist at every nonzero real source, however small. -/
theorem tuned_source_no_limit {n N : ℕ} (hn : 1 ≤ n) {β h : ℝ} (hb : 0 < β)
    (hD : dirichletKernel N h = 0) (a : ℝ)
    (hz : rootWeight β h (localPhaseCoupling n (a-h)) = 0) {s : ℝ} (hs : s ≠ 0) :
    ¬ ∃ L, Tendsto (fun m => source n m N β a h s) atTop (𝓝 L) := by
  have hsource (m : ℕ) : source n m N β a h s = trunc n m N β a h (localPhaseCoupling n s) := by
    rw [source, trunc, Source.add_phase, show a+s-h = s+(a-h) by ring]
    rfl
  simp_rw [hsource]
  rw [tuned_any_root_iff hn hb hD a (localPhaseCoupling n s) hz, cSum_localPhase]
  exact mul_ne_zero (mul_ne_zero I_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)))
    (div_ne_zero (Complex.ofReal_ne_zero.mpr hs) (by exact_mod_cast (show 2*Real.pi ≠ 0 by positivity)))

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.LatticeLocal

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.RootSource

noncomputable section
open Filter Topology
open GasRoot GasSector

/-- Write t = 4κ tan(h/2) and d = a − h. The coefficient is affine in the
window volume and sinusoidal in the angle difference. -/
def factor (V t d : ℝ) : ℝ := 1 - V*t*Real.sin d

def characteristic (κ V t d s : ℝ) : ℝ :=
  Real.exp (2*κ*V*(Real.cos (d+s) - Real.cos d)) * (factor V t (d+s) / factor V t d)

theorem characteristic_limit (κ V a h s : ℝ) (N : ℕ)
    (hD : LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel.phaseWindowSum h N = 0)
    (hz : factor V (4*κ*Real.tan (h/2)) (a-h) ≠ 0) :
    Tendsto (fun B => window (κ*V) B (a+s) h N / window (κ*V) B a h N) atTop
      (𝓝 ((characteristic κ V (4*κ*Real.tan (h/2)) (a-h) s : ℝ) : ℂ)) := by
  have H (b : ℝ) : rootFactor (κ*V) b h = factor V (4*κ*Real.tan (h/2)) (b-h) := by
    unfold rootFactor factor
    ring
  have hlim := (root_window (κ*V) a h s N hD ((H a).symm ▸ hz)).2
  simpa only [H, characteristic, localGenerating, mul_assoc, Complex.ofReal_mul, Complex.ofReal_div,
    show a+s-h = a-h+s by ring] using hlim

/-- At a cutoff root, for positive region volume and nonzero `factor V t d`, the imaginary part
of the limiting mean density is minus the source slope divided by V. -/
def density (κ V t d : ℝ) : ℝ :=
  2*κ*Real.sin d + t*Real.cos d / factor V t d

theorem slope {κ V t d : ℝ} (hz : factor V t d ≠ 0) :
    HasDerivAt (characteristic κ V t d) (-V*density κ V t d) 0 := by
  have hi : HasDerivAt (fun s : ℝ => d+s) 1 0 := (hasDerivAt_id 0).const_add d
  have hc := (Real.hasDerivAt_cos (d+0)).comp 0 hi
  have hs := (Real.hasDerivAt_sin (d+0)).comp 0 hi
  have H := (((hc.sub_const (Real.cos d)).const_mul (2*κ*V)).exp).fun_mul
    ((((hs.const_mul (V*t)).const_sub 1).div_const (factor V t d)))
  convert H using 1 <;> try rfl
  simp only [Function.comp_apply, add_zero, sub_self, mul_zero, Real.exp_zero, one_mul, mul_one]
  change -V * density κ V t d =
    2*κ*V*(-Real.sin d) * (factor V t d / factor V t d) + -(V*t*Real.cos d) / factor V t d
  rw [div_self hz]
  unfold density
  ring

theorem response {κ V t d : ℝ} (hz : factor V t d ≠ 0) :
    HasDerivAt (density κ V t)
      (2*κ*Real.cos d - t*Real.sin d / factor V t d +
        V*(t*Real.cos d)^2 / (factor V t d)^2) d := by
  have hf := (((Real.hasDerivAt_sin d).const_mul (V*t)).const_sub 1)
  have H := ((Real.hasDerivAt_sin d).const_mul (2*κ)).add
    (((Real.hasDerivAt_cos d).const_mul t).div hf hz)
  convert H using 1 <;> try rfl
  change _ = 2*κ*Real.cos d +
    (t*(-Real.sin d)*factor V t d - (t*Real.cos d)*(-(V*t*Real.cos d))) / (factor V t d)^2
  field_simp [hz]
  ring

/-- The window-volume correction decays when the sine of the angle difference
and the exterior root scale are nonzero. -/
theorem growing_density (κ t d : ℝ) (hu : t*Real.sin d ≠ 0) :
    Tendsto (fun V => density κ V t d) atTop (𝓝 (2*κ*Real.sin d)) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have H := ((hi.const_mul (t*Real.cos d)).div
    (hi.sub_const (t*Real.sin d)) (by simpa using hu))
  have HH := H.const_add (2*κ*Real.sin d)
  simp only [mul_zero, zero_div, add_zero] at HH
  refine HH.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  change 2*κ*Real.sin d + (t*Real.cos d*V⁻¹)/(V⁻¹-t*Real.sin d) = _
  unfold density factor
  congr 1
  have hv : (1-V*t*Real.sin d)/V = V⁻¹-t*Real.sin d := by
    field_simp [hV.ne']
  rw [← hv, ← div_eq_mul_inv, div_div_div_cancel_right₀ hV.ne']

/-- In particular, even a uniform angle at a Dirichlet root can retain a
cutoff contribution to the local mean after the window grows. -/
theorem aligned_density (κ V t d : ℝ) (hd : Real.sin d = 0) :
    factor V t d = 1 ∧ density κ V t d = t*Real.cos d := by
  simp [factor, density, hd]

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.RootSource

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Source

noncomputable section

/-- A window source changes the window angle from d to d+s. -/
def translated (Z : ℝ → ℝ) (d s : ℝ) : ℝ := Z (d+s) / Z d

/-- For a Fourier source, minus the second derivative of the normalized
characteristic function gives the raw moment. Subtracting the squared mean
adds the square of the real first derivative. -/
def localConnected (V : ℝ) (χ : ℝ → ℝ) : ℝ :=
  (-(deriv (deriv χ) 0) + (deriv χ 0)^2)/V

/-- Differentiating the imaginary part of the mean density gives the connected
susceptibility. This identity concerns the partition function supplied as Z.
The hypotheses are pointwise at the angle where the response is evaluated. -/
theorem translated_response {Z : ℝ → ℝ} {d V : ℝ} (hV : 0 < V) (hz : Z d ≠ 0)
    (h₁ : DifferentiableAt ℝ Z d) (h₂ : DifferentiableAt ℝ (deriv Z) d) :
    HasDerivAt (fun t => -deriv (translated Z t) 0 / V)
      (localConnected V (translated Z d)) d := by
  have H (t : ℝ) : deriv (translated Z t) = fun s => deriv Z (t+s) / Z t := by
    funext s
    unfold translated
    rw [deriv_div_const, deriv_comp_const_add]
  have Hr := ((h₂.hasDerivAt.div h₁.hasDerivAt hz).neg).div_const V
  simp only [localConnected, H, deriv_div_const, deriv_comp_const_add, add_zero]
  convert Hr using 1
  change (-(deriv (deriv Z) d / Z d) + (deriv Z d / Z d)^2) / V =
    (-((deriv (deriv Z) d * Z d - deriv Z d * deriv Z d)/(Z d)^2)) / V
  field_simp [hz, hV.ne']
  ring

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Source

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.Source

noncomputable section

/-- Under a window phase the three Gaussian generating functions (single
mode, two modes or finite-cutoff root) all have this translated form. -/
theorem weighted_translated (n : ℕ) (v : ℝ) (W : ℝ → ℝ) (d : ℝ) :
    weighted n v W d =
      translated (fun y => Real.exp (-(n : ℝ)*v*y^2/2)*W y) d := by
  funext s
  unfold weighted gaussian translated
  rw [mul_div_mul_comm, ← Real.exp_sub, add_comm s d]
  congr 2
  ring

/-- For a crossing with a positive window volume, the derivative found in
`crossing_response` is the connected curvature of the two-mode characteristic
function, including when the two weights are equal. -/
theorem crossing_connected {n : ℕ} (hn : 1 ≤ n) (v k d : ℝ) :
    localConnected (n : ℝ) (weighted n v (fun y => Real.cosh (k*y)) d) =
      v - k/n * (k / Real.cosh (k*d)^2) := by
  let Z := fun y : ℝ => Real.exp (-(n : ℝ)*v*y^2/2)*Real.cosh (k*y)
  have he (t : ℝ) : weighted n v (fun y => Real.cosh (k*y)) t = translated Z t :=
    weighted_translated _ _ _ _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hz : Z d ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' (Real.cosh_pos _).ne'
  have HZ : ContDiff ℝ 2 Z := by dsimp [Z]; fun_prop
  have H₂ := HZ.deriv' (n := 1)
  have H := translated_response hn' hz (HZ.differentiable (by decide) d)
    (H₂.differentiable (by decide) d)
  have hm : (fun t => -deriv (translated Z t) 0 / (n : ℝ)) = crossingMean n v k := by
    funext t
    rw [← he, (crossing_slope hn v k t).deriv]
    field_simp [hn'.ne']
  rw [hm, ← he] at H
  exact H.unique (crossing_response n v k d)

/-- At a cutoff root the derivative is the connected curvature wherever the
first surviving partition coefficient is nonzero. -/
theorem root_connected {n : ℕ} (hn : 1 ≤ n) (v t d : ℝ) (hz : 1-t*d ≠ 0) :
    localConnected (n : ℝ) (weighted n v (fun y => 1-t*y) d) =
      v + t/n*t/(1-t*d)^2 := by
  let Z := fun y : ℝ => Real.exp (-(n : ℝ)*v*y^2/2)*(1-t*y)
  have he (u : ℝ) : weighted n v (fun y => 1-t*y) u = translated Z u :=
    weighted_translated _ _ _ _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have HZ : ContDiff ℝ 2 Z := by dsimp [Z]; fun_prop
  have H₂ := HZ.deriv' (n := 1)
  have H := translated_response (Z := Z) (d := d) hn' (mul_ne_zero (Real.exp_pos _).ne' hz : Z d ≠ 0)
    (HZ.differentiable (by decide) d) (H₂.differentiable (by decide) d)
  have hc : Continuous (fun x : ℝ => 1-t*x) := by fun_prop
  have hm : (fun u => -deriv (translated Z u) 0 / (n : ℝ)) =ᶠ[nhds d] rootMean n v t := by
    filter_upwards [hc.continuousAt.eventually_ne hz] with u hu
    rw [← he, (root_slope hn v t u hu).deriv]
    field_simp [hn'.ne']
  rw [← he] at H
  exact (H.congr_of_eventuallyEq hm.symm).unique (root_response n v t d hz)

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.Source

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185

/-- On exterior branch k the Gaussian sum-first and regular volume-first
window laws agree for every charge source exactly at the branch centre. -/
theorem gaussian_orders_agree_iff {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hb : 0 < β)
    (a h : ℝ) (k : ℤ) :
    (∀ s : ℝ, Source.gaussian n (Source.variance β) (a - 2*Real.pi*k) s =
      Source.gaussian n (Source.variance β) (a-h) s) ↔ h = 2*Real.pi*k := by
  constructor
  · intro H
    have H1 := Real.exp_injective (H 1)
    have hv : Source.variance β ≠ 0 := by unfold Source.variance; positivity
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlin := mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hn') hv) H1
    linarith
  · rintro rfl s
    rfl

/-- For positive interior activity, the unrestricted gas characteristic function agrees at
every real source with the fixed-charge exterior limit precisely when the exterior angle is a
multiple of 2π. At a regular fixed cutoff the exterior limit has the same formula. -/
theorem gas_orders_agree_iff {A : ℝ} (hA : 0 < A) (B a h : ℝ) :
    (∀ s : ℝ, GasFull.characteristic A B a h s = GasSector.localGenerating A a h s) ↔
      ∃ k : ℤ, (k : ℝ)*(2*Real.pi) = h := by
  constructor
  · intro H
    have eq (s : ℝ) : Real.cos (a+s) - Real.cos a = Real.cos (a+s-h) - Real.cos (a-h) := by
      have hh := H s
      rw [GasFull.characteristic_eq, GasSector.localGenerating, Complex.ofReal_inj] at hh
      exact mul_left_cancel₀ (by positivity : 2*A ≠ 0) (Real.exp_injective hh)
    have ha := eq Real.pi
    have hc : Real.cos a = Real.cos (a-h) := by
      rw [show a+Real.pi-h = (a-h)+Real.pi by ring, Real.cos_add_pi, Real.cos_add_pi] at ha
      linarith
    have h0 := eq (-a)
    rw [add_neg_cancel, zero_sub, Real.cos_neg, Real.cos_zero, hc] at h0
    exact (Real.cos_eq_one_iff h).mp (by linarith)
  · rintro ⟨k, rfl⟩ s
    simp [GasFull.characteristic_eq, GasSector.localGenerating, Real.cos_sub_int_mul_two_pi]

end LeanHEP.Topics.StrongCP.Extensions.T001_185

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.GasRootMoments

noncomputable section
open Filter Topology LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open GasRoot GasSector GasQuartic T001_103

def basis (A t : ℝ) (n : ℕ) (j : ℤ) : ℂ :=
  (j : ℂ)^n * (phaseExp t ^ j * T001_103.kernel j A)

def fixedNumerator (A B a h : ℝ) (d : ℤ) (n : ℕ) : ℂ :=
  GasResponse.inserted (fun j => (j : ℂ)^n) A B a h d

def cutNumerator (A B a h : ℝ) (N n : ℕ) : ℂ :=
  GasResponse.cutInserted (fun j => (j : ℂ)^n) A B a h N

lemma sector_inserted_correction (A a h : ℝ) (d : ℤ) {n : ℕ} {u v w : ℂ}
    (h0 : HasSum (basis A (a-h) n) u) (h1 : HasSum (basis A (a-h) (n+1)) v)
    (h2 : HasSum (basis A (a-h) (n+2)) w) :
    Tendsto (fun B : ℝ => (B : ℂ) * (fixedNumerator A B a h d n / T001_103.kernel 0 B -
      phaseExp h ^ d * u)) atTop (𝓝 ((phaseExp h ^ d * ((d : ℂ)^2*u - 2*d*v + w))*(-1/4))) := by
  let F (j : ℤ) := (j : ℂ)^n * localTerm A a h d j
  have H0 : HasSum F (phaseExp h ^ d * u) := by
    refine (h0.mul_left (phaseExp h ^ d)).congr_fun fun j => ?_
    simp only [F, basis, localTerm_factor]
    ring
  have H : HasSum (fun j : ℤ => ((d-j : ℤ) : ℂ)^2 * F j)
      (phaseExp h ^ d * ((d : ℂ)^2*u - 2*d*v + w)) := by
    refine ((((h0.mul_left ((d : ℂ)^2)).sub (h1.mul_left (2*(d : ℂ)))).add h2).mul_left
      (phaseExp h ^ d)).congr_fun fun j => ?_
    simp only [F, basis, localTerm_factor, Int.cast_sub, pow_add, pow_one]
    ring
  have he {B : ℝ} (hB : 0 < B) : (B : ℂ) * (fixedNumerator A B a h d n /
      T001_103.kernel 0 B - phaseExp h ^ d * u) =
      ∑' j : ℤ, F j * ((B : ℂ) * (normalized (d-j) (2*B) - 1)) := by
    have hs : Summable (fun j => F j * normalized (d-j) (2*B)) :=
      H0.summable.norm.of_norm_bounded fun j => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_normalized_le _ (by positivity))
    have heq : fixedNumerator A B a h d n / T001_103.kernel 0 B =
        ∑' j : ℤ, F j * normalized (d-j) (2*B) := by
      rw [fixedNumerator, GasResponse.inserted, ← tsum_div_const]
      simp only [F, T001_103.kernel, normalized, Complex.ofReal_div, mul_div_assoc]
    rw [heq, ← H0.tsum_eq, ← hs.tsum_sub H0.summable, ← tsum_mul_left]
    exact tsum_congr fun j => by ring
  have HH := H.mul_right (-1/4 : ℂ)
  rw [← HH.tsum_eq]
  apply Filter.Tendsto.congr' (f₁ := fun B : ℝ => ∑' j : ℤ,
      F j * ((B : ℂ) * (normalized (d-j) (2*B) - 1)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    exact (he hB).symm
  refine tendsto_tsum_of_dominated_convergence H.summable.norm ?_ ?_
  · intro j
    convert (scaled_difference_limit (d-j)).const_mul (F j) using 1
    congr 1
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB j
    rw [norm_mul (F j), norm_mul (((d-j : ℤ) : ℂ)^2), norm_pow, Complex.norm_intCast,
      sq_abs, mul_comm (((d-j : ℤ) : ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (scaled_difference_bound (d-j) hB) (norm_nonneg _)

theorem cut_inserted_correction (A a h : ℝ) (N : ℕ) (hD : phaseWindowSum h N = 0)
    {n : ℕ} {u v w : ℂ} (h0 : HasSum (basis A (a-h) n) u)
    (h1 : HasSum (basis A (a-h) (n+1)) v) (h2 : HasSum (basis A (a-h) (n+2)) w) :
    Tendsto (fun B : ℝ => (B : ℂ) * (cutNumerator A B a h N n / T001_103.kernel 0 B))
      atTop (𝓝 ((moment2 h N*u - 2*moment1 h N*v)*(-1/4))) := by
  have hl := tendsto_finsetSum (sectorWindow N) fun d _ => sector_inserted_correction A a h d h0 h1 h2
  have hs : ∑ d ∈ sectorWindow N, phaseExp h ^ d = 0 := by rwa [← phaseWindowSum_eq_zpow]
  have he : ∑ d ∈ sectorWindow N, phaseExp h ^ d * ((d : ℂ)^2*u - 2*d*v + w) =
      moment2 h N*u - 2*moment1 h N*v := by
    rw [show moment2 h N*u - 2*moment1 h N*v =
      moment2 h N*u - 2*moment1 h N*v + (∑ d ∈ sectorWindow N, phaseExp h ^ d)*w by rw [hs]; ring]
    simp only [moment1, moment2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  simpa only [← Finset.sum_mul, he, ← Finset.mul_sum, Finset.sum_sub_distrib, hs,
    zero_mul, sub_zero, ← Finset.sum_div, cutNumerator, GasResponse.cutInserted, fixedNumerator] using hl

theorem root_moment_limit (A a h : ℝ) (N : ℕ) (hD : phaseWindowSum h N = 0)
    (hr : rootFactor A a h ≠ 0) {n : ℕ} {u v w : ℂ} (h0 : HasSum (basis A (a-h) n) u)
    (h1 : HasSum (basis A (a-h) (n+1)) v) (h2 : HasSum (basis A (a-h) (n+2)) w) :
    Tendsto (fun B => cutNumerator A B a h N n / window A B a h N) atTop
      (𝓝 ((u + 2*Complex.I*(Real.tan (h/2) : ℂ)*v) /
        ((partition A (a-h) : ℂ) * (rootFactor A a h : ℂ)))) := by
  have hM := moment2_ne_zero_of_phaseWindowSum_eq_zero hD
  have hz := mul_ne_zero (mul_ne_zero hM (by norm_num : (-1/4 : ℂ) ≠ 0))
    (mul_ne_zero (partition_ne A (a-h)) (Complex.ofReal_ne_zero.mpr hr))
  have hl := (cut_inserted_correction A a h N hD h0 h1 h2).div (root_scaled_limit A a h N hD) hz
  have hrel := (div_eq_iff hM).mp (moment1_div_moment2_eq_neg_I_tan hD)
  have he : (moment2 h N*u - 2*moment1 h N*v)*(-1/4) =
      (moment2 h N*(-1/4))*(u + 2*Complex.I*(Real.tan (h/2) : ℂ)*v) := by rw [hrel]; ring
  rw [he, mul_div_mul_left _ _ (mul_ne_zero hM (by norm_num : (-1/4 : ℂ) ≠ 0))] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  exact (mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hB.ne')).trans
    (div_div_div_cancel_right₀ (kernel_zero_ne B) _ _)

def rootFirst (A a h : ℝ) : ℂ :=
  (linearMoment A (a-h) + 2*Complex.I*(Real.tan (h/2) : ℂ)*quadraticMoment A (a-h)) /
    (rootFactor A a h : ℂ)

def rootSecond (A a h : ℝ) : ℂ :=
  (quadraticMoment A (a-h) + 2*Complex.I*(Real.tan (h/2) : ℂ)*third A (a-h)) /
    (rootFactor A a h : ℂ)

theorem first_limit (A a h : ℝ) (N : ℕ) (hD : phaseWindowSum h N = 0) (hr : rootFactor A a h ≠ 0) :
    Tendsto (fun B => cutNumerator A B a h N 1 / window A B a h N) atTop (𝓝 (rootFirst A a h)) := by
  have H0 : HasSum (basis A (a-h) 1) (linearMoment A (a-h)*(partition A (a-h) : ℂ)) := by
    exact (regroup_moment A (a-h) (fun j => (j : ℂ)) (full_first A (a-h))).congr_fun
      fun j => by simp only [basis, pow_one]
  have H1 := regroup_moment A (a-h) (fun j => (j : ℂ)^2) (full_second A (a-h))
  have H := root_moment_limit A a h N hD hr H0 H1 (tilted_third A (a-h))
  convert H using 2
  unfold rootFirst quadraticMoment
  field_simp [partition_ne A (a-h), Complex.ofReal_ne_zero.mpr hr]

theorem second_limit {A : ℝ} (hA : 0 < A) (a h : ℝ) (N : ℕ) (hD : phaseWindowSum h N = 0)
    (hr : rootFactor A a h ≠ 0) :
    Tendsto (fun B => cutNumerator A B a h N 2 / window A B a h N) atTop (𝓝 (rootSecond A a h)) := by
  have H0 : HasSum (basis A (a-h) 2) (quadraticMoment A (a-h)*(partition A (a-h) : ℂ)) :=
    regroup_moment A (a-h) (fun j => (j : ℂ)^2) (full_second A (a-h))
  have H := root_moment_limit A a h N hD hr H0 (tilted_third A (a-h)) (tilted_fourth hA (a-h))
  convert H using 2
  unfold rootSecond
  field_simp [partition_ne A (a-h), Complex.ofReal_ne_zero.mpr hr]

theorem connected_limit {A : ℝ} (hA : 0 < A) (a h : ℝ) (N : ℕ) (hD : phaseWindowSum h N = 0)
    (hr : rootFactor A a h ≠ 0) :
    Tendsto (fun B => cutNumerator A B a h N 2 / window A B a h N -
      (cutNumerator A B a h N 1 / window A B a h N)^2) atTop
      (𝓝 (rootSecond A a h - rootFirst A a h ^ 2)) :=
  (second_limit hA a h N hD hr).sub ((first_limit A a h N hD hr).pow 2)

lemma factor_identity (A a h : ℝ) :
    (rootFactor A a h : ℂ) = 1 + (2*Complex.I*(Real.tan (h/2) : ℂ))*linearMoment A (a-h) := by
  simp only [rootFactor, linearMoment, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  linear_combination -4*(A : ℂ)*(Real.sin (a-h) : ℂ)*(Real.tan (h/2) : ℂ)*Complex.I_sq

/-- For nonzero `rootFactor`, these algebraic combinations are the first two cumulants of the
limiting source. At a cutoff root the first is the limit of finite first moments. With positive
interior activity the second is the limit of the finite connected moments. -/
theorem cumulants (A a h : ℝ) (hr : rootFactor A a h ≠ 0) :
    let b := 2*Complex.I*(Real.tan (h/2) : ℂ)
    let F := (rootFactor A a h : ℂ)
    rootFirst A a h = linearMoment A (a-h) + b*cosineMoment A (a-h)/F ∧
      rootSecond A a h - rootFirst A a h ^ 2 = cosineMoment A (a-h) +
        b*linearMoment A (a-h)/F - (b*cosineMoment A (a-h))^2/F^2 := by
  dsimp only
  have alg (m l b F : ℂ) (hF : F ≠ 0) (he : F = 1+b*m) :
      (m + b*(l+m^2))/F = m + b*l/F ∧
      ((l+m^2) + b*(m^3+3*m*l+m))/F - ((m+b*(l+m^2))/F)^2 =
        l + b*m/F - (b*l)^2/F^2 := by
    constructor <;> field_simp [hF] <;> rw [he] <;> ring
  simp only [rootFirst, rootSecond, GasQuartic.second_eq, third]
  exact alg _ _ _ _ (Complex.ofReal_ne_zero.mpr hr) (factor_identity A a h)

theorem finite_density_eq_slope (κ a h : ℝ) {V : ℝ} (hV : 0 < V)
    (hr : rootFactor (κ*V) a h ≠ 0) :
    rootFirst (κ*V) a h / (V : ℂ) =
      (RootSource.density κ V (4*κ*Real.tan (h/2)) (a-h) : ℂ) * Complex.I := by
  have he : RootSource.factor V (4*κ*Real.tan (h/2)) (a-h) = rootFactor (κ*V) a h := by
    unfold RootSource.factor rootFactor
    ring
  rw [(cumulants _ _ _ hr).1, RootSource.density, he]
  simp only [cosineMoment, linearMoment, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr hr, Complex.ofReal_ne_zero.mpr hV.ne']
  ring

theorem finite_connected_eq_response (κ a h : ℝ) {V : ℝ} (hV : 0 < V)
    (hr : rootFactor (κ*V) a h ≠ 0) :
    (rootSecond (κ*V) a h - rootFirst (κ*V) a h ^ 2) / (V : ℂ) =
      ((deriv (RootSource.density κ V (4*κ*Real.tan (h/2))) (a-h) : ℝ) : ℂ) := by
  have he : RootSource.factor V (4*κ*Real.tan (h/2)) (a-h) = rootFactor (κ*V) a h := by
    unfold RootSource.factor rootFactor
    ring
  have hf : RootSource.factor V (4*κ*Real.tan (h/2)) (a-h) ≠ 0 := he ▸ hr
  rw [(cumulants _ _ _ hr).2, (RootSource.response hf).deriv, he]
  simp only [cosineMoment, linearMoment, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hr, Complex.ofReal_ne_zero.mpr hV.ne']
  ring_nf
  simp [Complex.I_sq]

/-- At tuning no neighborhood of zero admits a finite pointwise exterior-limit
generating function, including when the first derivative of the tuning factor vanishes. -/
theorem tuned_no_source_neighborhood {A : ℝ} (hA : 0 < A) (a h : ℝ) (N : ℕ)
    (hD : phaseWindowSum h N = 0) (hd : rootFactor A a h = 0) :
    ¬ (∀ᶠ s : ℝ in 𝓝 0, ∃ L : ℂ,
      Tendsto (fun B => window A B (a+s) h N / window A B a h N) atTop (𝓝 L)) := by
  intro hall
  have hden := GasSecond.tuned_defined_on_tail hA a h N hD hd (root_coefficient_ne hA hD hd)
  let c := 4*A*Real.tan (h/2)
  have he (s : ℝ) : 1 - c * Real.sin ((a-h)+s) = rootFactor A (a+s) h := by
    rw [show (a-h)+s = a+s-h by ring]
    unfold c rootFactor
    ring
  have hz : (fun s : ℝ => 1 - c*Real.sin ((a-h)+s)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hall] with s hs
    rw [he]
    by_contra hn
    obtain ⟨L,hL⟩ := hs
    exact tuned_root_obstruction A a h s N hD hd hn L ⟨hden,hL⟩
  have h1 : deriv (fun s : ℝ => 1 - c*Real.sin ((a-h)+s)) =
      fun s => -(c*Real.cos ((a-h)+s)) := by
    funext s
    simpa only [mul_one] using
      (((((hasDerivAt_id' s).const_add (a-h)).sin).const_mul c).const_sub 1).deriv
  have h2 : deriv (fun s : ℝ => -(c*Real.cos ((a-h)+s))) 0 = c*Real.sin (a-h) := by
    simpa [Pi.neg_def] using!
      (((((hasDerivAt_id' (0 : ℝ)).const_add (a-h)).cos).const_mul c).neg).deriv
  have hbad := hz.deriv.deriv_eq
  rw [h1,h2] at hbad
  simp at hbad
  have hone := he 0
  simp only [add_zero, hd] at hone
  rw [mul_eq_zero.mpr hbad] at hone
  norm_num at hone

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.GasRootMoments

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.GasGlobal
noncomputable section

open Filter Topology GasSector GasRoot
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification

/-- Coefficient of the term linear in exterior activity for a raw global moment per unit volume
at double cancellation. For positive κ and A it is nonzero if the corresponding finite Fourier
moment is nonzero. -/
def tunedSlope (k : ℕ) (κ A a h : ℝ) (N : ℕ) : ℂ :=
  4*(κ : ℂ)*(phaseMoment k h N * (T001_103.partition A (a-h) : ℂ)) /
    GasSecond.secondCoefficient A a h N

theorem tuned_perVolume {A : ℝ} (hA : 0 < A) (k : ℕ) (κ a h : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N = 0) (hd : rootFactor A a h = 0) :
    Tendsto (fun B : ℝ => perVolume k κ A B a h N / (B : ℂ)) atTop
      (𝓝 (tunedSlope k κ A a h N)) := by
  have hc := GasQuartic.root_coefficient_ne hA hN hd
  have hr := (total_scaled k A a h N).div (GasSecond.root_second_limit hA a h N hN hd) hc
  have H := ((fraction_limit A).mul hr).const_mul (4*(κ : ℂ))
  rw [one_mul, ← mul_div_assoc] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), GasSecond.tuned_defined_on_tail hA a h N hN hd hc]
    with B hB hW
  have hsum : (A : ℂ) + (B : ℂ) ≠ 0 := by exact_mod_cast (add_pos hA hB).ne'
  simp only [Pi.div_apply, perVolume]
  push_cast
  field_simp [kernel_zero_ne B, Complex.ofReal_ne_zero.mpr hB.ne', hW, hsum]
  ring

theorem tuned_moment_unbounded {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) (k : ℕ) (a h : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N = 0) (hd : rootFactor A a h = 0) (hk : phaseMoment k h N ≠ 0) :
    Tendsto (fun B : ℝ => ‖perVolume k κ A B a h N‖) atTop atTop := by
  have hpos : 0 < ‖tunedSlope k κ A a h N‖ := norm_pos_iff.mpr (div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hκ.ne'))
      (mul_ne_zero hk (partition_ne A _))) (GasQuartic.root_coefficient_ne hA hN hd))
  apply (tendsto_id.atTop_mul_pos hpos (tuned_perVolume hA k κ a h N hN hd).norm).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB.le]
  field_simp
  exact mul_comm _ _

/-- At a doubly cancelling cutoff and positive A and κ, the raw total-charge susceptibility
diverges in norm. -/
theorem tuned_global_raw {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) (a h : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N = 0) (hd : rootFactor A a h = 0) :
    Tendsto (fun B : ℝ => ‖perVolume 2 κ A B a h N‖) atTop atTop :=
  tuned_moment_unbounded hA hκ 2 a h N hN hd (moment2_ne_zero_of_phaseWindowSum_eq_zero hN)

/-- At double cancellation and positive interior activity, the connected susceptibility divided
by the cube of the exterior activity has the indicated limit. The coefficient is nonzero for
positive κ. -/
theorem tuned_connected_cubic {A : ℝ} (hA : 0 < A) (κ a h : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N = 0) (hd : rootFactor A a h = 0) :
    Tendsto (fun B : ℝ => connected κ A B a h N / (B : ℂ)^3) atTop
      (𝓝 (-(tunedSlope 1 κ A a h N)^2 / (κ : ℂ))) := by
  have inv : Tendsto (fun B : ℝ => (B : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have raw := (tuned_perVolume hA 2 κ a h N hN hd).mul (inv.pow 2)
  have hc := ((fraction_limit A).inv₀ one_ne_zero).div_const (κ : ℂ)
  have H := raw.sub (hc.mul ((tuned_perVolume hA 1 κ a h N hN hd).pow 2))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub,
    inv_one, one_div, ← neg_mul] at H
  rw [show -(κ : ℂ)⁻¹ * (tunedSlope 1 κ A a h N)^2 = -(tunedSlope 1 κ A a h N)^2 / (κ : ℂ)
    by ring] at H
  apply H.congr
  intro B
  unfold connected
  rw [inv_div]
  push_cast
  ring

theorem tuned_connected_coefficient_ne {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) (a h : ℝ) (N : ℕ)
    (hN : phaseWindowSum h N = 0) (hd : rootFactor A a h = 0) :
    -(tunedSlope 1 κ A a h N)^2 / (κ : ℂ) ≠ 0 := by
  have h1 : phaseMoment 1 h N ≠ 0 := by
    simpa only [phaseMoment, moment1, pow_one] using moment1_ne_zero_of_phaseWindowSum_eq_zero hN
  have hκ' := Complex.ofReal_ne_zero.mpr hκ.ne'
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) hκ') (mul_ne_zero h1 (partition_ne A _)))
    (GasQuartic.root_coefficient_ne hA hN hd)))) hκ'

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.GasGlobal

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185.RootSource
noncomputable section
open Filter Topology

/-- Generating function for a uniform source on the whole growing region. The effective angle d
is the interior angle in the unrestricted gas. After the exterior grows, d is the angle
difference in a fixed sector or at a regular cutoff. -/
def wholeWindow (κ V d s : ℝ) : ℝ :=
  Real.exp (2*κ*V*(Real.cos (d+s) - Real.cos d))

theorem wholeWindow_full (κ V B a h s : ℝ) :
    GasFull.characteristic (κ*V) B a h s = (wholeWindow κ V a s : ℂ) := by
  rw [GasFull.characteristic_eq, wholeWindow, ← mul_assoc]

theorem wholeWindow_regular (κ V a h s : ℝ) :
    GasSector.localGenerating (κ*V) a h s = (wholeWindow κ V (a-h) s : ℂ) := by
  unfold GasSector.localGenerating wholeWindow
  rw [← mul_assoc, show a+s-h = a-h+s by ring]

theorem wholeWindow_trichotomy {κ : ℝ} (hκ : 0 < κ) (d s : ℝ) :
    (Real.cos (d+s) < Real.cos d →
      Tendsto (fun V => wholeWindow κ V d s) atTop (𝓝 0)) ∧
    (Real.cos (d+s) = Real.cos d → ∀ V, wholeWindow κ V d s = 1) ∧
    (Real.cos d < Real.cos (d+s) → Tendsto (fun V => wholeWindow κ V d s) atTop atTop) := by
  let c := 2*κ*(Real.cos (d+s)-Real.cos d)
  have he : (fun V => wholeWindow κ V d s) = fun V => Real.exp (V*c) := by
    funext V
    unfold wholeWindow c
    congr 1
    ring
  refine ⟨fun h => ?_, fun h V => by simp [wholeWindow, h], fun h => ?_⟩
  · rw [he]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg
      (mul_neg_of_pos_of_neg (mul_pos two_pos hκ) (sub_neg.mpr h)))
  · rw [he]
    exact Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const
      (mul_pos (mul_pos two_pos hκ) (sub_pos.mpr h)))

/-- The factor left by the finite sector cutoff becomes nonzero for every
sufficiently large region. Its inverse is O(1/V) when the sine term survives. -/
theorem inverse_factor {t d : ℝ} (hu : t*Real.sin d ≠ 0) :
    (∀ᶠ V : ℝ in atTop, factor V t d ≠ 0) ∧
    Tendsto (fun V => V / factor V t d) atTop (𝓝 (-(t*Real.sin d)⁻¹)) := by
  have H := (tendsto_inv_atTop_zero (𝕜 := ℝ)).sub_const (t*Real.sin d)
  simp only [zero_sub] at H
  have hz := H.eventually_ne (neg_ne_zero.mpr hu)
  have he (V : ℝ) (hV : 0 < V) : factor V t d / V = V⁻¹ - t*Real.sin d := by
    unfold factor
    field_simp [hV.ne']
  constructor
  · filter_upwards [hz, eventually_gt_atTop (0 : ℝ)] with V h hV
    intro hf
    apply h
    rw [← he V hV, hf, zero_div]
  · have HG := H.inv₀ (neg_ne_zero.mpr hu)
    rw [inv_neg] at HG
    apply HG.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    rw [← he V hV, inv_div]

theorem growing_response {t d : ℝ} (κ : ℝ) (hu : t*Real.sin d ≠ 0) :
    Tendsto (fun V => deriv (density κ V t) d) atTop (𝓝 (2*κ*Real.cos d)) := by
  obtain ⟨hz, h⟩ := inverse_factor hu
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h1 := (h.mul hi).const_mul (t*Real.sin d)
  have h2 := ((h.pow 2).mul hi).const_mul ((t*Real.cos d)^2)
  have H := ((tendsto_const_nhds (x := 2*κ*Real.cos d)).sub h1).add h2
  simp only [mul_zero, sub_zero, add_zero] at H
  apply H.congr'
  filter_upwards [hz, eventually_gt_atTop (0 : ℝ)] with V hZ hV
  rw [(response (κ := κ) hZ).deriv]
  field_simp [hV.ne', hZ]

/-- When the sine of the angle difference vanishes, the derivative is affine in the region
volume, with slope `(t*cos d)^2`. This includes equal angles. -/
theorem aligned_response (κ V t d : ℝ) (hd : Real.sin d = 0) :
    deriv (density κ V t) d = 2*κ*Real.cos d + V*(t*Real.cos d)^2 := by
  have h := (aligned_density κ V t d hd).1
  simpa only [h, hd, mul_zero, zero_div, sub_zero, one_pow, div_one] using
    (response (κ := κ) (show factor V t d ≠ 0 by rw [h]; exact one_ne_zero)).deriv

end
end LeanHEP.Topics.StrongCP.Extensions.T001_185.RootSource

namespace LeanHEP.Topics.StrongCP.Extensions.T001_185

noncomputable section
open MeasureTheory

abbrev Spacetime := Fin 4 → ℝ

/-- Ai:2024cnp, reply_to_recents.tex L85–87. The input is the supplied
two-point function evaluated with its second insertion at the origin. -/
def localSusceptibility (Ω : Set Spacetime) (K : Spacetime → Spacetime → ℂ)
    (_h : IntegrableOn (fun x => K x 0) Ω) : ℂ :=
  (∫ x in Ω, K x 0) / ((16 : ℂ) * (Real.pi : ℂ)^2)^2

/-- Ai:2024cnp, reply_to_recents.tex L89–91. Normalize the iterated
two-point integral by the four-volume of the region. -/
def globalSusceptibility (Ω : Set Spacetime) (_hΩ : MeasurableSet Ω)
    (_hpos : 0 < volume Ω) (_hfin : volume Ω ≠ ⊤) (K : Spacetime → Spacetime → ℂ)
    (_hinner : ∀ x ∈ Ω, IntegrableOn (K x) Ω)
    (_houter : IntegrableOn (fun x => ∫ y in Ω, K x y) Ω) : ℂ :=
  (∫ x in Ω, ∫ y in Ω, K x y) /
    (((volume Ω).toReal : ℂ) * ((16 : ℂ) * (Real.pi : ℂ)^2)^2)

end

def localDefinition_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#DEF-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_185.localSusceptibility"
  kind := .definition
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 85
    lineEnd := 87
  }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def globalDefinition_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#DEF-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_185.globalSusceptibility"
  kind := .definition
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 89
    lineEnd := 91
  }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def orderComparison_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_185.GasFull.local_global_agree_iff"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 92
    lineEnd := 92
  }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def windowMoment_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_185.GasFull.raw_susceptibility_eq"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2136
    lineEnd := 2140
    latexLabel := some "eq:chi_omega_1"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-01", "Ai:2020ptm#ASSUMP-05"]
  validityLimits := ["Ai:2020ptm#LIMIT-01", "Ai:2020ptm#LIMIT-03", "Ai:2020ptm#LIMIT-05"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def windowResponse_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_185.GasFull.local_response"
  kind := .validityLimit
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_185
