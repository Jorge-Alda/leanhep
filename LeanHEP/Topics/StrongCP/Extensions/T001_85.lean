import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_78
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Local Gaussian transfer on the unit circle

Ai:2024cnp#DEF-02, #DEF-03, #CLAIM-03, reply_to_recents.tex 84–92.
Lift each link to a real displacement. Closing the circle requires integral
total displacement k. The auxiliary real field h couples to the displacement
as h*x/c. We compute its generating function by convolution, dropping only
positive factors independent of both source and winding. Moments below are
derivatives of this finite generating function. No four-dimensional limit.

Signed-By: @Jorge-Alda | model: gpt-6.3-astra | effort: medium
-/
namespace LeanHEP.Topics.StrongCP.LocalWalk
open MeasureTheory Filter Topology RotorPoisson LocalGlobal PeriodicWinding
open OddRootOfUnityClassification PhaseFactorizedSectorModel
noncomputable section

def link (c h x : ℝ) := Real.exp ((2*h*x-x^2)/(2*c))

def block (c n H Q x : ℝ) :=
  Real.exp ((Q - (x-H)^2/n)/(2*c))

theorem start (c h x : ℝ) : block c 1 h (h^2) x = link c h x := by
  unfold block link
  congr 1
  ring

theorem transfer {c n : ℝ} (hc : 0 < c) (hn : 0 < n) (H Q h x : ℝ) :
    (∫ y : ℝ, block c n H Q y * link c h (x-y)) =
    block c (n+1) (H+h) (Q+h^2) x * Real.sqrt (Real.pi / ((n+1)/(2*c*n))) := by
  let a := (n+1)/(2*c*n)
  let b := (H+n*(x-h))/(n+1)
  have he (y : ℝ) : block c n H Q y * link c h (x-y) =
      block c (n+1) (H+h) (Q+h^2) x * Real.exp (-a*(y-b)^2) := by
    unfold block link
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [a,b]
    field_simp
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z : ℝ => Real.exp (-a*z^2)) b,
    integral_gaussian]

theorem sector_weight {m : ℝ} (n t : ℝ) (k : ℤ) :
    (block (rotorContactSusceptibility m) n 0 0 k : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * t * k) =
    weight (2 * Real.pi * m / n) 0 t k := by
  unfold block rotorContactSusceptibility weight
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  congr 1
  simp only [sub_zero, zero_sub, add_zero, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- At fixed endpoints let A be any integrable half-path amplitude, with
lift index i. Reflection reverses the second path, so the loop winds i-j. -/
theorem reflection {ι : Type} [Fintype ι] (A : ι → ℂ) (k : ι → ℤ) (t : ℝ) :
    0 ≤ (∑ i, ∑ j, A i * star (A j) *
      Complex.exp (2 * Real.pi * Complex.I * t * ((k i : ℂ) - k j))).re := by
  let f := fun i => A i * Complex.exp (2 * Real.pi * Complex.I * t * k i)
  have he (i j : ι) : A i * star (A j) *
      Complex.exp (2 * Real.pi * Complex.I * t * ((k i : ℂ) - k j)) = f i * star (f j) := by
    rw [mul_sub, sub_eq_add_neg, Complex.exp_add]
    simp [f, ← Complex.exp_conj, map_ofNat]
    ring
  simp_rw [he, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
  simp
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

variable {L : ℕ}

/-- Two marked links. When they coincide, the sources add on one link. -/
def mg (c : ℝ) (k : ℤ) (x y : Fin L) (s t : ℝ) :=
  block c L (c*(s+t)) (c^2*(s^2+t^2+2*s*t*(if x=y then 1 else 0))) k /
    block c L 0 0 k

theorem mg_eq {c : ℝ} (hc : 0 < c) (k : ℤ) (x y : Fin L) (s t : ℝ) :
    mg c k x y s t = Real.exp ((k/(L:ℝ))*s + ((k:ℝ)/L)*t +
      (c-c/L)/2*s^2 + (c-c/L)/2*t^2 + ((if x=y then c else 0)-c/L)*s*t) := by
  have hn : (0:ℝ) < L := by exact_mod_cast Fin.pos x
  unfold mg block
  rw [← Real.exp_sub]
  congr 1
  split <;> field_simp <;> ring

def corr (c : ℝ) (k : ℤ) (x y : Fin L) :=
  deriv (fun t => deriv (fun s => mg c k x y s t) 0) 0

theorem moments {c : ℝ} (hc : 0 < c) (k : ℤ) (x y : Fin L) :
    deriv (fun s => mg c k x y s 0) 0 = avg (charge c k x) ∧
    corr c k x y = pair c k x y := by
  let a := (k:ℝ)/L
  let b := (c-c/L)/2
  let d := (if x=y then c else 0)-c/L
  have h (t : ℝ) : deriv (fun s => mg c k x y s t) 0 =
      Real.exp (a*t+b*t^2)*(a+d*t) := by
    simp_rw [mg_eq hc]
    have H := (((((hasDerivAt_id' (0:ℝ)).const_mul a).add_const (a*t)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul b) |>.add_const (b*t^2)).add
      (((hasDerivAt_id' (0:ℝ)).const_mul d).mul_const t)).exp
    refine H.deriv.trans ?_
    simp
  constructor
  · rw [h, mean]; simp [a]
  unfold corr
  simp_rw [h]
  have H := ((((hasDerivAt_id' (0:ℝ)).const_mul a).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul b)).exp).mul
      (((hasDerivAt_id' (0:ℝ)).const_mul d).const_add a)
  refine H.deriv.trans ?_
  simp only [pair_eq hc.le, dist_zero]
  simp [a,d]
  ring

theorem exact_rule {c : ℝ} (hc : 0 < c) (k : ℤ) (hL : 0 < L) :
    ∑ x : Fin L, ∑ y, corr c k x y = (k:ℝ)^2 := by
  simp_rw [fun x y : Fin L => (moments hc k x y).2]
  exact sum_rule c k hL

theorem finite {m c : ℝ} (hc : 0 < c) (x y : Fin L) (t : ℝ) (N : ℕ)
    (hz : FixedCutoff.Z N 0 m 0 t L ≠ 0) :
    let w := weight (2 * Real.pi * m / L) 0 t
    let K := sectorWindow N
    (∑ k ∈ K, w k * (corr c k x y : ℂ)) / (∑ k ∈ K, w k) -
      ((∑ k ∈ K, w k * ((deriv (fun s => mg c k x y s 0) 0 : ℝ) : ℂ)) /
        (∑ k ∈ K, w k)) ^ 2 = kernel c (glob m t N L) x y := by
  intro w K
  simp_rw [fun k => (moments hc k x y).1, fun k => (moments hc k x y).2]
  exact finite_kernel hc.le x y m t N hz

/-- B=c follows here from the curvature of the same Gaussian as the
sector weight. This identification depends on the transfer law. -/
theorem orders {m c : ℝ} (hm : 0 < m) (t : ℝ) {W : ℕ} (hW : 0 < W) :
    ((¬ Gapped.oddRoot t) → IteratedLimit (win c m t W) atTop atTop (c : ℂ) ∧
      IteratedLimit (glob m t) atTop atTop 0) ∧
    (Gapped.oddRoot t → (¬ ∃ z, IteratedLimit (win c m t W) atTop atTop z) ∧
      ¬ ∃ z, IteratedLimit (glob m t) atTop atTop z) ∧
    ((∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2) →
      IteratedLimit (fun L N => win c m t W N L) atTop atTop (c : ℂ) ∧
      IteratedLimit (fun L N => glob m t N L) atTop atTop (rotorContactSusceptibility m : ℂ)) ∧
    (∀ r : ℤ, t = (r : ℝ) + 1 / 2 →
      IteratedLimit (fun L N => win c m t W N L) atTop atTop
        (c + (W : ℂ) * halfCoefficient m 0) ∧
      (∀ᶠ L : ℕ in atTop, Tendsto (fun N => glob m t N L) atTop (𝓝 (connected m L 0 t))) ∧
      Tendsto (fun L : ℕ => (connected m L 0 t).re) atTop atBot) := by
  refine ⟨volume_first c t W hm, volume_first_odd c hW hm, cutoff_first c t W hm, ?_⟩
  rintro r rfl
  exact (cutoff_first_half c W r hm).2

/-! On the cylinder ℝ² / ℤ(1,1) the local link is the product of two
independent copies. Pin the initial point. A return has lift (k,k).
Apply transfer in each coordinate, marking only the first. The unmarked
factor cancels in the conditional generating function but doubles the
precision of the winding. Reflection above applies to arbitrary finite
lift amplitudes at each common endpoint, hence also to their convergent
limits and positive endpoint integrals. It concerns the full loop law,
not a projector onto nonzero k or a sharp cutoff. -/

theorem cylinder {m : ℝ} (hm : 0 < m) (n t : ℝ) (k : ℤ) (x y : Fin L) (s u : ℝ) :
    let B := 2 * rotorContactSusceptibility m
    B ≠ rotorContactSusceptibility m ∧
    (∀ a b : ℝ, 0 < link B 0 a * link B 0 b) ∧
    ((block B n 0 0 k * block B n 0 0 k : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * t * k) =
        weight (2 * Real.pi * m / n) 0 t k ∧
    (block B L (B*(s+u)) (B^2*(s^2+u^2+2*s*u*(if x=y then 1 else 0))) k *
      block B L 0 0 k) / (block B L 0 0 k * block B L 0 0 k) = mg B k x y s u := by
  intro B
  have hc : 0 < rotorContactSusceptibility m := by unfold rotorContactSusceptibility; positivity
  refine ⟨by unfold B; linarith, fun a b => mul_pos (Real.exp_pos _) (Real.exp_pos _), ?_, ?_⟩
  · rw [← sector_weight (m := m) n t k]
    congr 2
    unfold B block
    rw [← Real.exp_add]
    congr 1
    ring
  · exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

theorem mismatch {m : ℝ} (hm : 0 < m) (W : ℕ) :
    let B := 2 * rotorContactSusceptibility m
    0 < B ∧ B ≠ rotorContactSusceptibility m ∧
    (∀ n : ℕ, 0 < n → ∀ k : ℤ, ∑ x : Fin n, ∑ y, corr B k x y = (k:ℝ)^2) ∧
    IteratedLimit (win B m 0 W) atTop atTop (B:ℂ) ∧
    IteratedLimit (glob m 0) atTop atTop 0 := by
  obtain ⟨h, e, _, hw⟩ := PeriodicWinding.mismatch hm W
  exact ⟨h, e, fun _ hn k => exact_rule h k hn, hw⟩

end
def provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.LocalWalk.orders"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "reply_to_recents.tex", lineStart := 84, lineEnd := 92 }
  assumptions := []
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gpt-6.3-astra", reasoningEffort := .medium }

end LeanHEP.Topics.StrongCP.LocalWalk
