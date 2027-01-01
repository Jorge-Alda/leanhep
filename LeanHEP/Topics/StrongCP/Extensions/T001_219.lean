import LeanHEP.Topics.StrongCP.Extensions.T001_192
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall

import LeanHEP.Common.Provenance

/-!
# The local clover response at strong coupling

On a four-dimensional hypercubic lattice of fixed spacing we use normalized Haar measure
on unit-quaternion links. The six Wilson plaquettes based at each site contribute
β times the sum of their scalar parts to the exponent. The imaginary part of each
four-leaf mean defines the oriented clover. Its pseudoscalar contraction is a continuous,
real local density. Both terms use a common radius-one stencil. For open cubes a term
is included when that entire stencil lies inside the box. Fixed-exterior cubes can use
arbitrary exterior links, and periodic cubes use wrapped link coordinates.

At small inverse coupling (strong coupling), the thermodynamic limit of the tilted
clover insertion is independent of these boundary data. Its real-angle derivative at
zero is i times the limit of finite connected correlations with the total open-box charge.
The positive radius below is a sufficient bound at fixed lattice spacing. The construction
does not take a continuum limit or identify a continuum QCD susceptibility.
The source comparison concerns the order of large-volume limits and integer-sector
classification in Ai:2022htq, CP_proceedings_arxiv.tex:L113 (CLAIM-01).
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_219
noncomputable section
open LeanHEP.Topics.StrongCP.Extensions.T001_192 Metric
open scoped Quaternion

/-- Four positively oriented links based at one site, in the unit-quaternion model. -/
abbrev Spin := Fin 4 → sphere (0 : ℍ) 1

/-- The digits 0, 1, 2 represent coordinate displacements −1, 0, 1. -/
abbrev Slot := Fin 4 → Fin 3

def offset (i : Slot) : CubeSite 4 := fun k => (i k).val - (1 : ℤ)

theorem hoff (i : Slot) : InCenteredCube 1 (offset i) := by
  intro k
  have h := (i k).isLt
  simp only [offset, Nat.cast_one]
  omega

def origin : Slot := fun _ => 1
def atAxis (μ : Fin 4) (m : Fin 3) : Slot := Function.update origin μ m
def atPair (μ : Fin 4) (m : Fin 3) (ν : Fin 4) (n : Fin 3) : Slot :=
  Function.update (atAxis μ m) ν n

def edge (s : Slot) (μ : Fin 4) (u : Slot → Spin) : sphere (0 : ℍ) 1 := u s μ

@[fun_prop] theorem continuous_edge (s : Slot) (μ : Fin 4) : Continuous (edge s μ) :=
  (continuous_apply μ).comp (continuous_apply s)

/-- For distinct axes μ and ν, the four leaves are based at the origin with the same orientation
in the μν plane.
The first leaf starts in direction +μ, and subsequent leaves start in +ν, −μ and −ν. -/
def leaf (μ ν : Fin 4) (k : Fin 4) (u : Slot → Spin) : sphere (0 : ℍ) 1 :=
  match k with
  | 0 => edge origin μ u * edge (atAxis μ 2) ν u *
      (edge (atAxis ν 2) μ u)⁻¹ * (edge origin ν u)⁻¹
  | 1 => edge origin ν u * (edge (atPair μ 0 ν 2) μ u)⁻¹ *
      (edge (atAxis μ 0) ν u)⁻¹ * edge (atAxis μ 0) μ u
  | 2 => (edge (atAxis μ 0) μ u)⁻¹ * (edge (atPair μ 0 ν 0) ν u)⁻¹ *
      edge (atPair μ 0 ν 0) μ u * edge (atAxis ν 0) ν u
  | 3 => (edge (atAxis ν 0) ν u)⁻¹ * edge (atAxis ν 0) μ u *
      edge (atPair μ 2 ν 0) ν u * (edge origin μ u)⁻¹

@[fun_prop] theorem continuous_leaf (μ ν : Fin 4) (k : Fin 4) : Continuous (leaf μ ν k) := by
  fin_cases k <;> unfold leaf <;> fun_prop

/-- Imaginary part of the mean of the four oriented plaquettes, the anti-Hermitian
clover in the quaternion representation. -/
def clover (μ ν : Fin 4) (u : Slot → Spin) : ℍ :=
  ((1 / 4 : ℝ) • ∑ k : Fin 4, (leaf μ ν k u : ℍ)).im

@[fun_prop] theorem continuous_clover (μ ν : Fin 4) : Continuous (clover μ ν) := by
  unfold clover
  have h : Continuous (fun u : Slot → Spin => ∑ k : Fin 4, (leaf μ ν k u : ℍ)) :=
    continuous_finsetSum _ fun k _ => continuous_subtypeVal.comp (continuous_leaf μ ν k)
  exact Quaternion.continuous_im.comp (h.const_smul (1 / 4 : ℝ))

def faceScalar (μ ν : Fin 4) (u : Slot → Spin) : ℝ := (leaf μ ν 0 u : ℍ).re
@[fun_prop] theorem continuous_faceScalar (μ ν : Fin 4) : Continuous (faceScalar μ ν) :=
  Quaternion.continuous_re.comp (continuous_subtypeVal.comp (continuous_leaf μ ν 0))

/-- Sum of the six forward plaquette scalar parts, each equal to half its matrix trace. -/
def wilson (u : Slot → Spin) : ℝ :=
  faceScalar 0 1 u + faceScalar 0 2 u + faceScalar 0 3 u +
  faceScalar 1 2 u + faceScalar 1 3 u + faceScalar 2 3 u

theorem continuous_wilson : Continuous wilson := by unfold wilson; fun_prop

def pairing (μ ν ρ σ : Fin 4) (u : Slot → Spin) : ℝ :=
  (clover μ ν u * clover ρ σ u).re

@[fun_prop] theorem continuous_pairing (μ ν ρ σ : Fin 4) : Continuous (pairing μ ν ρ σ) :=
  Quaternion.continuous_re.comp ((continuous_clover μ ν).mul (continuous_clover ρ σ))

/-- The contraction −ε Re Tr(FF)/(32π²) for anti-Hermitian clovers. Each signed
pairing occurs eight times, and the real matrix trace is twice the quaternion scalar part. -/
def charge (u : Slot → Spin) : ℝ :=
  -(1 / (2 * Real.pi ^ 2)) *
    (pairing 0 1 2 3 u - pairing 0 2 1 3 u + pairing 0 3 1 2 u)

theorem continuous_charge : Continuous charge := by unfold charge; fun_prop


/-- The imaginary unit in the unit-quaternion group. -/
def witnessLink : sphere (0 : ℍ) 1 :=
  ⟨⟨0, 1, 0, 0⟩, by
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, Quaternion.inner_self,
      Quaternion.normSq_def']
    norm_num⟩

def witnessMark (x : CubeSite 4) (μ : Fin 4) : ℤ :=
  if (μ = 1 ∧ x = Function.update (fun _ => 0) 0 1) ∨
    (μ = 3 ∧ x = Function.update (fun _ => 0) 2 1) then 1 else 0

/-- Only the link from e₀ in direction 1 and the link from e₂ in direction 3
carry the imaginary quaternion unit. -/
def witnessField (x : CubeSite 4) (μ : Fin 4) : sphere (0 : ℍ) 1 :=
  witnessLink ^ witnessMark x μ

def witnessLeafMark (μ ν k : Fin 4) : ℤ :=
  if k = 0 ∧ ((μ = 0 ∧ ν = 1) ∨ (μ = 2 ∧ ν = 3)) then 1 else 0

theorem leaf_witness (μ ν k : Fin 4) (h : μ < ν) :
    leaf μ ν k (fun s => witnessField (offset s)) = witnessLink ^ witnessLeafMark μ ν k := by
  fin_cases k <;> simp only [leaf, edge, witnessField, ← zpow_neg, ← zpow_add] <;>
    apply congrArg (fun z : ℤ => witnessLink ^ z) <;> revert μ ν <;> decide

/-- Value of the charge on the two-link configuration at the central stencil. -/
theorem charge_witnessField :
    charge (fun s => witnessField (offset s)) = 1 / (32 * Real.pi ^ 2) := by
  unfold charge pairing clover
  simp only [Fin.sum_univ_four]
  simp (disch := decide) only [leaf_witness, witnessLeafMark]
  norm_num [witnessLink, Quaternion.re_mul]
  ring

theorem charge_witnessField_ne_int (n : ℤ) :
    charge (fun s => witnessField (offset s)) ≠ (n : ℝ) := by
  rw [charge_witnessField]
  intro hn
  have hd : 1 < 32 * Real.pi ^ 2 := by
    nlinarith [Real.two_le_pi, sq_nonneg (Real.pi - 2)]
  have hpos : (0 : ℝ) < n := by rw [← hn]; positivity
  have hlt : (n : ℝ) < 1 := by rw [← hn]; exact (div_lt_one (by linarith)).2 hd
  have : 0 < n := by exact_mod_cast hpos
  have : n < 1 := by exact_mod_cast hlt
  omega

theorem scalar_le_norm (q : ℍ) : |q.re| ≤ ‖q‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs]
  have h := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def'] at h
  nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

theorem im_norm_le (q : ℍ) : ‖q.im‖ ≤ ‖q‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := Quaternion.normSq_eq_norm_mul_self q
  have hi := Quaternion.normSq_eq_norm_mul_self q.im
  simp only [Quaternion.normSq_def', Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im,
    Quaternion.imK_im] at h hi
  nlinarith [sq_nonneg q.re]

theorem norm_clover_le_one (μ ν : Fin 4) (u : Slot → Spin) : ‖clover μ ν u‖ ≤ 1 := by
  apply (im_norm_le _).trans
  rw [norm_smul]
  have h : ‖∑ k : Fin 4, (leaf μ ν k u : ℍ)‖ ≤ 4 := by
    calc
      _ ≤ ∑ k : Fin 4, ‖(leaf μ ν k u : ℍ)‖ := norm_sum_le _ _
      _ = 4 := by simp [mem_sphere_zero_iff_norm.mp (leaf μ ν _ u).property]
  norm_num [Real.norm_eq_abs]
  linarith

theorem abs_wilson_le_six (u : Slot → Spin) : |wilson u| ≤ 6 := by
  have h (μ ν : Fin 4) : -1 ≤ faceScalar μ ν u ∧ faceScalar μ ν u ≤ 1 :=
    abs_le.mp ((scalar_le_norm _).trans_eq (mem_sphere_zero_iff_norm.mp (leaf μ ν 0 u).property))
  rcases h 0 1 with ⟨a, b⟩
  rcases h 0 2 with ⟨d, e⟩
  rcases h 0 3 with ⟨f, g⟩
  rcases h 1 2 with ⟨j, k⟩
  rcases h 1 3 with ⟨l, m⟩
  rcases h 2 3 with ⟨n, p⟩
  unfold wilson
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_charge_le_one (u : Slot → Spin) : |charge u| ≤ 1 := by
  have h (μ ν ρ σ : Fin 4) : -1 ≤ pairing μ ν ρ σ u ∧ pairing μ ν ρ σ u ≤ 1 := by
    apply abs_le.mp
    apply (scalar_le_norm _).trans
    rw [norm_mul]
    simpa using mul_le_mul (norm_clover_le_one μ ν u) (norm_clover_le_one ρ σ u)
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  rcases h 0 1 2 3 with ⟨a, b⟩
  rcases h 0 2 1 3 with ⟨d, e⟩
  rcases h 0 3 1 2 with ⟨f, g⟩
  have hp : |pairing 0 1 2 3 u - pairing 0 2 1 3 u + pairing 0 3 1 2 u| ≤ 3 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  unfold charge
  rw [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ 1 / (2 * Real.pi ^ 2) by positivity)]
  apply (mul_le_mul_of_nonneg_left hp (by positivity)).trans
  calc
    _ = 3 / (2 * Real.pi ^ 2) := by ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [Real.two_le_pi, sq_nonneg (Real.pi - 2)])


open LeanHEP.Topics.StrongCP.Extensions.T001_192
open MeasureTheory MeasureTheory.Measure Filter Topology
open scoped Quaternion

local instance : MeasurableSpace (Metric.sphere (0 : Quaternion ℝ) 1) := borel _
local instance : BorelSpace (Metric.sphere (0 : Quaternion ℝ) 1) := ⟨rfl⟩

/-- Normalized Haar measure on the unit quaternions, the compact group SU(2). -/
def suHaar : Measure (Metric.sphere (0 : Quaternion ℝ) 1) := haarMeasure ⊤
  deriving IsHaarMeasure

instance : IsProbabilityMeasure suHaar := ⟨haarMeasure_self⟩

/-- The Wilson action with its field-independent constant suppressed. True labels mark the origin,
and only the false species enters the product over translated sites. -/
def base (β : ℝ) : CubeInteractionTable 4 Bool Slot Spin where
  reference := Measure.pi fun _ : Fin 4 => suHaar
  probability := inferInstance
  offset := fun _ => offset
  formula := fun _ a => ((β * wilson a : ℝ) : ℂ)
  measurable := fun _ => Complex.continuous_ofReal.measurable.comp
    (measurable_const.mul continuous_wilson.measurable)
  bound := fun _ => |β| * 6
  nonneg := fun _ => mul_nonneg (abs_nonneg _) (by norm_num)
  norm_le := by
    intro k a
    simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_left (abs_wilson_le_six a) (abs_nonneg β)
  marker := true

def cloverInsertion : CubeLocalCharge Bool Slot Spin where
  value := fun _ => charge
  measurable := fun _ => continuous_charge.measurable
  bound := fun _ => 1
  nonneg := fun _ => zero_le_one
  abs_le := fun _ a => abs_charge_le_one a

/-- An explicitly positive (conservative) simultaneous radius for inverse coupling and angle. -/
def cloverRadius : ℝ := actionRadius (cubeInteractionDegree Bool Slot) / 7

theorem cloverRadius_pos : 0 < cloverRadius :=
  div_pos (actionRadius_pos _) (by norm_num)

theorem real_exp_small_of_le (D : ℕ) {u : ℝ} (h : u ≤ actionRadius D) :
    Real.exp u - 1 ≤ degreeClusterRadius D := by
  have hp := add_pos zero_lt_one (degreeClusterRadius_pos D)
  have he := Real.exp_le_exp.mpr h
  rw [actionRadius, Real.exp_log hp] at he
  linarith only [he]

theorem clover_small {β r : ℝ} (hb : |β| ≤ cloverRadius) (hr : r ≤ cloverRadius) :
    Real.exp (|β| * 6 + r * 1) - 1 ≤
      degreeClusterRadius (cubeInteractionDegree Bool Slot) := by
  have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 7)).mp (le_refl cloverRadius)
  have hl : |β| * 6 + r * 1 ≤ actionRadius (cubeInteractionDegree Bool Slot) := by
    linarith only [hb, hr, h]
  exact real_exp_small_of_le _ hl

theorem clover_mayer_small {β : ℝ} {z : ℂ} (hb : |β| ≤ cloverRadius) (hz : ‖z‖ ≤ cloverRadius)
    (k : Bool) (hk : k ≠ ((base β).angleTable cloverInsertion z).marker) :
    ((base β).angleTable cloverInsertion z).bound k ≤ degreeClusterRadius (cubeInteractionDegree Bool Slot) := by
  cases k
  · exact clover_small hb hz
  · exact (hk rfl).elim

/-- For |β| ≤ cloverRadius, each finite-box normalization is nonzero on the closed complex
disk of radius cloverRadius about zero. -/
theorem clover_partition_ne_zero {β : ℝ} {z : ℂ} (hb : |β| ≤ cloverRadius)
    (hz : ‖z‖ ≤ cloverRadius) (b : CubeBoundary) (n : ℕ) (e : CubeSite 4 → Spin) :
    let T := (base β).angleTable cloverInsertion z
    (T.localSystem b n e).partition (T.activeLabels n) ≠ 0 := by
  let T := (base β).angleTable cloverInsertion z
  exact norm_pos_iff.mp (lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _)
    (T.cubePartition_log_bounds (clover_mayer_small hb hz) b n e).1)

/-- Fixed lattice spacing and strong coupling. The common limit covers open, periodic and
arbitrary fixed exterior data, which may change with the box. Its real-angle derivative is
i times the limit of the normalized, connected origin-charge/total-charge covariance. -/
theorem clover_bulk_response {β : ℝ} (hb : |β| ≤ cloverRadius) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 cloverRadius) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) cloverRadius, ∀ (mode : ℕ → CubeBoundary)
        (e : ℕ → CubeSite 4 → Spin),
        Tendsto (fun n => ((base β).angleTable cloverInsertion z).cubeExpectation (mode n) n (e n))
          atTop (𝓝 (F z))) ∧
      Tendsto (fun n => Complex.I * (base β).openConnected cloverInsertion n)
        atTop (𝓝 (deriv (fun t : ℝ => F t) 0)) := by
  let e₀ : ℕ → CubeSite 4 → Spin := fun _ _ _ => 1
  obtain ⟨F, hu, hd, hc⟩ := (base β).open_bulk_covariance cloverInsertion 1
    (fun _ i => hoff i) cloverRadius cloverRadius_pos
    (fun _ _ => clover_small hb le_rfl) e₀
  refine ⟨F, hd, ?_, ?_⟩
  · intro z hz mode e
    have hz' : ‖z‖ ≤ cloverRadius := le_of_lt (by simpa [Metric.mem_ball] using hz)
    let T := (base β).angleTable cloverInsertion z
    obtain ⟨L, hL⟩ := (T.cubeExpectation_common_limit 1 (fun _ i => hoff i)
      (clover_mayer_small hb hz')).2
    have hLF : L = F z := tendsto_nhds_unique (hL (fun _ => .openBoundary) e₀) (hu.tendsto_at hz)
    exact hLF ▸ hL mode e
  · have hh := (hd.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self cloverRadius_pos : (0 : ℂ) ∈ Metric.ball 0 cloverRadius))).hasDerivAt
    have hR : deriv (fun t : ℝ => F t) 0 = deriv F 0 :=
      (HasDerivAt.comp_ofReal (z := 0) (by simpa using hh)).deriv
    rwa [hR]


/-- For the full radius-one stencil a box of radius one has precisely one interior anchor. -/
theorem all_slots_in_unit_box (x : CubeSite 4) :
    (∀ i, InCenteredCube 1 (x + offset i)) ↔ x = 0 := by
  constructor
  · intro h
    funext j
    have hm := (h (fun _ => 0) j).1
    have hp := (h (fun _ => 2) j).2
    change -(1 : ℤ) ≤ x j + (0 - 1) at hm
    change x j + (2 - 1) ≤ (1 : ℤ) at hp
    change x j = 0
    omega
  · rintro rfl i
    simpa using hoff i

def slotInBox (i : Slot) : cubeSites 4 1 := ⟨offset i, mem_cubeSites.mpr (hoff i)⟩

theorem slotInBox_injective : Function.Injective slotInBox := by
  intro i j h
  have he : offset i = offset j := congrArg Subtype.val h
  funext k
  apply Fin.ext
  have hv := congrFun he k
  simp only [offset] at hv
  omega

set_option maxRecDepth 3000 in
/-- Every local link stencil can occur as the entire charged interior of an open radius-one cube. -/
theorem realize_stencil_total (β : ℝ) (u : Slot → Spin) :
    ∃ a : cubeSites 4 1 → Spin, (base β).openCharge cloverInsertion 1 a = charge u := by
  classical
  let a := Function.extend slotInBox u (fun _ _ => 1)
  have he (i) : a (slotInBox i) = u i := slotInBox_injective.extend_apply _ _ _
  refine ⟨a, ?_⟩
  unfold CubeInteractionTable.openCharge
  rw [Finset.sum_eq_single (0, false)]
  · unfold CubeInteractionTable.openTerm
    have h : ∀ i, InCenteredCube 1 ((0 : CubeSite 4) + (base β).offset false i) :=
      (all_slots_in_unit_box 0).2 rfl
    rw [dite_eq_left h]
    apply congrArg charge
    funext i
    apply Eq.trans _ (he i)
    apply congrArg a
    apply Subtype.ext
    exact zero_add (offset i)
  · rintro ⟨x, k⟩ hk hne
    simp only [CubeInteractionTable.activeLabels, Finset.mem_filter] at hk
    have hmark : k ≠ true := hk.2
    have hx : x ≠ 0 := by
      rintro rfl
      cases k
      · exact hne rfl
      · exact hmark rfl
    have hno : ¬ ∀ i, InCenteredCube 1 (x + (base β).offset k i) :=
      fun h => hx ((all_slots_in_unit_box _).1 h)
    simp [CubeInteractionTable.openTerm, hno]
  · intro h
    exfalso
    apply h
    simp [CubeInteractionTable.activeLabels, base, InCenteredCube]

/-- Each radius-one stencil has 81 sites. With one physical species and one marked insertion,
the T001-192 comparison of two box prescriptions has the following degree bound. -/
theorem clover_degree : cubeInteractionDegree Bool Slot = 26244 := by
  simp [cubeInteractionDegree, Slot]

def permuteAxes (e : Equiv.Perm (Fin 4)) (s : Slot) : Slot := fun j => s (e.symm j)

def permuteStencil (e : Equiv.Perm (Fin 4)) (u : Slot → Spin) (s : Slot) (μ : Fin 4) :=
  u (permuteAxes e s) (e μ)

theorem permuteAxes_update (e : Equiv.Perm (Fin 4)) (s : Slot) (μ : Fin 4) (m : Fin 3) :
    permuteAxes e (Function.update s μ m) = Function.update (permuteAxes e s) (e μ) m := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  by_cases h : j = μ <;> simp [permuteAxes, h]

theorem leaf_permute (e : Equiv.Perm (Fin 4)) (μ ν k : Fin 4) (u : Slot → Spin) :
    leaf μ ν k (permuteStencil e u) = leaf (e μ) (e ν) k u := by
  have ho : permuteAxes e origin = origin := rfl
  fin_cases k <;> simp [leaf, edge, permuteStencil, atPair, atAxis, permuteAxes_update, ho]

theorem clover_permute (e : Equiv.Perm (Fin 4)) (μ ν : Fin 4) (u : Slot → Spin) :
    clover μ ν (permuteStencil e u) = clover (e μ) (e ν) u := by simp only [clover, leaf_permute]

theorem facePair_swap {μ ν : Fin 4} (h : μ ≠ ν) (m n : Fin 3) :
    atPair ν m μ n = atPair μ n ν m := by
  funext j
  by_cases hm : j = μ <;> by_cases hn : j = ν <;> simp_all [atPair, atAxis, Function.update_apply]

theorem leaf_reverse {μ ν : Fin 4} (h : μ ≠ ν) (u : Slot → Spin) :
    leaf ν μ 0 u = (leaf μ ν 0 u)⁻¹ ∧ leaf ν μ 1 u = (leaf μ ν 3 u)⁻¹ ∧
    leaf ν μ 2 u = (leaf μ ν 2 u)⁻¹ ∧ leaf ν μ 3 u = (leaf μ ν 1 u)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [leaf, facePair_swap h, mul_inv_rev, inv_inv, mul_assoc]

theorem imag_unit_inv (x : sphere (0 : ℍ) 1) : ((x⁻¹ : sphere (0 : ℍ) 1) : ℍ).im = -(x : ℍ).im := by
  have h := mem_sphere_zero_iff_norm.mp x.property
  rw [Metric.unitSphere.coe_inv, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, h]
  simp [Quaternion.im_star]

theorem clover_reverse {μ ν : Fin 4} (h : μ ≠ ν) (u : Slot → Spin) :
    clover ν μ u = -clover μ ν u := by
  obtain ⟨a,b,c,d⟩ := leaf_reverse h u
  simp only [clover, Fin.sum_univ_four, a,b,c,d, Quaternion.im_smul, Quaternion.im_add, imag_unit_inv]
  rw [← smul_neg]
  congr 1
  abel

theorem scalar_product_cyclic (a b : ℍ) : (a*b).re = (b*a).re := by
  simp only [Quaternion.re_mul]
  ring

/-- Transposing the first two coordinate axes reverses the local clover charge. -/
theorem charge_axis_reflection (u : Slot → Spin) :
    charge (permuteStencil (Equiv.swap (0 : Fin 4) 1) u) = -charge u := by
  have e2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have e3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp only [charge, pairing, clover_permute, Equiv.swap_apply_left, Equiv.swap_apply_right, e2, e3,
    clover_reverse (show (0 : Fin 4) ≠ 1 by decide), neg_mul, Quaternion.re_neg]
  rw [scalar_product_cyclic (clover 1 2 u) (clover 0 3 u),
      scalar_product_cyclic (clover 1 3 u) (clover 0 2 u)]
  ring

theorem real_unit_inv (x : sphere (0 : ℍ) 1) : ((x⁻¹ : sphere (0 : ℍ) 1) : ℍ).re = (x : ℍ).re := by
  have h := mem_sphere_zero_iff_norm.mp x.property
  rw [Metric.unitSphere.coe_inv, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, h]
  simp

/-- Transposing the first two coordinate axes preserves the local Wilson weight. -/
theorem wilson_axis_reflection (u : Slot → Spin) :
    wilson (permuteStencil (Equiv.swap (0 : Fin 4) 1) u) = wilson u := by
  have e2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have e3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp only [wilson, faceScalar, leaf_permute, Equiv.swap_apply_left, Equiv.swap_apply_right, e2, e3,
    (leaf_reverse (show (0 : Fin 4) ≠ 1 by decide) u).1, real_unit_inv]
  ring

/-- The clover total is not an integer-valued topological sector at fixed lattice spacing. -/
theorem open_total_noninteger (β : ℝ) :
    ∃ a : cubeSites 4 1 → Spin, (base β).openCharge cloverInsertion 1 a = 1 / (32 * Real.pi ^ 2) ∧
      ∀ m : ℤ, (base β).openCharge cloverInsertion 1 a ≠ (m : ℝ) := by
  obtain ⟨a, ha⟩ := realize_stencil_total β (fun s => witnessField (offset s))
  exact ⟨a, ha.trans charge_witnessField, fun m => ha ▸ charge_witnessField_ne_int m⟩

/-- Registry coordinate for the fixed-spacing lattice comparison. Its continuum source claim
retains its existing partial status. -/
def cloverResponseProvenance : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2022htq#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_219.clover_bulk_response"
  kind := .claim
  source := { inspireKey := "Ai:2022htq", arxivEprint := "2205.15093v1",
              file := "CP_proceedings_arxiv.tex", lineStart := 113, lineEnd := 113 }
  assumptions := ["Ai:2022htq#ASSUMP-04"]
  validityLimits := ["Ai:2022htq#LIMIT-01", "Ai:2022htq#LIMIT-02"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }


end
end LeanHEP.Topics.StrongCP.Extensions.T001_219
