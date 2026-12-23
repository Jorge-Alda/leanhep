import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_99
import Mathlib

/-!
# Curvature after relaxing three angles

Ai:2020ptm, CPlimits.tex L1630–1648, 1663–1678 and 2140–2171.
Ai:2025quf, clearingcomment.tex L184–189. We study a branch of strict
local minima in the shifted angles. No gauge-theory matching is assumed.

@philip-soerensen-physics | GPT-6.3-Astra | Ultra
Massless boundary correction (F001-126): @arossia94 | gpt-6.2-astra | ultra
-/

open Filter Topology LeanHEP
open LeanHEP.Topics.StrongCP.Extensions.T001_96 LeanHEP.Topics.StrongCP.Extensions.T001_99

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_110

/-- Relaxed susceptibility, extended by zero when a coefficient vanishes. -/
def susceptibility (A : Fin 3 → ℝ) (C : ℝ) : ℝ :=
  C * (A 0 * A 1 * A 2) /
    (A 0 * A 1 * A 2 + C * (A 0 * A 1 + A 0 * A 2 + A 1 * A 2))

/-- Reciprocal expression on the nonzero-coefficient domain. Direct evaluation at
a vanishing coefficient uses Lean's convention `0⁻¹ = 0`. -/
def inverseSusceptibility (A : Fin 3 → ℝ) (C : ℝ) : ℝ := C / (1 + C * ∑ i, (A i)⁻¹)

/-- Clearing the three nonzero coefficients gives the public formula for any coupling. -/
theorem susceptibility_eq_inverse {A : Fin 3 → ℝ} (C : ℝ) (ha : ∀ i, A i ≠ 0) :
    susceptibility A C = inverseSusceptibility A C := by
  have hd : A 0 * A 1 * A 2 + C * (A 0 * A 1 + A 0 * A 2 + A 1 * A 2) =
      A 0 * A 1 * A 2 * (1 + C * ∑ i, (A i)⁻¹) := by
    rw [Fin.sum_univ_three]
    field_simp [ha 0, ha 1, ha 2]
    ring
  have ht := mul_ne_zero (mul_ne_zero (ha 0) (ha 1)) (ha 2)
  rw [susceptibility, inverseSusceptibility, hd, mul_comm C, mul_div_mul_left _ _ ht]

def coeff (f B : ℝ) (m : Fin 3 → ℝ) (i : Fin 3) := B * f^2 * m i
def strength (f lam : ℝ) := 2 * |lam| * f^4

theorem inverse_at_zero {g : ℝ → ℝ} {d : ℝ} (hg : g 0 = 0)
    (hs : ContDiffAt ℝ 1 g 0) (hd : HasDerivAt g d 0) (hp : 0 < d) :
    ∃ r : ℝ → ℝ, r 0 = 0 ∧ HasDerivAt r d⁻¹ 0 ∧ ContDiffAt ℝ 1 r 0 ∧
      ∀ᶠ q in 𝓝 (0 : ℝ), g (r q) = q := by
  have h := hs.hasStrictDerivAt hd one_ne_zero
  let r := h.localInverse g d 0 hp.ne'
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · have t : r (g 0) = 0 := (h.eventually_left_inverse hp.ne').self_of_nhds
    rwa [hg] at t
  · have t : HasDerivAt r d⁻¹ (g 0) := (h.to_localInverse hp.ne').hasDerivAt
    rwa [hg] at t
  · have t : ContDiffAt ℝ 1 r (g 0) :=
      hs.to_localInverse (h.hasStrictFDerivAt_equiv hp.ne').hasFDerivAt one_ne_zero
    rwa [hg] at t
  · have t : ∀ᶠ q in 𝓝 (g 0), g (r q) = q := h.eventually_right_inverse hp.ne'
    rwa [hg] at t

/-- Use the residual angle as parameter. This covers C = 0 without division by C. -/
theorem branch_exists (A : Fin 3 → ℝ) (C : ℝ) (ha : ∀ i, 0 < A i) (hc : 0 ≤ C) :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = 0 ∧
      (∀ i, HasDerivAt (fun q => x q i) (susceptibility A C / A i) 0) ∧
      ∀ᶠ q in 𝓝 (0 : ℝ), (∀ i, DifferentiableAt ℝ (fun t => x t i) q) ∧
        ∀ i, A i * Real.sin (x q i) = C * Real.sin (q - ∑ j, x q j) := by
  let u (i : Fin 3) (t : ℝ) := C * Real.sin t / A i
  let v (i : Fin 3) (t : ℝ) := Real.arcsin (u i t)
  let g (t : ℝ) := t + ∑ i, v i t
  let d := 1 + C * ∑ i, (A i)⁻¹
  have hu (i : Fin 3) : ContDiffAt ℝ 1 (u i) 0 :=
    (contDiffAt_const.mul Real.contDiff_sin.contDiffAt).div_const _
  have hv (i : Fin 3) : ContDiffAt ℝ 1 (v i) 0 :=
    (Real.contDiffAt_arcsin (x := u i 0) (by simp [u]) (by simp [u])).comp 0 (hu i)
  have hv' (i : Fin 3) : HasDerivAt (v i) (C / A i) 0 := by
    have hu' : HasDerivAt (u i) (C / A i) 0 := by
      simpa [u] using ((Real.hasDerivAt_sin 0).const_mul C).div_const (A i)
    have h : HasDerivAt Real.arcsin 1 (u i 0) := by
      simpa [u] using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    have hh := h.comp 0 hu'
    rw [one_mul] at hh
    exact hh
  have hg : ContDiffAt ℝ 1 g 0 :=
    contDiffAt_id.add (ContDiffAt.sum (f := v) (s := Finset.univ) fun i _ => hv i)
  have hg' : HasDerivAt g d 0 := by
    unfold d
    rw [Finset.mul_sum]
    simp only [← div_eq_mul_inv]
    exact (hasDerivAt_id' (0 : ℝ)).add (HasDerivAt.fun_sum
        (u := Finset.univ) (A := v) (A' := fun i => C / A i) fun i _ => hv' i)
  have hp : 0 < d :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hc (Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le))
  obtain ⟨r, hr, hr', hrC, hrg⟩ :=
    inverse_at_zero (by simp [g, v, u]) hg hg' hp
  refine ⟨fun q i => v i (r q), ?_, ?_, ?_⟩
  · ext i
    simp [hr, v, u]
  · intro i
    have ht : HasDerivAt (v i) (C / A i) (r 0) := hr.symm ▸ hv' i
    have he : susceptibility A C / A i = C / A i * d⁻¹ := by
      rw [susceptibility_eq_inverse C (fun j => (ha j).ne')]
      simp only [inverseSusceptibility, d, div_eq_mul_inv]
      ring
    rw [he]
    exact ht.comp 0 hr'
  · have hb : ∀ᶠ q in 𝓝 (0 : ℝ), ∀ i, u i (r q) ∈ Set.Ioo (-1 : ℝ) 1 := by
      refine eventually_all.mpr fun i => ?_
      have ht : ContDiffAt ℝ 1 (u i) (r 0) := by rw [hr]; exact hu i
      exact (ht.comp 0 hrC).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by simp [u, hr]) (by simp [u, hr]))
    filter_upwards [hrg, hb, hrC.eventually (by norm_num)] with q he hb hs
    constructor
    · intro i
      have hq : DifferentiableAt ℝ (fun t => u i (r t)) q :=
        ((hs.differentiableAt one_ne_zero).sin.const_mul C).div_const (A i)
      exact DifferentiableAt.comp (g := Real.arcsin) (f := fun t => u i (r t)) q
        (Real.differentiableAt_arcsin.mpr ⟨(hb i).1.ne', (hb i).2.ne⟩) hq
    · intro i
      have heq : q - ∑ j, v j (r q) = r q := sub_eq_iff_eq_add.mpr he.symm
      change A i * Real.sin (Real.arcsin (u i (r q))) = C * Real.sin (q - ∑ j, v j (r q))
      rw [heq, Real.sin_arcsin (hb i).1.le (hb i).2.le]
      exact mul_div_cancel₀ _ (ha i).ne'


def potential (A : Angles) (C q : ℝ) (x : Angles) :=
  -(∑ i, A i * Real.cos (x i)) - C * Real.cos (q - ∑ i, x i)

theorem shifted_eq (f B lam ξ : ℝ) (m α x : Angles) :
    shiftedPotential f B lam ξ m α x =
      potential (coeff f B m) (strength f lam) (ξ + ∑ i, α i) x := by
  simp only [shiftedPotential, potential, strength, coeff, neg_mul, Finset.mul_sum, Finset.sum_neg_distrib, mul_assoc]

def energy (A : Angles) (C : ℝ) (x : ℝ → Angles) (q : ℝ) :=
  potential A C q (x q)

/-- The angle derivatives cancel against the derivative of the residual angle. -/
theorem envelope (A : Angles) (C : ℝ) (x : ℝ → Angles) (q : ℝ)
    (hd : ∀ i, DifferentiableAt ℝ (fun t => x t i) q)
    (hs : ∀ i, A i * Real.sin (x q i) = C * Real.sin (q - ∑ j, x q j)) :
    HasDerivAt (energy A C x) (C * Real.sin (q - ∑ j, x q j)) q := by
  let v (i : Fin 3) := deriv (fun t => x t i) q
  have hx (i : Fin 3) : HasDerivAt (fun t => x t i) (v i) q := (hd i).hasDerivAt
  have hsum : HasDerivAt (fun t => ∑ i, x t i) (∑ i, v i) q :=
    HasDerivAt.fun_sum (fun i _ => hx i)
  have hc : HasDerivAt (fun t => ∑ i, A i * Real.cos (x t i))
      (∑ i, -(C * Real.sin (q - ∑ j, x q j)) * v i) q := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    rw [← hs i, neg_mul, mul_assoc, ← mul_neg, ← neg_mul]
    exact (hx i).cos.const_mul _
  have h := hc.neg.sub (((hasDerivAt_id' q).sub hsum).cos.const_mul C)
  unfold energy potential
  convert h using 1
  rw [← Finset.mul_sum, Pi.sub_apply]
  ring

theorem relaxed (A : Angles) (C : ℝ) (ha : ∀ i, 0 < A i) (hc : 0 ≤ C)
    (x : ℝ → Angles) (hx : x 0 = 0)
    (hv : ∀ i, HasDerivAt (fun q => x q i) (susceptibility A C / A i) 0)
    (hs : ∀ᶠ q in 𝓝 (0 : ℝ), (∀ i, DifferentiableAt ℝ (fun t => x t i) q) ∧
      ∀ i, A i * Real.sin (x q i) = C * Real.sin (q - ∑ j, x q j)) :
    HasDerivAt (energy A C x) 0 0 ∧
    HasDerivAt (deriv (energy A C x)) (susceptibility A C) 0 := by
  have he : deriv (energy A C x) =ᶠ[𝓝 0] (fun q => C * Real.sin (q - ∑ j, x q j)) :=
    hs.mono fun q h => (envelope A C x q h.1 h.2).deriv
  constructor
  · have h := hs.self_of_nhds
    simpa [hx] using envelope A C x 0 h.1 h.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  have hsum : HasDerivAt (fun t => ∑ i, x t i) (∑ i, susceptibility A C / A i) 0 :=
    HasDerivAt.fun_sum (fun i _ => hv i)
  have h := ((hasDerivAt_id' (0 : ℝ)).sub hsum).sin.const_mul C
  have hp : 0 < 1 + C * ∑ i, (A i)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc (Finset.sum_nonneg fun i _ =>
      inv_nonneg.mpr (ha i).le))
  convert h using 1
  simp only [Pi.sub_apply, hx, Pi.zero_apply, Finset.sum_const_zero, sub_zero, Real.cos_zero, one_mul,
    div_eq_mul_inv, ← Finset.mul_sum]
  rw [susceptibility_eq_inverse C (fun i => (ha i).ne')]
  unfold inverseSusceptibility
  field_simp [hp.ne']
  ring


theorem stationary_min {f B lam : ℝ} {m : Angles} (hf : 0 < f) (hB : 0 < B)
    (hm : ∀ i, 0 < m i) (x : ℝ → Angles) (hx : x 0 = 0)
    (hd : ∀ i, ContinuousAt (fun q => x q i) 0)
    (hs : ∀ᶠ q in 𝓝 (0 : ℝ), ∀ i, coeff f B m i * Real.sin (x q i) =
      strength f lam * Real.sin (q - ∑ j, x q j)) :
    ∀ᶠ q in 𝓝 (0 : ℝ), stationary f B lam q m 0 (x q) ∧
      ∀ᶠ y in 𝓝 (x q), y ≠ x q →
        energy (coeff f B m) (strength f lam) x q <
        potential (coeff f B m) (strength f lam) q y := by
  have ht : ∀ᶠ q in 𝓝 (0 : ℝ), ∀ i, 0 < Real.cos (x q i) :=
    eventually_all.mpr fun i => (Real.continuous_cos.continuousAt.comp (hd i)).tendsto.eventually_const_lt
      (by simp [hx])
  have hres : ContinuousAt (fun q => q - ∑ i, x q i) 0 :=
    tendsto_id.sub (tendsto_finsetSum (f := fun i q => x q i) (a := x 0) Finset.univ
      (fun i _ => (hd i).tendsto))
  have hr : ∀ᶠ q in 𝓝 (0 : ℝ), 0 < Real.cos (q - ∑ i, x q i) :=
    (Real.continuous_cos.continuousAt.comp hres).tendsto.eventually_const_lt
      (by simp [hx])
  filter_upwards [ht, hr, hs] with q ht hr hs
  have hstat : stationary f B lam q m 0 (x q) := by
    intro i
    simpa [component, angle, sub_eq_zero, coeff, strength] using hs i
  have hp : PD (weights f B m (x q)) 0 := by
    apply (zero_shift_pd _).mpr
    exact fun i => mul_pos (mul_pos (mul_pos hB (pow_pos hf _)) (hm i)) (ht i)
  have hc : 0 ≤ shift f lam q 0 (x q) := by
    simp only [shift, angle, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    exact mul_nonneg (by positivity) hr.le
  refine ⟨hstat, ?_⟩
  simpa [shifted_eq, energy] using sufficient hstat (hp.mono hc)

theorem aligned_branch {f B : ℝ} (lam : ℝ) (m : Angles) (hf : 0 < f) (hB : 0 < B)
    (hm : ∀ i, 0 < m i) :
    ∃ x : ℝ → Angles, x 0 = 0 ∧
      (∀ᶠ q in 𝓝 (0 : ℝ), stationary f B lam q m 0 (x q) ∧
        ∀ᶠ y in 𝓝 (x q), y ≠ x q → energy (coeff f B m) (strength f lam) x q <
          potential (coeff f B m) (strength f lam) q y) ∧
      HasDerivAt (energy (coeff f B m) (strength f lam) x) 0 0 ∧
      HasDerivAt (deriv (energy (coeff f B m) (strength f lam) x))
        (susceptibility (coeff f B m) (strength f lam)) 0 := by
  have ha : ∀ i, 0 < coeff f B m i := fun i =>
    mul_pos (mul_pos hB (pow_pos hf _)) (hm i)
  have hc : 0 ≤ strength f lam := by unfold strength; positivity
  obtain ⟨x, hx, hv, hs⟩ := branch_exists _ _ ha hc
  exact ⟨x, hx, stationary_min hf hB hm x hx (fun i => (hv i).continuousAt)
      (hs.mono fun _ h => h.2), relaxed _ _ ha hc x hx hv hs⟩

theorem theta_choice (E : ℝ → ℝ) (barα χ : ℝ) (h : HasDerivAt E 0 0)
    (h' : HasDerivAt (deriv E) χ 0) :
    deriv (fun θ => E (θ + barα)) (-barα) = 0 ∧
    deriv (deriv (fun θ => E (θ + barα))) (-barα) = χ := by
  have hh : deriv (fun θ => E (θ + barα)) = fun θ => deriv E (θ + barα) := by
    funext θ
    exact deriv_comp_add_const E barα θ
  rw [hh]
  simpa [h.deriv] using (show deriv E 0 = 0 ∧ deriv (fun θ => deriv E (θ + barα)) (-barα) = χ from
    ⟨h.deriv, by rw [deriv_comp_add_const, neg_add_cancel, h'.deriv]⟩)

theorem cancelling_choice (E : ℝ → ℝ) (barα θ : ℝ) :
    (fun _ : ℝ => E (-barα + barα)) = (fun _ => E 0) ∧
    deriv (deriv (fun _ : ℝ => E (-barα + barα))) θ = 0 := by simp

theorem susceptibility_lt_frozen {A : Fin 3 → ℝ} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    0 < susceptibility A C ∧ susceptibility A C < C := by
  rw [susceptibility_eq_inverse C (fun i => (ha i).ne')]
  have hs : 0 < ∑ i, (A i)⁻¹ := Finset.sum_pos (fun i _ => inv_pos.mpr (ha i)) Finset.univ_nonempty
  have hd : 1 < 1 + C * ∑ i, (A i)⁻¹ := lt_add_of_pos_right _ (mul_pos hc hs)
  exact ⟨div_pos hc (zero_lt_one.trans hd), div_lt_self hc hd⟩

theorem susceptibility_bounds {A : Fin 3 → ℝ} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 ≤ C)
    (i : Fin 3) : 0 ≤ susceptibility A C ∧ susceptibility A C ≤ A i := by
  rw [susceptibility_eq_inverse C (fun j => (ha j).ne')]
  have h := Finset.single_le_sum (f := fun j => (A j)⁻¹)
    (fun j _ => (inv_pos.mpr (ha j)).le) (Finset.mem_univ i)
  have hs := le_trans (inv_pos.mpr (ha i)).le h
  have hd : 0 < 1 + C * ∑ j, (A j)⁻¹ := by positivity
  refine ⟨div_nonneg hc hd.le, (div_le_iff₀ hd).mpr ?_⟩
  have h' := mul_le_mul_of_nonneg_left h (ha i).le
  rw [mul_inv_cancel₀ (ha i).ne'] at h'
  nlinarith [ha i, mul_le_mul_of_nonneg_left h' hc]

theorem strong_coupling {f B : ℝ} {m : Fin 3 → ℝ}
    (hf : 0 < f) (hB : 0 < B) (hm : ∀ i, 0 < m i) :
    Tendsto (fun lam => susceptibility (coeff f B m) (strength f lam)) atTop
      (𝓝 ((∑ i, (coeff f B m i)⁻¹)⁻¹)) := by
  let S := ∑ i, (coeff f B m i)⁻¹
  have hs : 0 < S := Finset.sum_pos (fun i _ =>
    inv_pos.mpr (mul_pos (mul_pos hB (pow_pos hf _)) (hm i))) Finset.univ_nonempty
  have hl : Tendsto (fun lam : ℝ => |lam|) atTop atTop :=
    tendsto_id.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ h => (abs_of_nonneg h).symm)
  have hc : Tendsto (strength f) atTop atTop :=
    (hl.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const (pow_pos hf 4)
  have hh := (hc.inv_tendsto_atTop.add_const S).inv₀ (by simpa using hs.ne')
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hc.eventually (eventually_gt_atTop 0)] with lam h
  rw [susceptibility_eq_inverse (A := coeff f B m) _ (fun i =>
    (mul_pos (mul_pos hB (pow_pos hf 2)) (hm i)).ne')]
  change ((strength f lam)⁻¹ + S)⁻¹ = strength f lam / (1 + strength f lam * S)
  rw [← one_div, div_eq_div_iff (by positivity) (by positivity)]
  rw [one_mul, mul_add, mul_inv_cancel₀ h.ne']

theorem vanishing_mass {f B : ℝ} (lam : ℝ) (i : Fin 3) (m : Fin 3 → ℝ)
    (hf : 0 < f) (hB : 0 < B) (hm : ∀ j, j ≠ i → 0 < m j) :
    Tendsto (fun t => susceptibility (coeff f B (Function.update m i t)) (strength f lam))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t => B * f^2 * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul (B * f^2)
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ susceptibility (coeff f B (Function.update m i t)) (strength f lam) ∧
      susceptibility (coeff f B (Function.update m i t)) (strength f lam) ≤ B * f^2 * t := by
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hpos : ∀ j, 0 < coeff f B (Function.update m i t) j := by
      intro j
      refine mul_pos (mul_pos hB (pow_pos hf _)) ?_
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact ht'
      · rw [Function.update_of_ne hj]
        exact hm j hj
    simpa only [coeff, Function.update_self] using
      susceptibility_bounds hpos (C := strength f lam) (by unfold strength; positivity) i
  exact tendsto_const_nhds.squeeze' ht (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem frozen_curvature (f lam : ℝ) :
    deriv (deriv (fun q => -(strength f lam) * Real.cos q)) 0 = strength f lam := by
  have h : deriv (fun q => -(strength f lam) * Real.cos q) =
      fun q => strength f lam * Real.sin q := by
    funext q
    simp
  rw [h]
  simp

/-- The factor 2 N_f / f² at N_f = 3 uses the canonically normalized singlet. -/
theorem singlet_to_frozen {f : ℝ} (hf : 0 < f) (lam : ℝ) :
    deriv (deriv (T001_96.singletPotential f lam)) 0 =
      (2 * 3 / f^2) * deriv (deriv (fun q => -(strength f lam) * Real.cos q)) 0 := by
  rw [T001_96.singletPotential_second_deriv_zero hf.ne', frozen_curvature, strength]
  field_simp
  ring

def susceptibility_eq_inverse_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_110.susceptibility_eq_inverse"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def shifted_eq_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_110.shifted_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def aligned_branch_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_110.aligned_branch"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def relaxed_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_110.relaxed"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def strong_coupling_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_110.strong_coupling"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def vanishing_mass_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_110.vanishing_mass"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def singlet_to_frozen_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#CLAIM-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_110.singlet_to_frozen"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2166
    lineEnd := 2171
    latexLabel := some "etaprime:mass"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def susceptibility_lt_frozen_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#CLAIM-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_110.susceptibility_lt_frozen"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2166
    lineEnd := 2171
    latexLabel := some "etaprime:mass"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def theta_choice_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_110.theta_choice"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 184
    lineEnd := 189
    latexLabel := some "eq:options"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def cancelling_choice_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_110.cancelling_choice"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 184
    lineEnd := 189
    latexLabel := some "eq:options"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩
end LeanHEP.Topics.StrongCP.Extensions.T001_110
