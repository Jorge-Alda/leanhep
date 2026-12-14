/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.RotorAndChiralEFT
import Mathlib.Order.Filter.AtTopBot.Prod

/-!
# Blind Adversarial Audit Witness for `R001-11` (Reviewing `T001-11`)

Certifies `LeanHEP.Topics.StrongCP.rotor_correlator_limit_first_susceptibility_pos`. In that
theorem the window multiplier `L` of the smooth term is fixed while `β → ∞`. Write
`E(β, L) = rotorContactSusceptibility m + L * rotorSmoothTerm m β (2πΔn)`.

1. **Non-vacuity (`r001_11_nonvacuity`):** at `m = L = Δn = 1` the hypotheses hold and the
   limit `1/(4π²)` is strictly positive. The convergence is not a constant sequence:
   `E(1, 1) = 1 ≠ 1/(4π²)`.
   The limit conjunct needs no hypothesis on `m` (`r001_11_limit_any_m`); `m > 0` is used only for
   positivity.
2. **Exact ray formula (`r001_11_ray_eq`, `r001_11_ray_tendsto`):** for `m ≠ 0` and `β ≠ 0`,
   `E(β, cβ) = (1 - c)/(4π²m) + cΔn²/β`. So `E(β, cβ) → (1 - c)/(4π²m)`. The ray `c = 1` is
   exactly `rotorFiniteBetaIntegral` (`T001-10`, limit `0`; see `r001_11_ray_one`).
3. **No joint limit (`r001_11_no_joint_limit`):** for `m > 0`, `E` has no limit as
   `(β, L) → (∞, ∞)` jointly. The fixed-`L` result therefore depends on taking `β → ∞` first.
4. **The other iterated order diverges (`r001_11_window_first_tendsto_atBot`):** for `m > 0` and
   fixed `β > max 0 (4π²mΔn²)` the smooth term is negative, and `E(β, L) → -∞` as `L → ∞`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_11

open Filter Topology
open LeanHEP.Topics.StrongCP

noncomputable section

/-- The expression of `rotor_correlator_limit_first_susceptibility_pos` with multiplier `L`. -/
def windowExpr (m β L : ℝ) (Δn : ℤ) : ℝ :=
  rotorContactSusceptibility m + L * rotorSmoothTerm m β (2 * Real.pi * (Δn : ℝ))

/-- Concrete non-vacuity witness at `m = L = Δn = 1`: the theorem applies, its limit is
strictly positive, and the sequence is not constant (`E(1, 1) = 1`). -/
theorem r001_11_nonvacuity :
    Tendsto (fun β : ℝ => windowExpr 1 β 1 1) atTop (𝓝 (rotorContactSusceptibility 1)) ∧
      0 < rotorContactSusceptibility 1 ∧
      windowExpr 1 1 1 1 = 1 ∧
      rotorContactSusceptibility 1 ≠ 1 := by
  have h := rotor_correlator_limit_first_susceptibility_pos 1 1 one_pos 1
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨h.1, h.2, ?_, ?_⟩
  · unfold windowExpr rotorContactSusceptibility rotorSmoothTerm
    push_cast
    field_simp
    ring
  · unfold rotorContactSusceptibility
    have h4 : (1 : ℝ) < 4 * Real.pi ^ 2 * 1 := by nlinarith [Real.two_le_pi]
    intro heq
    rw [div_eq_one_iff_eq (by positivity)] at heq
    linarith

/-- The limit conjunct of `rotor_correlator_limit_first_susceptibility_pos` needs no hypothesis
on `m`. At `m = 0` it holds because both `rotorContactSusceptibility 0` and the `1/(βm)` part of
`rotorSmoothTerm` are `1/0 = 0`. `m > 0` is needed only for positivity. -/
theorem r001_11_limit_any_m (m L : ℝ) (Δn : ℤ) :
    Tendsto (fun β : ℝ => windowExpr m β L Δn) atTop (𝓝 (rotorContactSusceptibility m)) := by
  have hsplit (β : ℝ) : 1 / (4 * Real.pi ^ 2 * β * m) = 1 / (4 * Real.pi ^ 2 * m) * β⁻¹ := by
    simp only [one_div, mul_inv]
    ring
  have h1 : Tendsto (fun β : ℝ => -(1 / (4 * Real.pi ^ 2 * β * m))) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.const_mul (1 / (4 * Real.pi ^ 2 * m))).neg
    simpa [hsplit] using this
  have h2 : Tendsto (fun β : ℝ => (2 * Real.pi * (Δn : ℝ) / β) ^ 2 / (4 * Real.pi ^ 2)) atTop
      (𝓝 0) := by
    have := ((tendsto_const_nhds (x := 2 * Real.pi * (Δn : ℝ))).div_atTop tendsto_id).pow 2
    simpa using this.div_const (4 * Real.pi ^ 2)
  have hs : Tendsto (fun β : ℝ => rotorSmoothTerm m β (2 * Real.pi * (Δn : ℝ))) atTop (𝓝 0) := by
    simpa [rotorSmoothTerm] using h1.add h2
  simpa [windowExpr] using (hs.const_mul L).const_add (rotorContactSusceptibility m)

/-- Exact value along the ray `L = c β`. -/
theorem r001_11_ray_eq (m c β : ℝ) (hm : m ≠ 0) (hβ : β ≠ 0) (Δn : ℤ) :
    windowExpr m β (c * β) Δn = (1 - c) * rotorContactSusceptibility m + c * (Δn : ℝ) ^ 2 / β := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold windowExpr rotorContactSusceptibility rotorSmoothTerm
  field_simp
  ring

/-- Along `L = c β` the limit is `(1 - c) / (4π²m)`. -/
theorem r001_11_ray_tendsto (m c : ℝ) (hm : m ≠ 0) (Δn : ℤ) :
    Tendsto (fun β : ℝ => windowExpr m β (c * β) Δn) atTop
      (𝓝 ((1 - c) * rotorContactSusceptibility m)) := by
  have h : Tendsto (fun β : ℝ => (1 - c) * rotorContactSusceptibility m + c * (Δn : ℝ) ^ 2 / β)
      atTop (𝓝 ((1 - c) * rotorContactSusceptibility m + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (r001_11_ray_eq m c β hm hβ.ne' Δn).symm

/-- The ray `c = 1` is exactly `T001-10`'s finite-`β` integral. -/
theorem r001_11_ray_one (m β : ℝ) (Δn : ℤ) :
    windowExpr m β (1 * β) Δn = rotorFiniteBetaIntegral m β Δn := by
  unfold windowExpr rotorFiniteBetaIntegral
  rw [one_mul]

/-- For `m > 0` the expression has no limit as `(β, L) → (∞, ∞)` jointly. -/
theorem r001_11_no_joint_limit (m : ℝ) (hm : 0 < m) (Δn : ℤ) :
    ¬ ∃ ℓ : ℝ, Tendsto (fun p : ℝ × ℝ => windowExpr m p.1 p.2 Δn) (atTop ×ˢ atTop) (𝓝 ℓ) := by
  rintro ⟨ℓ, h⟩
  have hpath (c : ℝ) (hc : 0 < c) :
      Tendsto (fun β : ℝ => ((β, c * β) : ℝ × ℝ)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk (tendsto_id.const_mul_atTop hc)
  have e1 := tendsto_nhds_unique (h.comp (hpath 1 one_pos)) (r001_11_ray_tendsto m 1 hm.ne' Δn)
  have e2 := tendsto_nhds_unique (h.comp (hpath (1 / 2) (by norm_num)))
    (r001_11_ray_tendsto m (1 / 2) hm.ne' Δn)
  have hF : 0 < rotorContactSusceptibility m := by
    unfold rotorContactSusceptibility
    exact one_div_pos.mpr (by positivity)
  rw [e1] at e2
  linarith

/-- In the other iterated order, the window is sent to infinity first at fixed large `β`:
the smooth term is then negative, and the expression diverges to `-∞`. -/
theorem r001_11_window_first_tendsto_atBot (m β : ℝ) (hm : 0 < m) (Δn : ℤ) (hβ : 0 < β)
    (hβ' : 4 * Real.pi ^ 2 * m * (Δn : ℝ) ^ 2 < β) :
    rotorSmoothTerm m β (2 * Real.pi * (Δn : ℝ)) < 0 ∧
      Tendsto (fun L : ℝ => windowExpr m β L Δn) atTop atBot := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hneg : rotorSmoothTerm m β (2 * Real.pi * (Δn : ℝ)) < 0 := by
    have heq : rotorSmoothTerm m β (2 * Real.pi * (Δn : ℝ)) =
        ((Δn : ℝ) ^ 2 * (4 * Real.pi ^ 2 * m) - β) / (4 * Real.pi ^ 2 * β ^ 2 * m) := by
      unfold rotorSmoothTerm
      field_simp
      ring
    rw [heq]
    apply div_neg_of_neg_of_pos _ (by positivity)
    nlinarith
  refine ⟨hneg, ?_⟩
  have h := (tendsto_id.atTop_mul_const_of_neg hneg).atBot_add
    (tendsto_const_nhds (x := rotorContactSusceptibility m))
  refine h.congr' (Eventually.of_forall fun L => ?_)
  simp only [windowExpr, id_eq]
  ring

end

end LeanHEP.Topics.StrongCP.Audits.R001_11
