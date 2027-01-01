import LeanHEP.Topics.ContinuumQCD.Defs.Upstream

/-!
# 2D and 4D Continuum Annulus Integrals for Power-Law and Softened Correlators

Evaluates the exact radial annulus integrals
`I_d(ε, Λ; c, μ, γ) = ω_d ∫_{r=ε}^Λ r^{d-1} c r^{-2d} (log(1 / (μ r)))^{-γ} dr`
in dimensions `d = 2` (`ω_2 = 2π`) and `d = 4` (`ω_4 = 2π²`) for the naive
power-law correlator (`γ = 0`; `Aguado:2005kp#EQ-02`, `#EQ-11`) and the
logarithmically softened correlator (`γ : ℝ`, including `γ = 1, 2`;
`Aguado:2005kp#EQ-09`, `#EQ-14`).

For positive endpoints the power-law integrals have closed forms in dimensions
two and four. For the substitution `t = log(1 / (μ r))`, assume `μ > 0`,
`0 < ε ≤ Λ` and `μ * Λ < 1`. The logarithm is then positive throughout
the interval. For `μ > 0` it vanishes at `1 / μ`, which belongs to the interval
when `ε ≤ 1 / μ ≤ Λ`. At `γ = 0` the logarithmic factor is identically one,
including at this point.

Fix a positive natural dimension `d`, real `c, γ`, and positive `μ, Λ` with
`μ * Λ < 1`. As `ε → 0⁺`, the product
`ε^d * (log(1 / (μ ε)))^γ * I_d(ε, Λ; c, μ, γ)` tends to `ω_d * c / d`.
With the surface factor used here the limit is `π c` in dimension two,
`π² c / 2` in dimension four and zero in other positive dimensions.

In dimension two, take `γ = 1` and fix `c, K, μ, Λ > 0` with `μ * Λ < 1`.
For every fixed real `c₀`, the integral eventually exceeds
`c₀ / (K² (log(1 / (μ ε)))² ε²)` as `ε → 0⁺`. The amplitude hypothesis
matters. With `c = 0`, `K = μ = c₀ = 1` and `Λ = 1/2`, the integral is zero
and the comparison term is positive for `0 < ε < 1/2`
(see `Audits.R002_27.zero_amplitude_fails_comparison`).

- **Inspire Key:** `Aguado:2005kp` (`hep-lat/0503015v2`)
- **LaTeX Sources:**
  - `main.tex:L192-L197` (`Aguado:2005kp#EQ-02`)
  - `main.tex:L313-L316` (`Aguado:2005kp#EQ-09`)
  - `main.tex:L318-L324` (`Aguado:2005kp#EQ-10`)
  - `main.tex:L365-L369` (`Aguado:2005kp#EQ-11`)
  - `main.tex:L387-L392` (`Aguado:2005kp#EQ-14`)
- **Assumptions:** `Aguado:2005kp#ASSUMP-07`, `#ASSUMP-09`, `#ASSUMP-11`
- **Validity Limits:** `Aguado:2005kp#LIMIT-04`, `#LIMIT-05`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-helium` | `effort: medium`
-/

noncomputable section

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_27

open Filter Topology MeasureTheory intervalIntegral
open scoped Real

/-- Surface area of the unit sphere `S^{d-1}` in dimensions `d = 2` and `d = 4`. -/
def sphereArea : ℕ → ℝ
  | 2 => 2 * π
  | 4 => 2 * π ^ 2
  | _ => 0

/-- Radial annulus integral for `F_0(x) = c |x|^{-2d} (log(1 / (μ |x|)))^{-γ}`:
`ω_d * ∫_{ε}^{Λ} c * r^{-d-1} * (log(1 / (μ * r)))^{-γ} dr`. -/
def radialAnnulusIntegral (d : ℕ) (c μ γ ε Λ : ℝ) : ℝ :=
  sphereArea d * ∫ r in ε..Λ, c * r ^ (-(d : ℝ) - 1) * (Real.log (1 / (μ * r))) ^ (-γ)

/-- For `0 < ε ≤ Λ` and `0 < μ`, `μ * Λ < 1` ensures
`log(1 / (μ * r)) > 0` everywhere on `[ε, Λ]`. -/
theorem log_inv_pos_on_Icc {μ ε Λ r : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (hμΛ : μ * Λ < 1)
    (hr : r ∈ Set.Icc ε Λ) :
    0 < Real.log (1 / (μ * r)) := by
  have hr_pos : 0 < r := lt_of_lt_of_le hε hr.1
  have hprod_pos : 0 < μ * r := mul_pos hμ hr_pos
  have hprod_lt : μ * r < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr.2 hμ.le) hμΛ
  exact Real.log_pos (one_lt_one_div hprod_pos hprod_lt)

/-- For `μ > 0`, when `μ * Λ ≥ 1` and `ε ≤ 1 / μ`, the point `r = 1 / μ`
lies in `[ε, Λ]` and the logarithmic factor `log(1 / (μ * r))` vanishes there. -/
theorem log_inv_vanishes_at_pole {μ ε Λ : ℝ} (hμ : 0 < μ) (hε : ε ≤ 1 / μ) (hΛ : 1 ≤ μ * Λ) :
    (1 / μ) ∈ Set.Icc ε Λ ∧ Real.log (1 / (μ * (1 / μ))) = 0 := by
  refine ⟨⟨hε, ?_⟩, ?_⟩
  · rw [div_le_iff₀ hμ]; linarith
  · simp [hμ.ne']

/-- For positive ε and Λ, the exact power-law radial annulus integral in `d = 2` (`γ = 0`; `Aguado:2005kp#EQ-02`). -/
theorem exact_powerlaw_2d {c μ ε Λ : ℝ} (hε : 0 < ε) (hΛ : 0 < Λ) :
    radialAnnulusIntegral 2 c μ 0 ε Λ = π * c * (ε ^ (-2 : ℝ) - Λ ^ (-2 : ℝ)) := by
  unfold radialAnnulusIntegral sphereArea
  have hsimp : ∀ r ∈ Set.uIcc ε Λ,
      c * r ^ (-(2 : ℝ) - 1) * (Real.log (1 / (μ * r))) ^ (-(0 : ℝ)) =
      c * r ^ (-3 : ℝ) := by
    intro r _
    norm_num
  have hcast : ∀ r ∈ Set.uIcc ε Λ,
      c * r ^ (-((2 : ℕ) : ℝ) - 1) * (Real.log (1 / (μ * r))) ^ (-(0 : ℝ)) =
      c * r ^ (-3 : ℝ) := by simpa using hsimp
  rw [intervalIntegral.integral_congr hcast, intervalIntegral.integral_const_mul]
  have hne : (0 : ℝ) ∉ Set.uIcc ε Λ := by
    intro h0
    rcases le_total ε Λ with hle | hle
    · rw [Set.uIcc_of_le hle] at h0; linarith [h0.1]
    · rw [Set.uIcc_of_ge hle] at h0; linarith [h0.1]
  rw [integral_rpow (Or.inr ⟨by norm_num, hne⟩)]
  norm_num
  ring

/-- For positive ε and Λ, the exact power-law radial annulus integral in `d = 4` (`γ = 0`; `Aguado:2005kp#EQ-11`). -/
theorem exact_powerlaw_4d {c μ ε Λ : ℝ} (hε : 0 < ε) (hΛ : 0 < Λ) :
    radialAnnulusIntegral 4 c μ 0 ε Λ = (π ^ 2 * c / 2) * (ε ^ (-4 : ℝ) - Λ ^ (-4 : ℝ)) := by
  unfold radialAnnulusIntegral sphereArea
  have hsimp : ∀ r ∈ Set.uIcc ε Λ,
      c * r ^ (-(4 : ℝ) - 1) * (Real.log (1 / (μ * r))) ^ (-(0 : ℝ)) =
      c * r ^ (-5 : ℝ) := by
    intro r _
    norm_num
  have hcast : ∀ r ∈ Set.uIcc ε Λ,
      c * r ^ (-((4 : ℕ) : ℝ) - 1) * (Real.log (1 / (μ * r))) ^ (-(0 : ℝ)) =
      c * r ^ (-5 : ℝ) := by simpa using hsimp
  rw [intervalIntegral.integral_congr hcast, intervalIntegral.integral_const_mul]
  have hne : (0 : ℝ) ∉ Set.uIcc ε Λ := by
    intro h0
    rcases le_total ε Λ with hle | hle
    · rw [Set.uIcc_of_le hle] at h0; linarith [h0.1]
    · rw [Set.uIcc_of_ge hle] at h0; linarith [h0.1]
  rw [integral_rpow (Or.inr ⟨by norm_num, hne⟩)]
  norm_num
  ring

/-- General exponential-log integral: for `0 < a ≤ b` and real `d, γ`,
`∫_{t=a}^b exp(d * t) * t^{-γ} dt` satisfies integration by parts:
`d * ∫_a^b e^{dt} t^{-γ} = e^{db} b^{-γ} - e^{da} a^{-γ} + γ ∫_a^b e^{dt} t^{-γ-1}`. -/
theorem ibp_exp_rpow {d γ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    d * ∫ t in a..b, Real.exp (d * t) * t ^ (-γ) =
      Real.exp (d * b) * b ^ (-γ) - Real.exp (d * a) * a ^ (-γ) +
      γ * ∫ t in a..b, Real.exp (d * t) * t ^ (-γ - 1) := by
  have hu : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x => Real.exp (d * x) * x ^ (-γ))
        (d * Real.exp (d * t) * t ^ (-γ) - γ * Real.exp (d * t) * t ^ (-γ - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 : HasDerivAt (fun x => Real.exp (d * x)) (Real.exp (d * t) * d) t := by
      have hlin : HasDerivAt (fun x : ℝ => d * x) d t := by
        simpa using (hasDerivAt_id t).const_mul d
      exact (Real.hasDerivAt_exp (d * t)).comp t hlin
    have h2 : HasDerivAt (fun x => x ^ (-γ)) ((-γ) * t ^ (-γ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hcont1 : ContinuousOn (fun t => d * Real.exp (d * t) * t ^ (-γ)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine (continuousOn_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul ?_
    exact continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le ha ht.1).ne'
  have hcont2 : ContinuousOn (fun t => γ * Real.exp (d * t) * t ^ (-γ - 1)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine (continuousOn_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul ?_
    exact continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le ha ht.1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hu
    (hcont1.sub hcont2).intervalIntegrable
  rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
  have hpull1 : ∫ t in a..b, d * Real.exp (d * t) * t ^ (-γ) =
      d * ∫ t in a..b, Real.exp (d * t) * t ^ (-γ) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  have hpull2 : ∫ t in a..b, γ * Real.exp (d * t) * t ^ (-γ - 1) =
      γ * ∫ t in a..b, Real.exp (d * t) * t ^ (-γ - 1) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  rw [hpull1, hpull2] at hftc
  linarith

/-- For `μ > 0`, `0 < ε ≤ Λ` and `μ * Λ < 1`, the substitution
`t = log(1 / (μ * r))` turns the radial annulus integral
into `ω_d * c * μ^d * ∫_{log(1/(μΛ))}^{log(1/(με))} exp(d * t) * t^{-γ} dt`. -/
theorem radialAnnulusIntegral_eq_exp_rpow (d : ℕ) {c μ γ ε Λ : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hεΛ : ε ≤ Λ) (hμΛ : μ * Λ < 1) :
    radialAnnulusIntegral d c μ γ ε Λ =
      sphereArea d * c * μ ^ (d : ℝ) *
      ∫ t in Real.log (1 / (μ * Λ))..Real.log (1 / (μ * ε)),
        Real.exp ((d : ℝ) * t) * t ^ (-γ) := by
  let g : ℝ → ℝ := fun r => Real.log (1 / (μ * r))
  have hg_deriv : ∀ r ∈ Set.uIcc ε Λ, HasDerivAt g (-(1 / r)) r := by
    intro r hr
    rw [Set.uIcc_of_le hεΛ] at hr
    have hr_pos : 0 < r := lt_of_lt_of_le hε hr.1
    have hmul : HasDerivAt (fun x => μ * x) μ r := by
      simpa using (hasDerivAt_id r).const_mul μ
    have hdiv : HasDerivAt (fun x => 1 / (μ * x)) (-(μ / (μ * r) ^ 2)) r := by
      have hi : HasDerivAt (fun x => (μ * x)⁻¹) (-μ / (μ * r) ^ 2) r :=
        hmul.inv (mul_pos hμ hr_pos).ne'
      have hfn : (fun x : ℝ => 1 / (μ * x)) = fun x => (μ * x)⁻¹ := by
        funext x; exact one_div _
      rw [hfn]
      exact hi.congr_deriv (by ring)
    have hlog := hdiv.log (one_div_pos.mpr (mul_pos hμ hr_pos)).ne'
    refine hlog.congr_deriv ?_
    field_simp [hμ.ne', hr_pos.ne']
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (g := fun t => Real.exp ((d : ℝ) * t) * t ^ (-γ))
    (f := g) (f' := fun r => -(1 / r))
    hg_deriv
    (by
      rw [Set.uIcc_of_le hεΛ]
      exact (continuousOn_const.div continuousOn_id fun r hr =>
        (lt_of_lt_of_le hε hr.1).ne').neg)
    (by
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
      refine continuousOn_id.rpow_const fun t ht => Or.inl ?_
      rw [Set.mem_image] at ht
      obtain ⟨r, hr, rfl⟩ := ht
      rw [Set.uIcc_of_le hεΛ] at hr
      exact (log_inv_pos_on_Icc hμ hε hμΛ hr).ne')
  have hpoint : ∀ r ∈ Set.uIcc ε Λ,
      c * r ^ (-(d : ℝ) - 1) * (g r) ^ (-γ) =
      -(c * μ ^ (d : ℝ)) * (Real.exp ((d : ℝ) * g r) * (g r) ^ (-γ) * (-(1 / r))) := by
    intro r hr
    rw [Set.uIcc_of_le hεΛ] at hr
    have hr_pos : 0 < r := lt_of_lt_of_le hε hr.1
    have hmr_pos : 0 < μ * r := mul_pos hμ hr_pos
    have hexp : Real.exp ((d : ℝ) * g r) = (μ * r) ^ (-(d : ℝ)) := by
      dsimp only [g]
      rw [mul_comm, Real.exp_mul, Real.exp_log (one_div_pos.mpr hmr_pos),
        one_div, Real.inv_rpow hmr_pos.le, Real.rpow_neg hmr_pos.le]
    rw [hexp, Real.mul_rpow hμ.le hr_pos.le]
    have hμpow : μ ^ (d : ℝ) * μ ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_add hμ]; simp
    have hrpow : r ^ (-(d : ℝ)) * r⁻¹ = r ^ (-(d : ℝ) - 1) := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr_pos]; rfl
    calc c * r ^ (-(d : ℝ) - 1) * (g r) ^ (-γ)
        = c * (μ ^ (d : ℝ) * μ ^ (-(d : ℝ))) * (r ^ (-(d : ℝ)) * r⁻¹) * (g r) ^ (-γ) := by
            rw [hμpow, mul_one, hrpow]
      _ = -(c * μ ^ (d : ℝ)) * (μ ^ (-(d : ℝ)) * r ^ (-(d : ℝ)) * (g r) ^ (-γ) * (-(1 / r))) := by
            rw [one_div]; ring
  unfold radialAnnulusIntegral
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_const_mul]
  change sphereArea d * (-(c * μ ^ (d : ℝ)) *
      ∫ x in ε..Λ, ((fun t => Real.exp ((d : ℝ) * t) * t ^ (-γ)) ∘ g) x * -(1 / x)) = _
  rw [hsub, intervalIntegral.integral_symm]
  ring

/-- Core asymptotic lemma: for any `d > 0`, `a > 0`, and `γ : ℝ`,
`(∫_a^b e^{dt} t^{-γ} dt) / (e^{db} b^{-γ} / d) → 1` as `b → +∞`. -/
theorem tendsto_exp_rpow_integral_div (d γ a : ℝ) (hd : 0 < d) (ha : 0 < a) :
    Tendsto (fun b : ℝ =>
      (∫ t in a..b, Real.exp (d * t) * t ^ (-γ)) / (Real.exp (d * b) * b ^ (-γ) / d))
      atTop (𝓝 1) := by
  have h1 : ∀ᶠ b in atTop,
      (∫ t in a..b, Real.exp (d * t) * t ^ (-γ)) / (Real.exp (d * b) * b ^ (-γ) / d) =
      1 - (Real.exp (d * a) * a ^ (-γ)) / (Real.exp (d * b) * b ^ (-γ)) +
      γ * (∫ t in a..b, Real.exp (d * t) * t ^ (-γ - 1)) / (Real.exp (d * b) * b ^ (-γ)) := by
    filter_upwards [eventually_ge_atTop a] with b hb
    have hb_pos : 0 < b := lt_of_lt_of_le ha hb
    have hden_pos : 0 < Real.exp (d * b) * b ^ (-γ) :=
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hb_pos _)
    have hibp := ibp_exp_rpow (d := d) (γ := γ) ha hb
    field_simp [hd.ne', hden_pos.ne']
    linarith
  rw [tendsto_congr' h1]
  have hterm1 : Tendsto (fun b : ℝ =>
      (Real.exp (d * a) * a ^ (-γ)) / (Real.exp (d * b) * b ^ (-γ))) atTop (𝓝 0) := by
    have hinf : Tendsto (fun b : ℝ => Real.exp (d * b) * b ^ (-γ)) atTop atTop := by
      have hre : (fun b : ℝ => Real.exp (d * b) * b ^ (-γ)) =ᶠ[atTop]
          fun b => (Real.exp (d * b) / b ^ γ) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
        rw [Real.rpow_neg hb.le, div_eq_mul_inv]
      rw [tendsto_congr' hre]
      have h0 : Tendsto (fun x : ℝ => Real.exp x / x ^ γ) atTop atTop :=
        tendsto_exp_div_rpow_atTop γ
      have hmul : Tendsto (fun b : ℝ => d * b) atTop atTop :=
        tendsto_id.const_mul_atTop hd
      have hcomp := h0.comp hmul
      have hscale : (fun b : ℝ => Real.exp (d * b) / b ^ γ) =ᶠ[atTop]
          fun b => d ^ γ * (Real.exp (d * b) / (d * b) ^ γ) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
        rw [Real.mul_rpow hd.le hb.le]
        have : d ^ γ ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
        field_simp [this]
      rw [tendsto_congr' hscale]
      exact hcomp.const_mul_atTop (Real.rpow_pos_of_pos hd _)
    exact tendsto_const_nhds.div_atTop hinf
  have hterm2 : Tendsto (fun b : ℝ =>
      (∫ t in a..b, Real.exp (d * t) * t ^ (-γ - 1)) / (Real.exp (d * b) * b ^ (-γ)))
      atTop (𝓝 0) := by
    let p : ℝ := -γ - 1
    let C1 : ℝ := max (a ^ p) 1
    let K1 : ℝ := max 0 p
    let C2 : ℝ := max ((2 : ℝ) ^ γ) 1
    have hK1 : 0 ≤ K1 := le_max_left _ _
    have hleft_tendsto : Tendsto (fun b : ℝ =>
        (C1 / 2) * b ^ (1 + K1 + γ) / Real.exp ((d / 2) * b)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => x ^ (1 + K1 + γ) / Real.exp x) atTop (𝓝 0) := by
        have hi := (tendsto_exp_div_rpow_atTop (1 + K1 + γ)).inv_tendsto_atTop
        exact hi.congr fun x => by simp [inv_div]
      have hcomp := h0.comp (tendsto_id.const_mul_atTop (half_pos hd))
      have hscale : (fun b : ℝ => (C1 / 2) * b ^ (1 + K1 + γ) / Real.exp ((d / 2) * b)) =ᶠ[atTop]
          fun b => ((C1 / 2) / (d / 2) ^ (1 + K1 + γ)) *
            (((d / 2) * b) ^ (1 + K1 + γ) / Real.exp ((d / 2) * b)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
        rw [Real.mul_rpow (half_pos hd).le hb.le]
        have hd2 : (d / 2) ^ (1 + K1 + γ) ≠ 0 := (Real.rpow_pos_of_pos (half_pos hd) _).ne'
        field_simp [hd2]
      rw [tendsto_congr' hscale]
      simpa using hcomp.const_mul ((C1 / 2) / (d / 2) ^ (1 + K1 + γ))
    have hright_tendsto : Tendsto (fun b : ℝ => (2 * C2 / d) / b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hupper_tendsto : Tendsto (fun b : ℝ =>
        (C1 / 2) * b ^ (1 + K1 + γ) / Real.exp ((d / 2) * b) + (2 * C2 / d) / b)
        atTop (𝓝 0) := by
      simpa using hleft_tendsto.add hright_tendsto
    refine squeeze_zero' ?_ ?_ hupper_tendsto
    · filter_upwards [eventually_ge_atTop a] with b hb
      have hb_pos : 0 < b := lt_of_lt_of_le ha hb
      refine div_nonneg ?_ (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hb_pos _)).le
      exact intervalIntegral.integral_nonneg hb fun t ht =>
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_trans ha.le ht.1) _)
    · filter_upwards [eventually_ge_atTop (max (2 * a) 2)] with b hb
      have hba : 2 * a ≤ b := le_trans (le_max_left _ _) hb
      have hb2 : 2 ≤ b := le_trans (le_max_right _ _) hb
      have hb_pos : 0 < b := by linarith
      have hbhalf_pos : 0 < b / 2 := by linarith
      have hab2 : a ≤ b / 2 := by linarith
      have hb2b : b / 2 ≤ b := by linarith
      have hcont : ContinuousOn (fun t => Real.exp (d * t) * t ^ p) (Set.Icc a b) := by
        refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
        exact continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le ha ht.1).ne'
      have hsplit : ∫ t in a..b, Real.exp (d * t) * t ^ p =
          (∫ t in a..(b / 2), Real.exp (d * t) * t ^ p) +
          (∫ t in (b / 2)..b, Real.exp (d * t) * t ^ p) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.mono (by rw [Set.uIcc_of_le hab2]; exact Set.Icc_subset_Icc le_rfl hb2b)).intervalIntegrable
          (hcont.mono (by rw [Set.uIcc_of_le hb2b]; exact Set.Icc_subset_Icc hab2 le_rfl)).intervalIntegrable).symm
      have hI1 : ∫ t in a..(b / 2), Real.exp (d * t) * t ^ p ≤
          (b / 2) * (Real.exp (d * (b / 2)) * (C1 * b ^ K1)) := by
        have hle_const : ∀ t ∈ Set.Icc a (b / 2),
            Real.exp (d * t) * t ^ p ≤ Real.exp (d * (b / 2)) * (C1 * b ^ K1) := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
          have hexp_le : Real.exp (d * t) ≤ Real.exp (d * (b / 2)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hd.le)
          have htp_le : t ^ p ≤ C1 * b ^ K1 := by
            by_cases hp : 0 ≤ p
            · have h1 : t ^ p ≤ b ^ p :=
                Real.rpow_le_rpow ht_pos.le (le_trans ht.2 hb2b) hp
              have h2 : b ^ p ≤ b ^ K1 :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right 0 p)
              have hC1 : 1 ≤ C1 := le_max_right _ _
              nlinarith [Real.rpow_pos_of_pos hb_pos K1]
            · push Not at hp
              have h1 : t ^ p ≤ a ^ p :=
                Real.rpow_le_rpow_of_nonpos ha ht.1 hp.le
              have h2 : a ^ p ≤ C1 := le_max_left _ _
              have hbK1 : 1 ≤ b ^ K1 := Real.one_le_rpow (by linarith) hK1
              have hC1_nn : 0 ≤ C1 := le_trans (by norm_num) (le_max_right _ _)
              nlinarith
          exact mul_le_mul hexp_le htp_le (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le
        have hconst_int : ∫ _ in a..(b / 2), Real.exp (d * (b / 2)) * (C1 * b ^ K1) =
            (b / 2 - a) * (Real.exp (d * (b / 2)) * (C1 * b ^ K1)) := by
          simp; ring
        calc ∫ t in a..(b / 2), Real.exp (d * t) * t ^ p
            ≤ ∫ _ in a..(b / 2), Real.exp (d * (b / 2)) * (C1 * b ^ K1) :=
              intervalIntegral.integral_mono_on hab2
                (hcont.mono (by rw [Set.uIcc_of_le hab2]; exact Set.Icc_subset_Icc le_rfl hb2b)).intervalIntegrable
                intervalIntegrable_const hle_const
          _ = (b / 2 - a) * (Real.exp (d * (b / 2)) * (C1 * b ^ K1)) := hconst_int
          _ ≤ (b / 2) * (Real.exp (d * (b / 2)) * (C1 * b ^ K1)) := by
              gcongr; linarith
      have hI2 : ∫ t in (b / 2)..b, Real.exp (d * t) * t ^ p ≤
          (2 * C2 / b) * b ^ (-γ) * (Real.exp (d * b) / d) := by
        have hpt : ∀ t ∈ Set.Icc (b / 2) b,
            Real.exp (d * t) * t ^ p ≤ ((2 * C2 / b) * b ^ (-γ)) * Real.exp (d * t) := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hbhalf_pos ht.1
          have htinv : t⁻¹ ≤ 2 / b := by
            rw [inv_eq_one_div]
            exact (div_le_div_iff₀ ht_pos hb_pos).mpr (by linarith [ht.1])
          have htγ : t ^ (-γ) ≤ C2 * b ^ (-γ) := by
            by_cases hγ : 0 ≤ -γ
            · have h1 : t ^ (-γ) ≤ b ^ (-γ) := Real.rpow_le_rpow ht_pos.le ht.2 hγ
              have hC2 : 1 ≤ C2 := le_max_right _ _
              nlinarith [Real.rpow_pos_of_pos hb_pos (-γ)]
            · push Not at hγ
              have h1 : t ^ (-γ) ≤ (b / 2) ^ (-γ) :=
                Real.rpow_le_rpow_of_nonpos hbhalf_pos ht.1 hγ.le
              have h2 : (b / 2) ^ (-γ) = (2 : ℝ) ^ γ * b ^ (-γ) := by
                rw [div_eq_mul_inv, Real.mul_rpow hb_pos.le (by norm_num),
                  Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
              rw [h2] at h1
              have hC2 : (2 : ℝ) ^ γ ≤ C2 := le_max_left _ _
              exact le_trans h1 (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hb_pos.le _))
          have htp_eq : t ^ p = t⁻¹ * t ^ (-γ) := by
            rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]; dsimp [p]; ring_nf
          rw [htp_eq]
          have hprod : t⁻¹ * t ^ (-γ) ≤ (2 * C2 / b) * b ^ (-γ) := by
            calc t⁻¹ * t ^ (-γ)
                ≤ (2 / b) * (C2 * b ^ (-γ)) :=
                  mul_le_mul htinv htγ (Real.rpow_nonneg ht_pos.le _) (by positivity)
              _ = (2 * C2 / b) * b ^ (-γ) := by ring
          nlinarith [Real.exp_pos (d * t)]
        have hexp_int : ∫ t in (b / 2)..b, Real.exp (d * t) =
            (Real.exp (d * b) - Real.exp (d * (b / 2))) / d := by
          have hd_f : ∀ t ∈ Set.uIcc (b / 2) b,
              HasDerivAt (fun x => Real.exp (d * x) / d) (Real.exp (d * t)) t := by
            intro t _
            have h1 : HasDerivAt (fun x => Real.exp (d * x)) (Real.exp (d * t) * d) t := by
              have hlin : HasDerivAt (fun x : ℝ => d * x) d t := by
                simpa using (hasDerivAt_id t).const_mul d
              exact (Real.hasDerivAt_exp (d * t)).comp t hlin
            exact (h1.div_const d).congr_deriv (mul_div_cancel_right₀ _ hd.ne')
          have hci : IntervalIntegrable (fun t => Real.exp (d * t)) volume (b / 2) b :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_f hci
          rw [hftc, sub_div]
        calc ∫ t in (b / 2)..b, Real.exp (d * t) * t ^ p
            ≤ ∫ t in (b / 2)..b, ((2 * C2 / b) * b ^ (-γ)) * Real.exp (d * t) :=
              intervalIntegral.integral_mono_on hb2b
                (hcont.mono (by rw [Set.uIcc_of_le hb2b]; exact Set.Icc_subset_Icc hab2 le_rfl)).intervalIntegrable
                (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable _ _)
                hpt
          _ = ((2 * C2 / b) * b ^ (-γ)) * ∫ t in (b / 2)..b, Real.exp (d * t) :=
              intervalIntegral.integral_const_mul _ _
          _ = ((2 * C2 / b) * b ^ (-γ)) * ((Real.exp (d * b) - Real.exp (d * (b / 2))) / d) := by
              rw [hexp_int]
          _ ≤ (2 * C2 / b) * b ^ (-γ) * (Real.exp (d * b) / d) := by
              have hC2_nn : 0 ≤ C2 := le_trans (by norm_num) (le_max_right _ _)
              have hfac_nn : 0 ≤ (2 * C2 / b) * b ^ (-γ) := by positivity
              apply mul_le_mul_of_nonneg_left _ hfac_nn
              apply div_le_div_of_nonneg_right _ hd.le
              linarith [Real.exp_pos (d * (b / 2))]
      have hden_pos : 0 < Real.exp (d * b) * b ^ (-γ) :=
        mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hb_pos _)
      rw [hsplit, add_div]
      apply add_le_add
      · calc (∫ t in a..(b / 2), Real.exp (d * t) * t ^ p) / (Real.exp (d * b) * b ^ (-γ))
            ≤ ((b / 2) * (Real.exp (d * (b / 2)) * (C1 * b ^ K1))) /
              (Real.exp (d * b) * b ^ (-γ)) := div_le_div_of_nonneg_right hI1 hden_pos.le
          _ = (C1 / 2) * b ^ (1 + K1 + γ) / Real.exp ((d / 2) * b) := by
              have hexp_eq : Real.exp (d * b) = Real.exp (d * (b / 2)) * Real.exp ((d / 2) * b) := by
                rw [← Real.exp_add]; congr 1; ring
              have hpow_eq : b * b ^ K1 / b ^ (-γ) = b ^ (1 + K1 + γ) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg hb_pos.le, neg_neg,
                  ← Real.rpow_one_add' hb_pos.le (by linarith)]
                · rw [← Real.rpow_add hb_pos]
              rw [hexp_eq]
              have he1 : Real.exp (d * (b / 2)) ≠ 0 := (Real.exp_pos _).ne'
              have he2 : Real.exp ((d / 2) * b) ≠ 0 := (Real.exp_pos _).ne'
              have hbγ : b ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
              calc (b / 2) * (Real.exp (d * (b / 2)) * (C1 * b ^ K1)) /
                    (Real.exp (d * (b / 2)) * Real.exp ((d / 2) * b) * b ^ (-γ))
                  = (C1 / 2) * (b * b ^ K1 / b ^ (-γ)) / Real.exp ((d / 2) * b) := by
                      field_simp [he1, he2, hbγ]
                _ = (C1 / 2) * b ^ (1 + K1 + γ) / Real.exp ((d / 2) * b) := by
                      rw [hpow_eq]
      · calc (∫ t in (b / 2)..b, Real.exp (d * t) * t ^ p) / (Real.exp (d * b) * b ^ (-γ))
            ≤ ((2 * C2 / b) * b ^ (-γ) * (Real.exp (d * b) / d)) /
              (Real.exp (d * b) * b ^ (-γ)) := div_le_div_of_nonneg_right hI2 hden_pos.le
          _ = (2 * C2 / d) / b := by
              have he : Real.exp (d * b) ≠ 0 := (Real.exp_pos _).ne'
              have hbγ : b ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
              field_simp [he, hbγ, hd.ne', hb_pos.ne']
  have hsum : Tendsto (fun b : ℝ =>
      1 - (Real.exp (d * a) * a ^ (-γ)) / (Real.exp (d * b) * b ^ (-γ)) +
      γ * ((∫ t in a..b, Real.exp (d * t) * t ^ (-γ - 1)) / (Real.exp (d * b) * b ^ (-γ))))
      atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hterm1).add (hterm2.const_mul γ)
    simpa using this
  exact hsum.congr fun b => by rw [← mul_div_assoc]

theorem tendsto_log_one_div_mul_atTop {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun ε : ℝ => Real.log (1 / (μ * ε))) (𝓝[>] 0) atTop := by
  have hmul : Tendsto (fun ε : ℝ => μ * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have h0 : Tendsto (fun ε : ℝ => μ * ε) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul μ
        exact h0.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ε hε => mul_pos hμ hε)
  have hinv : Tendsto (fun ε : ℝ => 1 / (μ * ε)) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hmul).congr fun ε => by simp [one_div]
  exact Real.tendsto_log_atTop.comp hinv

/-- Fix positive natural `d`, real `c, γ`, and positive `μ, Λ` with `μ * Λ < 1`.
As `ε → 0⁺`, `ε^d * (log(1 / (μ * ε)))^γ * I_d(ε, Λ; c, μ, γ) → ω_d * c / d`. -/
theorem tendsto_radialAnnulus_asymptotic (d : ℕ) (hd : 0 < d) {c μ γ Λ : ℝ}
    (hμ : 0 < μ) (hΛ : 0 < Λ) (hμΛ : μ * Λ < 1) :
    Tendsto (fun ε : ℝ =>
      ε ^ (d : ℝ) * (Real.log (1 / (μ * ε))) ^ γ * radialAnnulusIntegral d c μ γ ε Λ)
      (𝓝[>] 0) (𝓝 (sphereArea d * c / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let a := Real.log (1 / (μ * Λ))
  have ha_pos : 0 < a := log_inv_pos_on_Icc hμ hΛ hμΛ ⟨le_rfl, le_rfl⟩
  have hL_tendsto : Tendsto (fun ε : ℝ => Real.log (1 / (μ * ε))) (𝓝[>] 0) atTop :=
    tendsto_log_one_div_mul_atTop hμ
  have hmain := ((tendsto_exp_rpow_integral_div (d : ℝ) γ a hd_pos ha_pos).comp hL_tendsto).const_mul
    (sphereArea d * c / (d : ℝ))
  have hcongr : (fun ε : ℝ =>
      ε ^ (d : ℝ) * (Real.log (1 / (μ * ε))) ^ γ * radialAnnulusIntegral d c μ γ ε Λ) =ᶠ[𝓝[>] 0]
      fun ε => (sphereArea d * c / (d : ℝ)) *
        ((∫ t in a..Real.log (1 / (μ * ε)), Real.exp ((d : ℝ) * t) * t ^ (-γ)) /
         (Real.exp ((d : ℝ) * Real.log (1 / (μ * ε))) * (Real.log (1 / (μ * ε))) ^ (-γ) / (d : ℝ))) := by
    filter_upwards [Ioo_mem_nhdsGT hΛ] with ε ⟨hε_pos, hε_lt⟩
    rw [radialAnnulusIntegral_eq_exp_rpow d hμ hε_pos hε_lt.le hμΛ]
    have hL_pos : 0 < Real.log (1 / (μ * ε)) := log_inv_pos_on_Icc hμ hε_pos hμΛ ⟨le_rfl, hε_lt.le⟩
    have hexp : Real.exp ((d : ℝ) * Real.log (1 / (μ * ε))) = (μ * ε) ^ (-(d : ℝ)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (one_div_pos.mpr (mul_pos hμ hε_pos)),
        one_div, Real.inv_rpow (mul_pos hμ hε_pos).le, Real.rpow_neg (mul_pos hμ hε_pos).le]
    rw [hexp, Real.mul_rpow hμ.le hε_pos.le, Real.rpow_neg hL_pos.le]
    have hεd : ε ^ (d : ℝ) * ε ^ (-(d : ℝ)) = 1 := by rw [← Real.rpow_add hε_pos]; simp
    have hμd : μ ^ (d : ℝ) * μ ^ (-(d : ℝ)) = 1 := by rw [← Real.rpow_add hμ]; simp
    have hLne : (Real.log (1 / (μ * ε))) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
    have hμne : μ ^ (-(d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
    have hεne : ε ^ (-(d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hε_pos _).ne'
    have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp [hdne, hLne, hμne, hεne]
    linear_combination
      sphereArea d * c * (∫ t in a..Real.log (1 / (μ * ε)), Real.exp ((d : ℝ) * t) * t ^ (-γ)) *
      (μ ^ (d : ℝ) * μ ^ (-(d : ℝ)) * hεd + hμd)
  simpa using hmain.congr' hcongr.symm

/-- `Aguado:2005kp#EQ-10` specialization for `d = 2`, `γ = 2`.
Fix real `c` and positive `μ, Λ` with `μ * Λ < 1`. As `ε → 0⁺`,
`ε² (log(1 / (μ ε)))² I_2(ε, Λ; c, μ, 2) → π c`. -/
theorem tendsto_2d_log2 {c μ Λ : ℝ} (hμ : 0 < μ) (hΛ : 0 < Λ) (hμΛ : μ * Λ < 1) :
    Tendsto (fun ε : ℝ =>
      ε ^ (2 : ℝ) * (Real.log (1 / (μ * ε))) ^ (2 : ℝ) * radialAnnulusIntegral 2 c μ 2 ε Λ)
      (𝓝[>] 0) (𝓝 (π * c)) := by
  have h := tendsto_radialAnnulus_asymptotic 2 (by decide) (c := c) (γ := 2) hμ hΛ hμΛ
  have hlim : sphereArea 2 * c / ((2 : ℕ) : ℝ) = π * c := by
    simp [sphereArea]; ring
  have hfun : (fun ε : ℝ =>
      ε ^ (2 : ℝ) * (Real.log (1 / (μ * ε))) ^ (2 : ℝ) * radialAnnulusIntegral 2 c μ 2 ε Λ) =
      fun ε : ℝ =>
      ε ^ ((2 : ℕ) : ℝ) * (Real.log (1 / (μ * ε))) ^ (2 : ℝ) * radialAnnulusIntegral 2 c μ 2 ε Λ := by
    ext ε; norm_num
  rw [hfun, ← hlim]
  exact h

/-- `Aguado:2005kp#EQ-14` specialization for `d = 4`, `γ = 2`.
Fix real `c` and positive `μ, Λ` with `μ * Λ < 1`. As `ε → 0⁺`,
`ε⁴ (log(1 / (μ ε)))² I_4(ε, Λ; c, μ, 2) → π² c / 2`. -/
theorem tendsto_4d_log2 {c μ Λ : ℝ} (hμ : 0 < μ) (hΛ : 0 < Λ) (hμΛ : μ * Λ < 1) :
    Tendsto (fun ε : ℝ =>
      ε ^ (4 : ℝ) * (Real.log (1 / (μ * ε))) ^ (2 : ℝ) * radialAnnulusIntegral 4 c μ 2 ε Λ)
      (𝓝[>] 0) (𝓝 (π ^ 2 * c / 2)) := by
  have h := tendsto_radialAnnulus_asymptotic 4 (by decide) (c := c) (γ := 2) hμ hΛ hμΛ
  have hlim : sphereArea 4 * c / ((4 : ℕ) : ℝ) = π ^ 2 * c / 2 := by
    simp [sphereArea]; ring
  have hfun : (fun ε : ℝ =>
      ε ^ (4 : ℝ) * (Real.log (1 / (μ * ε))) ^ (2 : ℝ) * radialAnnulusIntegral 4 c μ 2 ε Λ) =
      fun ε : ℝ =>
      ε ^ ((4 : ℕ) : ℝ) * (Real.log (1 / (μ * ε))) ^ (2 : ℝ) * radialAnnulusIntegral 4 c μ 2 ε Λ := by
    ext ε; norm_num
  rw [hfun, ← hlim]
  exact h

/-- In dimension two with `γ = 1`, fix positive `c, K, μ, Λ` with `μ * Λ < 1`.
For any real `c₀`, the integral eventually strictly exceeds
`c₀ / (K² (log(1 / (μ ε)))² ε²)` as `ε → 0⁺`. -/
theorem log1_violates_beta2_bound {c c₀ K μ Λ : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hμ : 0 < μ) (hΛ : 0 < Λ) (hμΛ : μ * Λ < 1) :
    ∀ᶠ ε in 𝓝[>] 0,
      c₀ / (K ^ 2 * (Real.log (1 / (μ * ε))) ^ 2 * ε ^ 2) <
      radialAnnulusIntegral 2 c μ 1 ε Λ := by
  have h := tendsto_radialAnnulus_asymptotic 2 (by decide) (c := c) (γ := 1) hμ hΛ hμΛ
  have hlim_eq : sphereArea 2 * c / ((2 : ℕ) : ℝ) = π * c := by
    simp [sphereArea]; ring
  rw [hlim_eq] at h
  have hlim_pos : 0 < π * c := mul_pos Real.pi_pos hc
  have hA_pos : 0 < π * c / 2 := half_pos hlim_pos
  have hhalf : ∀ᶠ ε in 𝓝[>] 0,
      π * c / 2 <
      ε ^ (2 : ℝ) * (Real.log (1 / (μ * ε))) ^ (1 : ℝ) * radialAnnulusIntegral 2 c μ 1 ε Λ :=
    h.eventually (Ioi_mem_nhds (by linarith))
  have hL_tendsto : Tendsto (fun ε : ℝ => Real.log (1 / (μ * ε))) (𝓝[>] 0) atTop :=
    tendsto_log_one_div_mul_atTop hμ
  have hL_big : ∀ᶠ ε in 𝓝[>] 0,
      max 1 ((c₀ / K ^ 2) / (π * c / 2) + 1) < Real.log (1 / (μ * ε)) :=
    hL_tendsto.eventually (eventually_gt_atTop _)
  filter_upwards [hhalf, hL_big, Ioo_mem_nhdsGT hΛ] with ε h1 h2 ⟨hε_pos, _⟩
  have hL_pos : 0 < Real.log (1 / (μ * ε)) :=
    lt_trans (by norm_num) (lt_of_le_of_lt (le_max_left _ _) h2)
  have hB : (c₀ / K ^ 2) / (π * c / 2) < Real.log (1 / (μ * ε)) :=
    lt_of_le_of_lt (le_max_right _ _) h2 |> fun hlt => by linarith
  have hmulB : c₀ / K ^ 2 < Real.log (1 / (μ * ε)) * (π * c / 2) := (div_lt_iff₀ hA_pos).mp hB
  have hratio : c₀ / (K ^ 2 * Real.log (1 / (μ * ε))) < π * c / 2 := by
    rw [div_lt_iff₀ (mul_pos (sq_pos_of_pos hK) hL_pos)]
    have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK
    have := mul_lt_mul_of_pos_left hmulB hK2
    have hcancel : K ^ 2 * (c₀ / K ^ 2) = c₀ := mul_div_cancel₀ c₀ hK2.ne'
    linarith
  have hlt := lt_trans hratio h1
  rw [Real.rpow_one, Real.rpow_two] at hlt
  have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hden_pos : 0 < K ^ 2 * (Real.log (1 / (μ * ε))) ^ 2 * ε ^ 2 := by positivity
  rw [div_lt_iff₀ hden_pos]
  have hmul := mul_lt_mul_of_pos_left hlt (mul_pos hK2 hL_pos)
  have hcancel : (K ^ 2 * Real.log (1 / (μ * ε))) * (c₀ / (K ^ 2 * Real.log (1 / (μ * ε)))) = c₀ :=
    mul_div_cancel₀ c₀ (mul_pos hK2 hL_pos).ne'
  linarith

def eq10_provenance : ProvenanceRecord where
  registryId := "Aguado:2005kp#EQ-10"
  leanDecl := "LeanHEP.Topics.ContinuumQCD.Extensions.T002_27.tendsto_2d_log2"
  kind := .equation
  source := {
    inspireKey := "Aguado:2005kp"
    arxivEprint := "hep-lat/0503015v2"
    file := "main.tex"
    lineStart := 318
    lineEnd := 324
  }
  assumptions := ["Aguado:2005kp#ASSUMP-07", "Aguado:2005kp#ASSUMP-09"]
  validityLimits := ["Aguado:2005kp#LIMIT-04", "Aguado:2005kp#LIMIT-05"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-helium"
    reasoningEffort := .medium
  }

def eq14_provenance : ProvenanceRecord where
  registryId := "Aguado:2005kp#EQ-14"
  leanDecl := "LeanHEP.Topics.ContinuumQCD.Extensions.T002_27.tendsto_4d_log2"
  kind := .equation
  source := {
    inspireKey := "Aguado:2005kp"
    arxivEprint := "hep-lat/0503015v2"
    file := "main.tex"
    lineStart := 387
    lineEnd := 392
  }
  assumptions := ["Aguado:2005kp#ASSUMP-11"]
  validityLimits := ["Aguado:2005kp#LIMIT-05"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-helium"
    reasoningEffort := .medium
  }

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_27
