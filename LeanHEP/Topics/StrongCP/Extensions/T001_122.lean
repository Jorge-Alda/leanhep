import LeanHEP.Topics.StrongCP.Extensions.T001_120

/-!
# Fixed endpoints and periodic fluctuations on a time interval

Ai:2025quf, clearingcomment.tex L114 and L148–164 (EQ-01 and EQ-02).
Translate [−β/2,β/2] to [0,β]. L148 specifies the two endpoint values.
The affine path carries their displacement d. Its centered fluctuations
vanish at both ends. The sine expansion implements this constraint.
For comparison we also use the periodic modes of T001-120, which omit
the constant mode but do not pin the initial value.

For m, β > 0, both covariances include the factor 1/(4π²). Their limiting mixed
derivatives agree on rectangles inside the square. A slice at a
boundary insertion is a different question. The one-variable tests
and windows below use the symmetric periodic cutoff. No path measure
or average over winding sectors is constructed here.

Signed by @philip-soerensen-physics | GPT-6.3-Astra | ultra
-/

open Filter MeasureTheory Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.Extensions.T001_120
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_122

/-- Differentiate the centered covariance in its first time variable. -/
def firstMode (m β : ℝ) (N : ℕ) (t u : ℝ) :=
  ∑ k ∈ Finset.range N, modeVariance m β k / (4 * Real.pi ^ 2) *
    ((-frequency β k * Real.sin (frequency β k * t)) * Real.cos (frequency β k * u) +
     (frequency β k * Real.cos (frequency β k * t)) * Real.sin (frequency β k * u))

theorem first_derivative (m β : ℝ) (N : ℕ) (t u : ℝ) :
    HasDerivAt (fun s => modePosition m β N s u) (firstMode m β N t u) t := by
  unfold modePosition firstMode
  apply HasDerivAt.fun_sum
  intro k _
  have h := (hasDerivAt_id' t).const_mul (frequency β k)
  apply HasDerivAt.const_mul
  apply HasDerivAt.add
  · apply HasDerivAt.mul_const
    convert h.cos using 1 <;> first | rfl | ring
  · apply HasDerivAt.mul_const
    convert h.sin using 1 <;> first | rfl | ring

/-- The deterministic drift contributes separately to the uncentered second moment. -/
theorem mixed_derivative (m β d : ℝ) (N : ℕ) (t u : ℝ) :
    HasDerivAt (fun v => deriv (fun s => modePosition m β N s v) t)
      (modeVelocity m β d N t u - (d / β) ^ 2 / (4 * Real.pi ^ 2)) u := by
  simp_rw [(first_derivative m β N t _).deriv, modeVelocity, add_sub_cancel_left]
  unfold firstMode
  apply HasDerivAt.fun_sum
  intro k _
  have h := (hasDerivAt_id' u).const_mul (frequency β k)
  apply HasDerivAt.const_mul
  apply HasDerivAt.add
  · apply HasDerivAt.const_mul
    convert h.cos using 1 <;> first | rfl | ring
  · apply HasDerivAt.const_mul
    convert h.sin using 1 <;> first | rfl | ring

theorem kernel_periodic (N : ℕ) : Function.Periodic (kernel N) 1 := by
  intro x
  unfold kernel
  refine congrArg (fun z : ℝ => 1 + 2 * z) ?_
  apply Finset.sum_congr rfl
  intro k _
  rw [show 2 * Real.pi * ((k:ℝ)+1) * (x+1) =
    2 * Real.pi * ((k:ℝ)+1) * x + ((k+1:ℕ):ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_nat_mul_two_pi]

theorem velocity_periodic {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d u : ℝ) (N : ℕ) :
    Function.Periodic (fun t => modeVelocity m β d N t u) β := by
  intro t
  simp only [modeVelocity_eq hm hβ, density]
  rw [show (t + β - u) / β = (t-u)/β + 1 by field_simp; ring, kernel_periodic N]

theorem coincident {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d t u : ℝ)
    (k : ℤ) (hk : t - u = k * β) :
    Tendsto (fun N => modeVelocity m β d N t u) atTop atTop := by
  have he (N : ℕ) : modeVelocity m β d N t u = density m β d N 0 / β := by
    rw [show t = u + k * β by linarith]
    have h := (velocity_periodic hm hβ d u N).int_mul k u
    exact h.trans (by rw [modeVelocity_eq hm hβ, sub_self, zero_div])
  simp_rw [he]
  exact (density_contact hm β d).atTop_div_const hβ

theorem period_integral {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d a u : ℝ) (N : ℕ) :
    (∫ t in a..a+β, modeVelocity m β d N t u) =
      RotorWindow.integral m β d 0 (-β/2) (β/2) := by
  have h (t : ℝ) : modeVelocity m β d N t u = modeVelocity m β d N (t-u) 0 := by
    simp only [modeVelocity_eq hm hβ, sub_zero]
  rw [RotorWindow.full_window _ _ _ hm hβ, ← physical_period hm hβ d N]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_sub_right (fun t => modeVelocity m β d N t 0),
    show a + β - u = a - u + β by ring,
    (velocity_periodic hm hβ d 0 N).intervalIntegral_add_eq (a-u) (-β/2),
    show -β/2 + β = β/2 by ring]

/-- Signed contact count from zero, counting half of each boundary atom. -/
def staircase (x : ℝ) : ℝ := (⌊x⌋ : ℝ) + edge (Int.fract x)

theorem primitive_all (x : ℝ) :
    Tendsto (fun N => ∫ y in (0:ℝ)..x, kernel N y) atTop (𝓝 (staircase x)) := by
  have he (N : ℕ) : (∫ y in (0:ℝ)..x, kernel N y) =
      (⌊x⌋ : ℝ) + ∫ y in (0:ℝ)..Int.fract x, kernel N y := by
    have hc (s t : ℝ) : IntervalIntegrable (kernel N) volume s t := (kernel_cont N).intervalIntegrable s t
    have hi := (kernel_periodic N).intervalIntegral_add_zsmul_eq ⌊x⌋ (Int.fract x) hc
    rw [(kernel_periodic N).intervalIntegral_add_eq _ (-(1/2)),
      show -(1/2:ℝ) + 1 = 1/2 by norm_num, full_mass,
      zsmul_eq_mul, mul_one, add_comm (Int.fract x), Int.floor_add_fract] at hi
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 (Int.fract x))
      (hc (Int.fract x) x), hi, add_comm]
  simp_rw [he]
  exact (primitive_limit (lt_of_lt_of_le (by norm_num) (Int.fract_nonneg x))
    (Int.fract_lt_one x)).const_add _

theorem window_all {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d u a b : ℝ) :
    Tendsto (fun N => ∫ t in a..b, modeVelocity m β d N t u) atTop
      (𝓝 (rotorContactSusceptibility m *
        (staircase ((b-u)/β) - staircase ((a-u)/β)) + (b-a)*rotorSmoothTerm m β d)) := by
  have he (N : ℕ) : (∫ t in a..b, modeVelocity m β d N t u) =
      ∫ x in (a-u)/β..(b-u)/β, density m β d N x := by
    have h (t : ℝ) : modeVelocity m β d N t u = modeVelocity m β d N (t-u) 0 := by
      simp only [modeVelocity_eq hm hβ, sub_zero]
    simp_rw [h]
    rw [intervalIntegral.integral_comp_sub_right (fun t => modeVelocity m β d N t 0),
      physical_window hm hβ]
  have hi (N : ℕ) : (∫ y in (a-u)/β..(b-u)/β, kernel N y) =
      (∫ y in (0:ℝ)..(b-u)/β, kernel N y) - ∫ y in (0:ℝ)..(a-u)/β, kernel N y := by
    exact (sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
      ((kernel_cont N).intervalIntegrable 0 _) ((kernel_cont N).intervalIntegrable _ _)).symm).symm
  simp_rw [he, density_window, hi,
    show ((b-u)/β - (a-u)/β) * (β * rotorSmoothTerm m β d) =
      (b-a) * rotorSmoothTerm m β d by field_simp; ring]
  exact (((primitive_all _).sub (primitive_all _)).const_mul _).add_const _

/-- Inside the neighboring contacts this recovers the original edge rule. -/
theorem staircase_local {x : ℝ} (h : -1 < x) (h' : x < 1) : staircase x = edge x :=
  tendsto_nhds_unique (primitive_all x) (primitive_limit h h')

theorem endpoint_windows {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d u : ℝ)
    {w : ℝ} (hw : 0 < w) (hw' : w < β) :
    Tendsto (fun N => ∫ t in u..u+w, modeVelocity m β d N t u) atTop
      (𝓝 (rotorContactSusceptibility m / 2 + w * rotorSmoothTerm m β d)) ∧
    Tendsto (fun N => ∫ t in u-w..u, modeVelocity m β d N t u) atTop
      (𝓝 (rotorContactSusceptibility m / 2 + w * rotorSmoothTerm m β d)) := by
  have h : 0 < w/β := by positivity
  have h' : w/β < 1 := (div_lt_one hβ).mpr hw'
  have hz : staircase 0 = 0 := by simp [staircase, edge]
  have hp : staircase (w/β) = 1/2 := by
    rw [staircase_local (by linarith) h']; simp [edge, h.not_gt, h.ne']
  have hn : staircase (-(w/β)) = -1/2 := by
    rw [staircase_local (by linarith) (by linarith)]; simp [edge, h, neg_div]
  constructor
  · have H := window_all hm hβ d u u (u+w)
    rw [add_sub_cancel_left, hp, sub_self, zero_div, hz, sub_zero, ← div_eq_mul_one_div] at H
    exact H
  · have H := window_all hm hβ d u (u-w) u
    rw [sub_self, zero_div, hz, show u-w-u = -w by ring, neg_div, hn,
      sub_sub_cancel, zero_sub, ← neg_div, neg_neg, ← div_eq_mul_one_div] at H
    exact H

theorem staircase_integer (k : ℤ) : staircase k = k := by
  simp [staircase, edge]

theorem outer_windows {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d u : ℝ) (N : ℕ) :
    (∫ t in u-β..u+β, modeVelocity m β d N t u) = 2 * (d^2 / (4 * Real.pi^2 * β)) ∧
    (∫ t in u..u, modeVelocity m β d N t u) = 0 := by
  have hc : Continuous (fun t => modeVelocity m β d N t u) := by
    unfold modeVelocity; fun_prop
  have H := period_integral hm hβ d (u-β) u N
  rw [sub_add_cancel] at H
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ u)
    (hc.intervalIntegrable u _), H, period_integral hm hβ, RotorWindow.full_window _ _ _ hm hβ,
    two_mul, intervalIntegral.integral_same]
  exact ⟨rfl,rfl⟩

theorem no_pointwise {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d t u l : ℝ) :
    ¬ Tendsto (fun N => modeVelocity m β d N t u) atTop (𝓝 l) := by
  intro h
  simp_rw [modeVelocity_eq hm hβ] at h
  have he := h.mul_const β
  simp only [div_mul_cancel₀ _ hβ.ne'] at he
  exact density_no_limit hm β d _ _ he

/-- Literal interchange requires an almost-everywhere finite limit. Only a
zero-length interval meets that requirement, even away from the contact. -/
theorem interchange_iff {m β : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (d u a b : ℝ) (hab : a ≤ b) :
    (∃ g : ℝ → ℝ, IntervalIntegrable g volume a b ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioc a b),
        Tendsto (fun N => modeVelocity m β d N t u) atTop (𝓝 (g t))) ∧
      Tendsto (fun N => ∫ t in a..b, modeVelocity m β d N t u) atTop
        (𝓝 (∫ t in a..b, g t))) ↔ a = b := by
  constructor
  · rintro ⟨g, _, h, _⟩
    have hz : ∀ᵐ _t ∂volume.restrict (Set.Ioc a b), False :=
      h.mono fun t ht => no_pointwise hm hβ d t u _ ht
    rw [ae_iff] at hz
    simp [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hz
    exact le_antisymm hab (by linarith)
  · rintro rfl
    exact ⟨fun _ => 0, intervalIntegrable_const, by simp, by simp⟩
section BoundaryConditions

/-- Sine covariance of fluctuations about the affine path, including the
`1/(4π²)` density normalization. The interval starts at zero. -/
def fixedPosition (m β : ℝ) (N : ℕ) (t u : ℝ) :=
  rotorContactSusceptibility m * β *
    ((∑ k ∈ Finset.range N,
      2 * Real.sin (Real.pi * ((k:ℝ)+1) * (t/β)) *
        Real.sin (Real.pi * ((k:ℝ)+1) * (u/β)) / ((k:ℝ)+1)^2) / Real.pi^2)

theorem fixed_endpoints {m β : ℝ} (hβ : 0 < β) (N : ℕ) (u : ℝ) :
    fixedPosition m β N 0 u = 0 ∧ fixedPosition m β N β u = 0 := by
  have hz (k : ℕ) : Real.sin (Real.pi * ((k:ℝ)+1)) = 0 := by
    rw [mul_comm, ← Nat.cast_add_one, Real.sin_nat_mul_pi]
  simp [fixedPosition, div_self hβ.ne', hz]

theorem position_abs (N : ℕ) (x : ℝ) : position N |x| = position N x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · simp [position, abs_of_nonpos h]

/-- Reflection at the fixed endpoint uses twice the original period. -/
theorem sine_reflection (m β : ℝ) (N : ℕ) (t u : ℝ) :
    fixedPosition m β N t u = rotorContactSusceptibility m * β *
      (2 * (position N ((t/β - u/β)/2) - position N ((t/β + u/β)/2))) := by
  unfold fixedPosition position
  rw [← sub_div, ← Finset.sum_sub_distrib]
  have hs (k : ℕ) :
      Real.cos (2 * Real.pi * ((k:ℝ)+1) * ((t/β - u/β)/2)) / ((k:ℝ)+1)^2 -
        Real.cos (2 * Real.pi * ((k:ℝ)+1) * ((t/β + u/β)/2)) / ((k:ℝ)+1)^2 =
      2 * Real.sin (Real.pi * ((k:ℝ)+1) * (t/β)) *
        Real.sin (Real.pi * ((k:ℝ)+1) * (u/β)) / ((k:ℝ)+1)^2 := by
    rw [show 2 * Real.pi * ((k:ℝ)+1) * ((t/β - u/β)/2) =
      Real.pi * ((k:ℝ)+1) * (t/β) - Real.pi * ((k:ℝ)+1) * (u/β) by ring,
      show 2 * Real.pi * ((k:ℝ)+1) * ((t/β + u/β)/2) =
      Real.pi * ((k:ℝ)+1) * (t/β) + Real.pi * ((k:ℝ)+1) * (u/β) by ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hs]
  ring

theorem position_abs_limit {x : ℝ} (h : |x| ≤ 1) :
    Tendsto (fun N => position N x) atTop (𝓝 (positionLimit |x|)) := by
  simpa only [position_abs] using position_limit (x := |x|) ⟨abs_nonneg _, h⟩

theorem normalized_mem {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Set.Icc (0:ℝ) β) :
    t/β ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg ht.1 hβ.le, (div_le_one hβ).mpr ht.2⟩

/-- The Brownian bridge kernel, in physical time. -/
def bridgeCov (m β t u : ℝ) :=
  rotorContactSusceptibility m * (min t u - t*u/β)

/-- Representative for |t−u| ≤ β of the periodic covariance without the constant mode. -/
def periodicCov (m β t u : ℝ) :=
  rotorContactSusceptibility m * β * positionLimit |t/β - u/β|

theorem fixed_limit {m β t u : ℝ} (_hm : 0 < m) (hβ : 0 < β)
    (ht : t ∈ Set.Icc (0:ℝ) β) (hu : u ∈ Set.Icc (0:ℝ) β) :
    Tendsto (fun N => fixedPosition m β N t u) atTop (𝓝 (bridgeCov m β t u)) := by
  obtain ⟨ht₀, ht₁⟩ := normalized_mem hβ ht
  obtain ⟨hu₀, hu₁⟩ := normalized_mem hβ hu
  have hd := position_abs_limit (x := (t/β - u/β)/2) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hs := position_limit (x := (t/β + u/β)/2) ⟨by linarith, by linarith⟩
  have he : bridgeCov m β t u = rotorContactSusceptibility m * β *
      (2 * (positionLimit |(t/β - u/β)/2| - positionLimit ((t/β + u/β)/2))) := by
    unfold bridgeCov positionLimit
    rcases le_total t u with h|h
    · rw [min_eq_left h, abs_of_nonpos (by linarith [div_le_div_of_nonneg_right h hβ.le])]
      field_simp
      ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith [div_le_div_of_nonneg_right h hβ.le])]
      field_simp
      ring
  simp_rw [sine_reflection, he]
  exact ((hd.sub hs).const_mul 2).const_mul _

theorem periodic_limit {m β t u : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (ht : t ∈ Set.Icc (0:ℝ) β) (hu : u ∈ Set.Icc (0:ℝ) β) :
    Tendsto (fun N => modePosition m β N t u) atTop (𝓝 (periodicCov m β t u)) := by
  obtain ⟨ht₀, ht₁⟩ := normalized_mem hβ ht
  obtain ⟨hu₀, hu₁⟩ := normalized_mem hβ hu
  simp_rw [modePosition_eq hm hβ, sub_div]
  exact (position_abs_limit (x := t/β - u/β) (abs_le.mpr ⟨by linarith, by linarith⟩)).const_mul _

/-- Pinning both fields at time zero removes only one-variable terms. -/
theorem bridge_separation {m β : ℝ} (hβ : 0 < β) (t u : ℝ) :
    bridgeCov m β t u =
      periodicCov m β t u - rotorContactSusceptibility m * β * positionLimit (t/β) -
        rotorContactSusceptibility m * β * positionLimit (u/β) +
        rotorContactSusceptibility m * β * positionLimit 0 := by
  unfold bridgeCov periodicCov
  have he : min (t/β) (u/β) = min t u / β := by
    rcases le_total t u with h|h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hβ.le)]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hβ.le)]
  have hp := position_bridge (t/β) (u/β)
  rw [he] at hp
  rw [show positionLimit |t/β-u/β| = min t u / β - t/β * (u/β) +
    positionLimit (t/β) + positionLimit (u/β) - positionLimit 0 by linarith]
  field_simp
  ring

/-- The integrated mixed derivative, specified by alternating boundary data. -/
def rectDelta (K : ℝ → ℝ → ℝ) (a b c d : ℝ) :=
  K b d - K b c - K a d + K a c

theorem overlap_id {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    min b d - min b c - min a d + min a c = max 0 (min b d - max a c) := by
  rcases le_total b c with h|h
  · rw [min_eq_left (h.trans hcd), min_eq_left h, min_eq_left (hab.trans (h.trans hcd)),
      min_eq_left (hab.trans h), max_eq_right (hab.trans h), max_eq_left (sub_nonpos.mpr h)]
    ring
  rcases le_total d a with g|g
  · rw [min_eq_right (g.trans hab), min_eq_right h, min_eq_right g, min_eq_right (hcd.trans g),
      max_eq_left (hcd.trans g), max_eq_left (sub_nonpos.mpr g)]
    ring
  rw [min_eq_right h, min_eq_left g,
    max_eq_right (sub_nonneg.mpr (max_le (le_min hab g) (le_min h hcd)))]
  linarith [min_add_max a c]

/-- For m, β > 0, the two centered covariance increments have the same limit on rectangles inside [0,β]². The
contact coefficient multiplies the length of the overlap, including zero
for disjoint or touching intervals. Only the position sums need pointwise limits at the four corners.
The velocity cutoffs are integrated before taking the limit. -/
theorem rectangle_covariance {m β a b c d : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ β) (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ β) :
    let V := rotorContactSusceptibility m *
      (max 0 (min b d - max a c) - (b-a)*(d-c)/β)
    Tendsto (fun N => rectDelta (fixedPosition m β N) a b c d) atTop (𝓝 V) ∧
    Tendsto (fun N => rectDelta (modePosition m β N) a b c d) atTop (𝓝 V) := by
  intro V
  have ha' : a ∈ Set.Icc (0:ℝ) β := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Set.Icc (0:ℝ) β := ⟨ha.trans hab, hb⟩
  have hc' : c ∈ Set.Icc (0:ℝ) β := ⟨hc, hcd.trans hd⟩
  have hd' : d ∈ Set.Icc (0:ℝ) β := ⟨hc.trans hcd, hd⟩
  have he : V = rectDelta (bridgeCov m β) a b c d := by
    unfold V rectDelta bridgeCov
    rw [← overlap_id hab hcd]
    ring
  have hp : rectDelta (bridgeCov m β) a b c d = rectDelta (periodicCov m β) a b c d := by
    simp_rw [rectDelta, bridge_separation hβ]
    ring
  rw [he]
  constructor
  · exact (((fixed_limit hm hβ hb' hd').sub (fixed_limit hm hβ hb' hc')).sub
      (fixed_limit hm hβ ha' hd')).add (fixed_limit hm hβ ha' hc')
  · rw [hp]
    exact (((periodic_limit hm hβ hb' hd').sub (periodic_limit hm hβ hb' hc')).sub
      (periodic_limit hm hβ ha' hd')).add (periodic_limit hm hβ ha' hc')

end BoundaryConditions
theorem periodic_rescale {β : ℝ} (hβ : 0 < β) (a u : ℝ) (g : ℝ → ℝ)
    (hg : Function.Periodic g β) :
    (∫ x in (-(1/2):ℝ)..1/2, g (u + β * x)) = β⁻¹ * ∫ t in a..a+β, g t := by
  rw [intervalIntegral.integral_comp_add_mul g hβ.ne' u, smul_eq_mul,
    show u + β * (1/2) = u + β * (-(1/2)) + β by ring,
    hg.intervalIntegral_add_eq _ a]

/-- Pair the velocity modes with a periodic C¹ test function over any period.
The two traces at a period boundary agree, so the atom has full weight there. -/
theorem physical_test {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d a u : ℝ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f β) :
    Tendsto (fun N => ∫ t in a..a+β, modeVelocity m β d N t u * f t) atTop
      (𝓝 (rotorContactSusceptibility m * f u +
        rotorSmoothTerm m β d * ∫ t in a..a+β, f t)) := by
  have he (N : ℕ) :
      (∫ x in (-(1/2):ℝ)..1/2, density m β d N x * f (u + β * x)) =
        ∫ t in a..a+β, modeVelocity m β d N t u * f t := by
    let g : ℝ → ℝ := fun t => modeVelocity m β d N t u * f t
    have hg : Function.Periodic g β := (velocity_periodic hm hβ d u N).mul hp
    have hx (x : ℝ) : density m β d N x * f (u + β * x) = β * g (u + β * x) := by
      unfold g
      rw [modeVelocity_eq hm hβ, add_sub_cancel_left, mul_div_cancel_left₀ _ hβ.ne',
        ← mul_assoc, mul_div_cancel₀ _ hβ.ne']
    simp_rw [hx]
    rw [intervalIntegral.integral_const_mul, periodic_rescale hβ a u g hg,
      mul_inv_cancel_left₀ hβ.ne']
  have ht := density_test m β d (fun x => f (u + β * x)) (by fun_prop)
  simp only [he, mul_zero, add_zero, periodic_rescale hβ a u f hp] at ht
  rwa [show β * rotorSmoothTerm m β d * (β⁻¹ * ∫ t in a..a+β, f t) =
    rotorSmoothTerm m β d * ∫ t in a..a+β, f t by field_simp] at ht

/-- Keeping only the smooth part preserves the pairing exactly when the test
vanishes at the insertion. This does not posit a pointwise kernel limit. -/
theorem physical_test_smooth_iff {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d a u : ℝ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f β) :
    Tendsto (fun N => ∫ t in a..a+β, modeVelocity m β d N t u * f t) atTop
      (𝓝 (∫ t in a..a+β, rotorSmoothTerm m β d * f t)) ↔ f u = 0 := by
  rw [intervalIntegral.integral_const_mul]
  have h := physical_test hm hβ d a u f hf hp
  constructor
  · intro hs
    have hc : rotorContactSusceptibility m ≠ 0 := by
      unfold rotorContactSusceptibility
      positivity
    exact (mul_eq_zero.mp (add_eq_right.mp (tendsto_nhds_unique h hs))).resolve_left hc
  · intro hu
    simpa only [hu, mul_zero, zero_add] using h


/-- Reflection at the initial endpoint. The velocity image has a plus sign. -/
def fixedVelocity (m β : ℝ) (N : ℕ) (t u : ℝ) :=
  modeVelocity m (2*β) 0 N t u + modeVelocity m (2*β) 0 N t (-u)

theorem fixed_reflection {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (N : ℕ) (t u : ℝ) :
    fixedPosition m β N t u =
      modePosition m (2*β) N t u - modePosition m (2*β) N t (-u) := by
  have hp : 0 < 2 * β := by positivity
  rw [sine_reflection, modePosition_eq hm hp, modePosition_eq hm hp,
    show (t-u)/(2*β) = (t/β-u/β)/2 by ring,
    show (t- -u)/(2*β) = (t/β+u/β)/2 by ring]
  ring

theorem fixed_mixed {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (N : ℕ) (t u : ℝ) :
    HasDerivAt (fun v => deriv (fun s => fixedPosition m β N s v) t)
      (fixedVelocity m β N t u) u := by
  have h (v : ℝ) : HasDerivAt (fun s => fixedPosition m β N s v)
      (firstMode m (2*β) N t v - firstMode m (2*β) N t (-v)) t := by
    simp_rw [fixed_reflection hm hβ]
    exact (first_derivative _ _ _ _ _).sub (first_derivative _ _ _ _ _)
  have he (v : ℝ) : HasDerivAt (fun w => firstMode m (2*β) N t w)
      (modeVelocity m (2*β) 0 N t v) v := by
    simpa only [(first_derivative _ _ _ _ _).deriv, zero_div, zero_pow (by decide : 2 ≠ 0),
      sub_zero] using mixed_derivative m (2*β) 0 N t v
  simp_rw [(h _).deriv]
  simpa only [Function.comp_def, mul_neg, mul_one, sub_neg_eq_add, fixedVelocity] using!
    (he u).fun_sub ((he (-u)).comp u (hasDerivAt_id' u).neg)

theorem fundamental (K V : ℝ → ℝ → ℝ)
    (hK : ∀ u, ContDiff ℝ 1 (fun t => K t u))
    (hV : ∀ t, Continuous (V t))
    (hmix : ∀ t u, HasDerivAt (fun v => deriv (fun s => K s v) t) (V t u) u)
    (a b c d : ℝ) :
    (∫ t in a..b, ∫ u in c..d, V t u) = rectDelta K a b c d := by
  have he (t : ℝ) : (∫ u in c..d, V t u) =
      deriv (fun s => K s d) t - deriv (fun s => K s c) t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hmix t u)
      ((hV t).intervalIntegrable _ _)
  have hi (u : ℝ) := ((hK u).continuous_deriv le_rfl).intervalIntegrable (μ := volume) a b
  have hf (u : ℝ) := intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hK u).differentiable (by decide) x) (hi u)
  simp_rw [he]
  rw [intervalIntegral.integral_sub (hi d) (hi c), hf, hf, rectDelta]
  ring

/-- Integrate both centered velocity cutoffs first, then take the limit.
Here the drift is zero. -/
theorem velocity_rectangles {m β a b c d : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ β) (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ β) :
    let V := rotorContactSusceptibility m *
      (max 0 (min b d - max a c) - (b-a)*(d-c)/β)
    Tendsto (fun N => ∫ t in a..b, ∫ u in c..d, fixedVelocity m β N t u) atTop (𝓝 V) ∧
    Tendsto (fun N => ∫ t in a..b, ∫ u in c..d, modeVelocity m β 0 N t u) atTop (𝓝 V) := by
  intro V
  have h₁ (N : ℕ) := fundamental (fixedPosition m β N) (fixedVelocity m β N)
    (by intro u; unfold fixedPosition; fun_prop)
    (by intro t; unfold fixedVelocity modeVelocity; fun_prop)
    (fixed_mixed hm hβ N) a b c d
  have h₂ (N : ℕ) := fundamental (modePosition m β N) (modeVelocity m β 0 N)
    (by intro u; unfold modePosition; fun_prop)
    (by intro t; unfold modeVelocity; fun_prop)
    (by intro t u; simpa using mixed_derivative m β 0 N t u) a b c d
  simp_rw [h₁, h₂]
  exact rectangle_covariance hm hβ ha hab hb hc hcd hd

def fixed_endpoints_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.fixed_endpoints"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def fixed_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.fixed_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def periodic_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.periodic_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def bridge_separation_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.bridge_separation"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def mixed_derivative_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.mixed_derivative"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def fixed_mixed_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.fixed_mixed"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def velocity_rectangles_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.velocity_rectangles"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def coincident_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.coincident"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def no_pointwise_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.no_pointwise"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def physical_test_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.physical_test"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def physical_test_smooth_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.physical_test_smooth_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def period_integral_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.period_integral"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def window_all_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.window_all"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def endpoint_windows_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.endpoint_windows"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def outer_windows_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.outer_windows"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def interchange_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_122.interchange_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_122
