import LeanHEP.Topics.StrongCP.Extensions.T001_16
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_131

/-!
# Window integrals of the cutoff rotor kernels

We integrate the finite mode sums on a window of half-length `L` about `u`.
The displacement `d` enters the smooth part of the correlator. For a window
longer than one period the integral counts each traversal.

Ai:2025quf, `clearingcomment.tex` L146–164 (EQ-01 and EQ-02).
Signed by @arossia94 | gpt-6.2-astra | ultra.
-/

open Filter MeasureTheory Topology Real LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.Extensions.T001_120
open LeanHEP.Topics.StrongCP.Extensions.T001_131

noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_139

theorem mass_nat_add (N k : ℕ) (x : ℝ) :
    mass N (k + x) = 2 * k + mass N x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, show (k : ℝ) + 1 + x = (k + x) + 1 by ring, mass_add, ih]
    ring

/-- For `m, β > 0` and nonnegative half-length, subtract the complete periods and fold the remaining
fraction into `[0,1/2]`. The drift is proportional to the full length. -/
theorem wrapping_window {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d u L : ℝ) (N : ℕ) :
    let k := ⌊L / β⌋₊
    let x := L / β - k
    (∫ t in u - L..u + L, modeVelocity m β d N t u) =
      rotorContactSusceptibility m *
        (if x ≤ 1 / 2 then mass N x - 2 * x else -(mass N (1 - x) - 2 * (1 - x))) +
        d ^ 2 * L / β ^ 2 / (2 * π ^ 2) := by
  dsimp only
  let k := ⌊L / β⌋₊
  let x := L / β - k
  change _ = rotorContactSusceptibility m * (if x ≤ 1 / 2 then mass N x - 2*x
    else -(mass N (1-x) - 2*(1-x))) + d^2 * L / β^2 / (2*π^2)
  have hx : (k : ℝ) + x = L / β := by dsimp [x]; ring
  have hm' : mass N (L / β) = 2 * k + mass N x := hx ▸ mass_nat_add N k x
  rw [window_exact hm hβ, hm']
  split_ifs
  · rw [← hx]
    ring
  · rw [mass_reflect, ← hx]
    ring

/-- If `y → ρ ∈ (0,1)` and `N y → ∞`, the mass on `[-y,y]` tends to one. In particular, `y` can
approach the full-period half-length `1/2` from either side. -/
theorem mass_between_periods {ι : Type*} {l : Filter ι} {N : ι → ℕ} {y : ι → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hy : Tendsto y l (𝓝 ρ))
    (hr : Tendsto (fun i => (N i : ℝ) * y i) l atTop) :
    Tendsto (fun i => mass (N i) (y i)) l (𝓝 1) := by
  let c := min ρ (1 - ρ) / 2
  have hc : 0 < c := half_pos (lt_min hρ (by linarith))
  have hcρ : c < ρ := (half_lt_self (lt_min hρ (sub_pos.mpr hρ'))).trans_le (min_le_left _ _)
  have hcρ' : ρ < 1 - c := by
    have := (half_lt_self (lt_min hρ (sub_pos.mpr hρ'))).trans_le (min_le_right ρ (1 - ρ))
    dsimp [c]; linarith
  have hN : Tendsto (fun i => (N i : ℝ)) l atTop := by
    refine (hr.atTop_mul_pos (inv_pos.mpr hρ) (hy.inv₀ hρ.ne')).congr' ?_
    filter_upwards [hy.eventually_ne hρ.ne'] with i hi
    simp [hi]
  have hden : Tendsto (fun i => (2 * (N i : ℝ) + 1) * π) l atTop := by
    refine tendsto_atTop_mono (fun i => mul_le_mul_of_nonneg_right ?_ pi_pos.le)
      (hN.atTop_mul_const pi_pos)
    linarith [Nat.cast_nonneg (α := ℝ) (N i)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop (hden.atTop_mul_const hc) :
      Tendsto (fun i => 2 / (((2 * (N i : ℝ) + 1) * π) * c)) l (𝓝 0))
  filter_upwards [hy.eventually (lt_mem_nhds hcρ), hy.eventually (gt_mem_nhds hcρ')] with i hlo hhi
  have hk : 0 < (2 * (N i : ℝ) + 1) * π := by positivity
  have bound {x : ℝ} (hx : c ≤ x) (hx' : x ≤ 1 / 2) :
      |mass (N i) x - 1| ≤ 2 / (((2 * (N i : ℝ) + 1) * π) * c) :=
    (mass_tail (N i) (hc.trans_le hx) hx').trans
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hk hc) (mul_le_mul_of_nonneg_left hx hk.le))
  rw [Real.norm_eq_abs]
  by_cases hh : y i ≤ 1 / 2
  · exact bound hlo.le hh
  · have he : mass (N i) (y i) - 1 = -(mass (N i) (1 - y i) - 1) := by
      rw [mass_reflect]; ring
    rw [he, abs_neg]
    exact bound (by linarith) (by linarith)

/-- Removing the limiting kernel contribution gives the precise converse to
`window_infinite`, for the same non-wrapping windows. -/
theorem drift_infinite_iff {ι : Type*} {l : Filter ι} {m u ρ : ℝ}
    {β L d : ι → ℝ} {N : ι → ℕ} (hm : 0 < m) (hβ : ∀ i, 0 < β i)
    (hL : ∀ i, 0 < L i) (hL' : ∀ i, L i ≤ β i / 2)
    (hy : Tendsto (fun i => L i / β i) l (𝓝 ρ))
    (hr : Tendsto (fun i => N i * (L i / β i)) l atTop) :
    (∃ c, Tendsto (fun i => ∫ t in u - L i..u + L i,
      modeVelocity m (β i) (d i) (N i) t u) l (𝓝 c)) ↔
      ∃ δ, Tendsto (fun i => d i ^ 2 * L i / β i ^ 2) l (𝓝 δ) := by
  constructor
  · rintro ⟨c, hc⟩
    simp_rw [fun i => window_exact hm (hβ i) (d i) u (L i) (N i)] at hc
    have h := mass_infinite (fun i => div_pos (hL i) (hβ i))
      (fun i => (div_le_iff₀ (hβ i)).mpr (by linarith [hL' i])) hr
    have h2 := (hc.sub ((h.sub (hy.const_mul 2)).const_mul
      (rotorContactSusceptibility m))).mul_const (2 * π ^ 2)
    refine ⟨_, h2.congr fun i => ?_⟩
    have := pi_pos
    field_simp
    ring
  · rintro ⟨δ, hd⟩
    exact ⟨_, window_infinite hm hβ hL hL' hy hr hd⟩


section FixedWindows

open LeanHEP.Topics.StrongCP.Extensions.T001_122

/-- Kernel mass in the window of half-length `y` about the reflected insertion `z`. -/
def imageMass (N : ℕ) (z y : ℝ) : ℝ := ∫ x in z-y..z+y, kernel N x

theorem imageMass_eq (N : ℕ) (z y : ℝ) :
    imageMass N z y = (mass N (z+y) - mass N (z-y)) / 2 := by
  rw [imageMass, mass_eq, mass_eq]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (kernel_int N 0 (z-y)) (kernel_int N (z-y) (z+y))
  linarith

theorem imageMass_reflect (N : ℕ) (z y : ℝ) :
    imageMass N (1-z) y = imageMass N z y := by
  rw [imageMass_eq, imageMass_eq, show 1 - z + y = 1 - (z - y) by ring,
    show 1 - z - y = 1 - (z + y) by ring, mass_reflect, mass_reflect]
  ring

/-- Exact centered-window integral for positive mass and period. For `u ∈ [0,β]`, the distance to
the nearer endpoint is `min u (β-u)`. -/
theorem fixed_centered_exact {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d u L : ℝ) (N : ℕ) :
    (∫ t in u-L..u+L, fixedCorrelator m β d N t u) =
      rotorContactSusceptibility m * (mass N (L / β / 2) +
        imageMass N (min u (β-u) / β) (L / β / 2) - 2 * (L / β)) +
      d^2 * L / β^2 / (2 * π^2) := by
  have hB : 0 < 2 * β := by positivity
  have hi (w : ℝ) : Continuous (fun t : ℝ => kernel N ((t-w)/(2*β))) :=
    (kernel_cont N).comp (by fun_prop)
  have he : (∫ t in u-L..u+L, kernel N ((t-u)/(2*β))) = 2*β * mass N (L/β/2) := by
    rw [rescale hB, mass]
    congr 2 <;> field_simp <;> ring
  have hi' : (∫ t in u-L..u+L, kernel N ((t-(-u))/(2*β))) =
      2*β * imageMass N (u/β) (L/β/2) := by
    rw [rescale hB, imageMass]
    congr 2 <;> field_simp <;> ring
  have href : imageMass N (min u (β-u) / β) (L/β/2) = imageMass N (u/β) (L/β/2) := by
    rcases le_total u (β-u) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, sub_div, div_self hβ.ne', imageMass_reflect]
  have hc : IntervalIntegrable (fun t => rotorContactSusceptibility m / (2*β) *
      (kernel N ((t-u)/(2*β)) + kernel N ((t-(-u))/(2*β)))) volume (u-L) (u+L) :=
    (continuous_const.mul ((hi u).add (hi (-u)))).intervalIntegrable _ _
  simp_rw [fixed_kernel hm hβ, show ∀ t : ℝ, t+u = t-(-u) by intro t; ring]
  rw [intervalIntegral.integral_add hc (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hi u).intervalIntegrable _ _) ((hi (-u)).intervalIntegrable _ _),
    he, hi', intervalIntegral.integral_const, smul_eq_mul, href, rotorSmoothTerm,
    rotorContactSusceptibility]
  field_simp
  ring

/-- For `0 ≤ y < z ≤ 1/2`, the image mass in `[z-y,z+y]` has absolute value at most `y/(z-y)`,
uniformly in the cutoff. -/
theorem imageMass_bound (N : ℕ) {z y : ℝ} (hy : 0 ≤ y) (hyz : y < z) (hz : z ≤ 1/2) :
    |imageMass N z y| ≤ y / (z-y) := by
  have hp : 0 < 2*(z-y) := by linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := z-y) (b := z+y) (C := 1 / (2*(z-y))) (f := kernel N) fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hh : 2*(z-y) ≤ sin (π*x) := by
        by_cases hx' : x ≤ 1/2
        · exact (by linarith [hx.1] : 2*(z-y) ≤ 2*x).trans (sin_lower (by linarith [hx.1]) hx')
        · have e : π*(1-x) = π - π*x := by ring
          have hs := sin_lower (y := 1-x) (by linarith [hx.2]) (by linarith)
          rw [e, sin_pi_sub] at hs
          linarith [hx.2]
      have hs := lt_of_lt_of_le hp hh
      rw [Real.norm_eq_abs]
      refine (kernel_bound N hs.ne').trans ?_
      rw [abs_of_pos hs]
      exact one_div_le_one_div_of_le hp hh
  rw [Real.norm_eq_abs, show z+y-(z-y) = 2*y by ring,
    abs_of_nonneg (by positivity : 0 ≤ 2*y)] at h
  exact h.trans_eq (by field_simp)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {β L d u : ι → ℝ} {m r δ γ : ℝ}

theorem half_window_mass {x : ι → ℝ} (hx₀ : ∀ i, 0 ≤ x i)
    (hx : Tendsto x l (𝓝 0)) (hr : Tendsto (fun i => (N i : ℝ)*x i) l (𝓝 r)) :
    Tendsto (fun i => mass (N i) (x i/2)) l (𝓝 (share (r/2))) := by
  apply mass_joint (fun i => by have := hx₀ i; positivity) (by simpa using hx.div_const 2)
  exact (hr.div_const 2).congr fun i => by ring

/-- Take `m, β, L > 0` with the centered window in `[0,β]`. When `L/β → 0`, `N L/β → r`, `d² L/β² →
δ` and the nearest endpoint distance divided by `L` tends to finite `γ`, the reflected kernel gives
half a difference of two sine-integral fractions. The displacement adds `δ/(2π²)`. -/
theorem fixed_centered_boundary (hm : 0 < m) (hβ : ∀ i, 0 < β i) (hL : ∀ i, 0 < L i)
    (hw : ∀ i, L i ≤ min (u i) (β i-u i))
    (hx : Tendsto (fun i => L i / β i) l (𝓝 0))
    (hr : Tendsto (fun i => (N i : ℝ) * (L i / β i)) l (𝓝 r))
    (hg : Tendsto (fun i => min (u i) (β i-u i) / L i) l (𝓝 γ))
    (hd : Tendsto (fun i => d i^2 * L i / β i^2) l (𝓝 δ)) :
    Tendsto (fun i => ∫ t in u i-L i..u i+L i, fixedCorrelator m (β i) (d i) (N i) t (u i)) l
      (𝓝 (rotorContactSusceptibility m * (share (r/2) +
        (share ((γ+1/2)*r) - share ((γ-1/2)*r))/2) + δ/(2*π^2))) := by
  let x (i : ι) := L i / β i
  let q (i : ι) := min (u i) (β i-u i) / L i
  have hx₀ (i : ι) : 0 ≤ x i := (div_pos (hL i) (hβ i)).le
  have hq (i : ι) : 1 ≤ q i := (one_le_div (hL i)).mpr (hw i)
  have he (i : ι) : q i * x i = min (u i) (β i-u i) / β i := by
    dsimp [q, x]
    field_simp [(hL i).ne', (hβ i).ne']
  have mass_shift (s : ℝ) (hs : -(1:ℝ) ≤ s) :
      Tendsto (fun i => mass (N i) ((q i + s)*x i)) l (𝓝 (share ((γ+s)*r))) := by
    apply mass_joint (fun i => mul_nonneg (by linarith [hq i]) (hx₀ i))
    · simpa only [mul_zero] using (hg.add_const s).mul hx
    · exact ((hg.add_const s).mul hr).congr fun i => by ring
  have hplus := mass_shift (1/2) (by norm_num)
  have hminus := mass_shift (-(1/2)) (by norm_num)
  have hi : Tendsto (fun i => imageMass (N i) (q i*x i) (x i/2)) l
      (𝓝 ((share ((γ+1/2)*r)-share ((γ-1/2)*r))/2)) := by
    rw [sub_eq_add_neg γ]
    refine ((hplus.sub hminus).div_const 2).congr fun i => ?_
    rw [imageMass_eq, show (q i + 1/2)*x i = q i*x i + x i/2 by ring,
      show (q i + -(1/2))*x i = q i*x i - x i/2 by ring]
  have h := ((((half_window_mass hx₀ hx hr).add hi).sub (hx.const_mul 2)).const_mul
    (rotorContactSusceptibility m)).add (hd.div_const (2*π^2))
  simp only [mul_zero, sub_zero] at h
  refine h.congr fun i => ?_
  rw [fixed_centered_exact hm (hβ i), he]

/-- Take `m, β, L > 0` with the centered window in `[0,β]`. If `L/β → 0`, `N L/β → r`, `d² L/β² → δ`
and the distance to the nearer endpoint divided by `L` tends to infinity, the image contribution
vanishes. The direct contribution has fraction `share (r/2)` and the displacement adds `δ/(2π²)`. -/
theorem fixed_centered_interior (hm : 0 < m) (hβ : ∀ i, 0 < β i) (hL : ∀ i, 0 < L i)
    (hw : ∀ i, L i ≤ min (u i) (β i-u i))
    (hx : Tendsto (fun i => L i / β i) l (𝓝 0))
    (hr : Tendsto (fun i => (N i : ℝ) * (L i / β i)) l (𝓝 r))
    (hg : Tendsto (fun i => min (u i) (β i-u i) / L i) l atTop)
    (hd : Tendsto (fun i => d i^2 * L i / β i^2) l (𝓝 δ)) :
    Tendsto (fun i => ∫ t in u i-L i..u i+L i, fixedCorrelator m (β i) (d i) (N i) t (u i)) l
      (𝓝 (rotorContactSusceptibility m * share (r/2) + δ/(2*π^2))) := by
  let x (i : ι) := L i / β i
  let z (i : ι) := min (u i) (β i-u i) / β i
  have hx₀ (i : ι) : 0 ≤ x i := (div_pos (hL i) (hβ i)).le
  have hi : Tendsto (fun i => imageMass (N i) (z i) (x i/2)) l (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun i => ?_)
      (tendsto_const_nhds.div_atTop hg : Tendsto (fun i => 1 / (min (u i) (β i-u i) / L i)) l (𝓝 0))
    have hxpos : 0 < x i := div_pos (hL i) (hβ i)
    have hzx : x i ≤ z i := div_le_div_of_nonneg_right (hw i) (hβ i).le
    have hz : z i ≤ 1/2 := by
      apply (div_le_iff₀ (hβ i)).mpr
      linarith [min_le_left (u i) (β i-u i), min_le_right (u i) (β i-u i)]
    have hb := imageMass_bound (N i) (by positivity : 0 ≤ x i/2) (by linarith : x i/2 < z i) hz
    refine hb.trans ?_
    have hquot : min (u i) (β i-u i) / L i = z i / x i := by
      dsimp [z, x]
      field_simp [(hL i).ne', (hβ i).ne']
    rw [hquot, one_div_div]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hzx hxpos.le]
  have h := ((((half_window_mass hx₀ hx hr).add hi).sub (hx.const_mul 2)).const_mul
    (rotorContactSusceptibility m)).add (hd.div_const (2*π^2))
  simp only [add_zero, mul_zero, sub_zero] at h
  exact h.congr fun i => (fixed_centered_exact hm (hβ i) (d i) (u i) (L i) (N i)).symm

/-- For `m > 0` the interior limit equals the contact coefficient exactly at the level `share (r/2)
= 1 - 2mδ`. -/
theorem fixed_centered_contact_iff (hm : 0 < m) (r δ : ℝ) :
    rotorContactSusceptibility m * share (r/2) + δ/(2*π^2) = rotorContactSusceptibility m ↔
      share (r/2) = 1 - 2*m*δ := by
  have hc : rotorContactSusceptibility m ≠ 0 := by unfold rotorContactSusceptibility; positivity
  have hd : δ/(2*π^2) = rotorContactSusceptibility m * (2*m*δ) := by
    unfold rotorContactSusceptibility
    field_simp
    ring
  rw [hd, ← mul_add, mul_eq_left₀ hc]
  constructor <;> intro h <;> linarith

/-- For `m > 0` with vanishing scaled drift, the interior crossings occur at twice the periodic
ratios, once in each `(j,j+1)` for natural `j` and at no nonnegative integer. -/
theorem fixed_centered_crossings (hm : 0 < m) (j : ℕ) :
    (∃! r : ℝ, r ∈ Set.Ioo (j:ℝ) (j+1) ∧
      rotorContactSusceptibility m * share (r/2) = rotorContactSusceptibility m) ∧
      rotorContactSusceptibility m * share ((j:ℝ)/2) ≠ rotorContactSusceptibility m := by
  have hc : rotorContactSusceptibility m ≠ 0 := by unfold rotorContactSusceptibility; positivity
  have he (s : ℝ) : rotorContactSusceptibility m * share s = rotorContactSusceptibility m ↔
      share s = 1 := mul_eq_left₀ hc
  obtain ⟨⟨s, ⟨hs, heq⟩, hu⟩, hn⟩ := share_crossings j
  refine ⟨⟨2*s, ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [he, show 2*s/2 = s by ring, heq]
  · rintro w ⟨hw, hw'⟩
    have e := hu (w/2) ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, (he _).mp hw'⟩
    linarith
  · exact fun h => hn ((he _).mp h)


/-- For `m > 0` and finite drift, each natural `j` gives a unique interior crossing in `(j,j+1)`
exactly when the signed target ordinate is strictly between the two successive signed sine-integral
values. The level test in `fixed_centered_contact_iff` also applies at integer endpoints. -/
theorem fixed_centered_crossings_with_drift (hm : 0 < m) (δ : ℝ) (j : ℕ) :
    (∃! r : ℝ, r ∈ Set.Ioo (j:ℝ) (j+1) ∧ rotorContactSusceptibility m * share (r/2) +
      δ/(2*π^2) = rotorContactSusceptibility m) ↔
      (-1:ℝ)^j * (π/2 * (1-2*m*δ)) ∈ Set.Ioo
        ((-1:ℝ)^j * sineIntegral (j*π)) ((-1:ℝ)^j * sineIntegral ((j+1)*π)) := by
  let F (s : ℝ) := (-1:ℝ)^j * sineIntegral s
  let v := (-1:ℝ)^j * (π/2 * (1-2*m*δ))
  have hp := pi_pos
  have hc : Continuous F := continuous_const.mul sineIntegral_cont
  have hl : (j:ℝ)*π ≤ (j+1)*π := by linarith
  have hM : StrictMonoOn F (Set.Icc (j*π) ((j+1)*π)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    have h0 : 0 < s := lt_of_le_of_lt (by positivity) hs.1
    rw [((sineIntegral_deriv s).const_mul ((-1:ℝ)^j)).deriv,
      sinc_of_ne_zero h0.ne', ← mul_div_assoc]
    exact div_pos (sinc_sign j hs) h0
  have he (r : ℝ) : rotorContactSusceptibility m * share (r/2) + δ/(2*π^2) =
      rotorContactSusceptibility m ↔ F (r*π) = v := by
    rw [fixed_centered_contact_iff hm]
    unfold F v share
    rw [mul_right_inj' (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)),
      show 2*π*(r/2) = r*π by ring]
    have hn := pi_ne_zero
    constructor <;> intro h <;> field_simp at * <;> linarith
  have hr {r : ℝ} : r ∈ Set.Ioo (j:ℝ) (j+1) ↔ r*π ∈ Set.Ioo (j*π) ((j+1)*π) := by
    simp [Set.mem_Ioo, hp]
  change _ ↔ v ∈ Set.Ioo (F (j*π)) (F ((j+1)*π))
  rw [← hc.continuousOn.image_Ioo_of_strictMonoOn hl hM]
  constructor
  · rintro ⟨r, ⟨ht, hv⟩, _⟩
    exact ⟨r*π, hr.mp ht, (he r).mp hv⟩
  · rintro ⟨s, hs, hv⟩
    have hsp : s/π*π = s := div_mul_cancel₀ _ pi_ne_zero
    refine ⟨s/π, ⟨hr.mpr (by rwa [hsp]), (he _).mpr (by rwa [hsp])⟩, ?_⟩
    rintro r ⟨hr', hvr⟩
    exact (eq_div_iff pi_ne_zero).mpr (hM.injOn (Set.Ioo_subset_Icc_self (hr.mp hr'))
      (Set.Ioo_subset_Icc_self hs) (((he r).mp hvr).trans hv.symm))

end FixedWindows

section ThermalWindows

open LeanHEP.Topics.StrongCP.RotorPoisson

/-- Boltzmann factor for a periodic winding with displacement `2πk`. -/
def windingWeight (m β : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-m * (2 * π * (k : ℝ)) ^ 2 / (2 * β))

theorem windingWeight_gaussian (m β : ℝ) (k : ℤ) :
    windingWeight m β k = Real.exp (-(2 * π ^ 2 * m / β) * (k : ℝ) ^ 2) := by
  unfold windingWeight
  congr 1
  ring

/-- All absolute winding moments exist at positive mass and period. -/
theorem windingWeight_summable {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (j : ℕ) :
    Summable (fun k : ℤ => |(k : ℝ)| ^ j * windingWeight m β k) := by
  simpa only [windingWeight_gaussian, Int.cast_zero, sub_zero] using
    summable_centered_gaussian (2 * π ^ 2 * m / β) (by positivity) 0 j

theorem winding_partition_pos {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    0 < ∑' k : ℤ, windingWeight m β k := by
  have hs : Summable (windingWeight m β) := by simpa using windingWeight_summable hm hβ 0
  exact hs.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

theorem winding_moment_real (m β : ℝ) (j : ℕ) :
    moment j m β 0 0 = ((∑' k : ℤ, (k : ℝ) ^ j * windingWeight m β k : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum, moment]
  apply tsum_congr
  intro k
  rw [windingWeight_gaussian]
  simp only [weight, Complex.ofReal_zero, add_zero, mul_zero, zero_mul,
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  congr 2
  ring

theorem winding_first_moment_zero (m β : ℝ) :
    (∑' k : ℤ, (k : ℝ) * windingWeight m β k) = 0 := by
  let f (k : ℤ) := (k : ℝ) * windingWeight m β k
  have hneg (k : ℤ) : f (-k) = -(f k) := by
    simp [f, windingWeight_gaussian]
  have h : (∑' k, f k) = -(∑' k, f k) := calc
    _ = ∑' k, f (-k) := ((Equiv.neg ℤ).tsum_eq f).symm
    _ = _ := by simp only [hneg, tsum_neg]
  change (∑' k, f k) = 0
  linarith

/-- The second winding moment per period, normalized by the partition function. -/
def thermalVariance (m β : ℝ) : ℝ :=
  (∑' k : ℤ, (k : ℝ) ^ 2 * windingWeight m β k) / (∑' k : ℤ, windingWeight m β k) / β

theorem thermalVariance_tendsto {m : ℝ} (hm : 0 < m) :
    Tendsto (thermalVariance m) atTop (𝓝 (rotorContactSusceptibility m)) := by
  have hEq (β : ℝ) : connected m β 0 0 = (thermalVariance m β : ℂ) := by
    simp only [connected, winding_moment_real, pow_one, pow_zero, one_mul,
      winding_first_moment_zero, Complex.ofReal_zero, zero_div, zero_pow two_ne_zero, sub_zero,
      thermalVariance, Complex.ofReal_div]
  have h := (connected_tendsto_contact m 0 0 0 hm (by norm_num)).2
  simp_rw [hEq] at h
  exact Complex.continuous_re.continuousAt.tendsto.comp h

/-- The normalized Boltzmann average of the finite-cutoff window integral. -/
def thermalWindow (m β u L : ℝ) (N : ℕ) : ℝ :=
  (∑' k : ℤ, windingWeight m β k *
    ∫ t in u - L..u + L, modeVelocity m β (2 * π * (k : ℝ)) N t u) /
    (∑' k : ℤ, windingWeight m β k)

theorem thermal_integrable (m β d u L : ℝ) (N : ℕ) :
    IntervalIntegrable (fun t => modeVelocity m β d N t u) volume (u-L) (u+L) := by
  apply Continuous.intervalIntegrable
  unfold modeVelocity
  fun_prop

/-- For `m, β > 0` the thermal window numerator is summable. Dividing by the positive partition sum
gives the cutoff mass with its constant part removed and the variance term. -/
theorem thermalWindow_exact {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (u L : ℝ) (N : ℕ) :
    Summable (fun k : ℤ => windingWeight m β k *
      ∫ t in u - L..u + L, modeVelocity m β (2 * π * (k : ℝ)) N t u) ∧
    thermalWindow m β u L N = rotorContactSusceptibility m * (mass N (L / β) - 2 * (L / β)) +
      2 * (L / β) * thermalVariance m β := by
  let A := rotorContactSusceptibility m * (mass N (L / β) - 2 * (L / β))
  let B := 2 * L / β ^ 2
  have hW : Summable (windingWeight m β) := by simpa using windingWeight_summable hm hβ 0
  have hQ : Summable (fun k : ℤ => (k : ℝ)^2 * windingWeight m β k) := by
    simpa only [sq_abs] using windingWeight_summable hm hβ 2
  have hterm (k : ℤ) : windingWeight m β k *
      (∫ t in u - L..u + L, modeVelocity m β (2 * π * (k : ℝ)) N t u) =
      A * windingWeight m β k + B * ((k : ℝ)^2 * windingWeight m β k) := by
    rw [window_exact hm hβ]
    change _ * (A + _) = _
    dsimp only [B]
    field_simp [Real.pi_ne_zero, hβ.ne']
  have hsum := (hW.mul_left A).add (hQ.mul_left B)
  constructor
  · simpa only [hterm] using hsum
  · unfold thermalWindow
    simp_rw [hterm]
    rw [(hW.mul_left A).tsum_add (hQ.mul_left B), tsum_mul_left, tsum_mul_left]
    change _ = A + _
    unfold thermalVariance
    dsimp only [B]
    field_simp [(winding_partition_pos hm hβ).ne', hβ.ne']

/-- For `m > 0` and positive periods tending to infinity, suppose the window fraction tends to
finite `ρ` and the cutoff mass tends to one. The normalized second moment then cancels the missing
constant mode in the limit. -/
theorem thermalWindow_tendsto_of_mass {ι : Type*} {l : Filter ι} {m u ρ : ℝ}
    {β L : ι → ℝ} {N : ι → ℕ} (hm : 0 < m) (hβ : ∀ i, 0 < β i)
    (hb : Tendsto β l atTop) (hy : Tendsto (fun i => L i / β i) l (𝓝 ρ))
    (hM : Tendsto (fun i => mass (N i) (L i / β i)) l (𝓝 1)) :
    Tendsto (fun i => thermalWindow m (β i) u (L i) (N i)) l
      (𝓝 (rotorContactSusceptibility m)) := by
  have h := ((hM.sub (hy.const_mul 2)).const_mul (rotorContactSusceptibility m)).add
    ((hy.const_mul 2).mul ((thermalVariance_tendsto hm).comp hb))
  have hc : rotorContactSusceptibility m * (1 - 2 * ρ) + 2 * ρ * rotorContactSusceptibility m =
      rotorContactSusceptibility m := by ring
  rw [hc] at h
  exact h.congr (fun i => (thermalWindow_exact hm (hβ i) u (L i) (N i)).2.symm)

/-- For `m > 0`, `0 < L ≤ β/2`, and `β → ∞`, the thermal average tends to the contact susceptibility
when `L/β` has a finite limit and `N L/β → ∞`. -/
theorem thermalWindow_infinite {ι : Type*} {l : Filter ι} {m u ρ : ℝ}
    {β L : ι → ℝ} {N : ι → ℕ} (hm : 0 < m) (hβ : ∀ i, 0 < β i)
    (hL : ∀ i, 0 < L i) (hL' : ∀ i, L i ≤ β i / 2)
    (hb : Tendsto β l atTop) (hy : Tendsto (fun i => L i / β i) l (𝓝 ρ))
    (hr : Tendsto (fun i => (N i : ℝ) * (L i / β i)) l atTop) :
    Tendsto (fun i => thermalWindow m (β i) u (L i) (N i)) l
      (𝓝 (rotorContactSusceptibility m)) :=
  thermalWindow_tendsto_of_mass hm hβ hb hy (mass_infinite (fun i => div_pos (hL i) (hβ i))
    (fun i => (div_le_iff₀ (hβ i)).mpr (by linarith [hL' i])) hr)

/-- For `m > 0` and positive periods tending to infinity, assume `N L/β → ∞` and `L/β → ρ ∈ (0,1)`.
The normalized thermal average tends to the contact susceptibility, including when `ρ = 1/2` is
approached from either side. -/
theorem thermalWindow_fraction {ι : Type*} {l : Filter ι} {m u ρ : ℝ}
    {β L : ι → ℝ} {N : ι → ℕ} (hm : 0 < m) (hβ : ∀ i, 0 < β i)
    (hb : Tendsto β l atTop) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hy : Tendsto (fun i => L i / β i) l (𝓝 ρ))
    (hr : Tendsto (fun i => (N i : ℝ) * (L i / β i)) l atTop) :
    Tendsto (fun i => thermalWindow m (β i) u (L i) (N i)) l
      (𝓝 (rotorContactSusceptibility m)) :=
  thermalWindow_tendsto_of_mass hm hβ hb hy (mass_between_periods hρ hρ' hy hr)


/-- For `m, β > 0`, the normalized window over one complete period is exactly the winding variance
per unit period, at every cutoff. -/
theorem thermalWindow_full {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (u : ℝ) (N : ℕ) :
    thermalWindow m β u (β / 2) N = thermalVariance m β := by
  rw [(thermalWindow_exact hm hβ u (β / 2) N).2,
    show β / 2 / β = 1 / 2 by field_simp, mass, full_mass]
  ring

theorem thermalWindow_full_tendsto {ι : Type*} {l : Filter ι} {m : ℝ} {β u : ι → ℝ}
    (hm : 0 < m) (hβ : ∀ i, 0 < β i) (hb : Tendsto β l atTop) (N : ι → ℕ) :
    Tendsto (fun i => thermalWindow m (β i) (u i) (β i / 2) (N i)) l
      (𝓝 (rotorContactSusceptibility m)) := by
  simp_rw [fun i => thermalWindow_full hm (hβ i) (u i) (N i)]
  exact (thermalVariance_tendsto hm).comp hb

end ThermalWindows

section Pairings

/-- Extending the derivative by constant endpoint values and integrating gives a global
`C¹` extension from a nondegenerate closed interval. -/
theorem extend_test {β : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 β)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ Set.EqOn g f (Set.Icc 0 β) := by
  let q := derivWithin f (Set.Icc 0 β)
  let v := Set.IccExtend hβ.le ((Set.Icc 0 β).domRestrict q)
  have hc : Continuous v :=
    continuous_IccExtend_iff.mpr ((hf.continuousOn_derivWithin (uniqueDiffOn_Icc hβ)
      le_rfl).domRestrict)
  have hv {x : ℝ} (hx : x ∈ Set.Icc 0 β) : v x = q x :=
    Set.IccExtend_of_mem hβ.le _ hx
  let g := fun x : ℝ => (∫ t in (0:ℝ)..x, v t) + f 0
  have hd (x : ℝ) : HasDerivAt g (v x) x :=
    ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt).add_const (f 0)
  refine ⟨g, contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩, ?_⟩
  · rwa [show deriv g = v from funext (fun x => (hd x).deriv)]
  · intro x hx
    have H : (∫ t in (0:ℝ)..x, v t) = f x - f 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hf.continuousOn.mono (Set.Icc_subset_Icc_right hx.2)) _ (hc.intervalIntegrable _ _)
      intro t ht
      have htβ := ht.2.trans_le hx.2
      have ht' : t ∈ Set.Icc 0 β := ⟨ht.1.le, htβ.le⟩
      rw [hv ht']
      exact ((hf.differentiableOn (by decide) t ht').hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 htβ)
    exact (congrArg (· + f 0) H).trans (sub_add_cancel _ _)

theorem eq_on_window {β a b : ℝ} {f g : ℝ → ℝ}
    (h : Set.EqOn g f (Set.Icc 0 β)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ β) :
    Set.EqOn g f (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  exact h.mono (Set.Icc_subset_Icc ha hb)

/-- For `m, β > 0`, `u ∈ [0,β]` and `0 ≤ a < b ≤ β`, the fixed-endpoint pairing as `N → ∞` requires
only a test function of class `C¹` on the closed interval `[0,β]`. -/
theorem fixed_pairing_on {m β u a b : ℝ} (hm : 0 < m) (hβ : 0 < β) (d : ℝ)
    (hu : u ∈ Set.Icc 0 β) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ β) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 β)) :
    Tendsto (fun N => ∫ t in a..b, fixedCorrelator m β d N t u * f t) atTop
      (𝓝 (rotorContactSusceptibility m * (fixedWeight β u a b * f u) +
        rotorSmoothTerm m β d * ∫ t in a..b, f t)) := by
  obtain ⟨g, hg, he⟩ := extend_test hβ hf
  have hw := eq_on_window he ha hab.le hb
  have h := fixed_pairing hm hβ d hu ha hab hb hg
  rw [he hu, intervalIntegral.integral_congr hw] at h
  exact h.congr fun N => intervalIntegral.integral_congr fun t ht => congrArg
    (fixedCorrelator m β d N t u * ·) (hw ht)

/-- For `m, β > 0`, `u ∈ [0,β]` and `0 ≤ a < b ≤ β`, the periodic pairing as `N → ∞` holds for tests
of class `C¹` on the closed interval `[0,β]`. -/
theorem periodic_pairing_on {m β u a b : ℝ} (hm : 0 < m) (hβ : 0 < β) (d : ℝ)
    (hu : u ∈ Set.Icc 0 β) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ β) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 β)) :
    Tendsto (fun N => ∫ t in a..b, modeVelocity m β d N t u * f t) atTop
      (𝓝 (rotorContactSusceptibility m * periodicTerm β u a b f +
        rotorSmoothTerm m β d * ∫ t in a..b, f t)) := by
  obtain ⟨g, hg, he⟩ := extend_test hβ hf
  have hw := eq_on_window he ha hab.le hb
  have h := periodic_pairing hm hβ d hu ha hab hb hg
  have ht : periodicTerm β u a b g = periodicTerm β u a b f := by
    simp only [periodicTerm, he (Set.left_mem_Icc.mpr hβ.le),
      he (Set.right_mem_Icc.mpr hβ.le), he hu]
  rw [ht, intervalIntegral.integral_congr hw] at h
  exact h.congr fun N => intervalIntegral.integral_congr fun t hmem => congrArg
    (modeVelocity m β d N t u * ·) (hw hmem)

/-- For an endpoint insertion the two contact terms agree exactly when the endpoint
values included by the window coincide, counting an excluded endpoint as zero. -/
theorem contact_agree_iff {β u a b : ℝ} (f : ℝ → ℝ) :
    fixedWeight β u a b * f u = periodicTerm β u a b f ↔
      (u ≠ 0 ∧ u ≠ β) ∨ (if a = 0 then f 0 else 0) = (if b = β then f β else 0) := by
  by_cases hu : u = 0
  · subst u
    by_cases ha : a = 0 <;> by_cases hb : b = β <;>
      simp [fixedWeight, periodicTerm, ha, hb] <;> constructor <;> intro h <;> linarith
  by_cases hu' : u = β
  · subst u
    by_cases ha : a = 0 <;> by_cases hb : b = β <;>
      simp [fixedWeight, periodicTerm, ha, hb, hu] <;> constructor <;> intro h <;> linarith
  · simp [fixedWeight, periodicTerm, hu, hu']

/-- With positive mass the common susceptibility cancels, so the complete pairing limits
satisfy the same criterion. -/
theorem pairing_limits_agree_iff {m β u a b : ℝ} (hm : 0 < m) (d : ℝ) (f : ℝ → ℝ) :
    rotorContactSusceptibility m * (fixedWeight β u a b * f u) +
        rotorSmoothTerm m β d * (∫ t in a..b, f t) =
      rotorContactSusceptibility m * periodicTerm β u a b f +
        rotorSmoothTerm m β d * (∫ t in a..b, f t) ↔
      (u ≠ 0 ∧ u ≠ β) ∨ (if a = 0 then f 0 else 0) = (if b = β then f β else 0) := by
  have hc : 0 < rotorContactSusceptibility m := by unfold rotorContactSusceptibility; positivity
  rw [add_left_inj, mul_right_inj' hc.ne', contact_agree_iff]

end Pairings

def fixed_centered_exact_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.fixed_centered_exact"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def fixed_centered_boundary_provenance : ProvenanceRecord :=
  { fixed_centered_exact_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.fixed_centered_boundary" }

def fixed_centered_interior_provenance : ProvenanceRecord :=
  { fixed_centered_exact_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.fixed_centered_interior" }

def fixed_centered_contact_iff_provenance : ProvenanceRecord :=
  { fixed_centered_exact_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.fixed_centered_contact_iff" }

def fixed_centered_crossings_provenance : ProvenanceRecord :=
  { fixed_centered_exact_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.fixed_centered_crossings" }

def fixed_centered_crossings_with_drift_provenance : ProvenanceRecord :=
  { fixed_centered_exact_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.fixed_centered_crossings_with_drift" }

def fixed_pairing_on_provenance : ProvenanceRecord :=
  { fixed_centered_exact_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.fixed_pairing_on" }

def periodic_pairing_on_provenance : ProvenanceRecord :=
  { fixed_centered_exact_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.periodic_pairing_on" }

def contact_agree_iff_provenance : ProvenanceRecord :=
  { fixed_centered_exact_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.contact_agree_iff" }

def pairing_limits_agree_iff_provenance : ProvenanceRecord :=
  { fixed_centered_exact_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.pairing_limits_agree_iff" }

def wrapping_window_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.wrapping_window"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
    latexLabel := none
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def drift_infinite_iff_provenance : ProvenanceRecord :=
  { wrapping_window_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.drift_infinite_iff" }

def thermalWindow_exact_provenance : ProvenanceRecord :=
  { wrapping_window_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.thermalWindow_exact" }

def thermalWindow_infinite_provenance : ProvenanceRecord :=
  { wrapping_window_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.thermalWindow_infinite" }

def thermalWindow_fraction_provenance : ProvenanceRecord :=
  { wrapping_window_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.thermalWindow_fraction" }

def thermalWindow_full_provenance : ProvenanceRecord :=
  { wrapping_window_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.thermalWindow_full" }

def thermalWindow_full_tendsto_provenance : ProvenanceRecord :=
  { wrapping_window_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_139.thermalWindow_full_tendsto" }

end LeanHEP.Topics.StrongCP.Extensions.T001_139
