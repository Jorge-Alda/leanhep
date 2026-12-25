import LeanHEP.Topics.StrongCP.Extensions.T001_142

/-!
# Threshold paths and boundary cases for the equal-mass layer

Checks of T001-142 (Ai:2025quf#EQ-06, #LIMIT-01, #CLAIM-02). The limiting mass is `a = 1` and
the path is `b n = 1 + 1/(n+1)`, `c n = n + 1`, so that `c n * |b n - 1| = 1` equals the squared
limiting mass for every `n`. The total angle is `π - t n`.

* `flat_threshold`, `unit_slope`: on this path the error tends to zero for `t n = 0` and to a
  positive number for `t n = b n - 1`.
* `vanishing_slope`: it also tends to zero for the nonzero displacements `t n = 1/(n+1)^2`.
* `flat_iff_liminf`: the zero-slope criterion of T001-142 as an inequality for a lower limit.
* `zeroScale_current`: the limit of `|a sin u|` in the joint limit when the scaled radius tends
  to zero.
* `singlet_boundary`: a global minimum at which the lower eigenvalue and the equal-phase curvature
  both vanish.

Signed-By: @philip-soerensen-physics | model: claude-opus-5-6 | effort: xhigh
-/

open Real Set Filter Topology
open LeanHEP.Topics.StrongCP.ChiralVacuumClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_116
open LeanHEP.Topics.StrongCP.Extensions.T001_142

noncomputable section
namespace LeanHEP.Topics.StrongCP.Audits.R001_142

/-- Second mass on the test path. -/
def mass (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

/-- Reduced coupling on the test path. -/
def coupling (n : ℕ) : ℝ := (n : ℝ) + 1

theorem mass_pos (n : ℕ) : 0 < mass n := by unfold mass; positivity

theorem coupling_pos (n : ℕ) : 0 < coupling n := by unfold coupling; positivity

theorem mass_ne (n : ℕ) : mass n ≠ 1 := by
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  unfold mass
  linarith

theorem mass_tendsto : Tendsto mass atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1

theorem coupling_tendsto : Tendsto coupling atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- The product sits exactly at the squared limiting mass. -/
theorem product_eq (n : ℕ) : coupling n * |mass n - 1| = 1 := by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [show mass n - 1 = 1 / ((n : ℝ) + 1) by unfold mass; ring, abs_of_pos (by positivity)]
  unfold coupling
  field_simp

/-- Global minima exist on the test path for every sequence of displacements. -/
theorem minimizers_exist (t : ℕ → ℝ) : ∃ u v : ℕ → ℝ, ∀ n,
    IsGlobalMinimizer (reducedPotential 1 (mass n) (coupling n) (π - t n)) (u n) (v n) := by
  choose u v h using fun n => reduced_attained 1 (mass n) (coupling n) (π - t n)
  exact ⟨u, v, h⟩

/-- At total angle `π` the error tends to zero although the product stays equal to one. -/
theorem flat_threshold {u v : ℕ → ℝ}
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential 1 (mass n) (coupling n) π) (u n) (v n)) :
    Tendsto (fun n => |1 * sin (u n) - largeLambdaSineFormula 1 (mass n) π|) atTop (𝓝 0) := by
  apply (flat_joint_zero_iff one_pos mass_pos coupling_pos mass_tendsto coupling_tendsto hm).2
  intro r hr
  filter_upwards with n
  rw [product_eq]
  linarith

/-- With the same masses and couplings, displacement `b - 1` from `π` gives a positive limit. -/
theorem unit_slope {u v : ℕ → ℝ}
    (hm : ∀ n, IsGlobalMinimizer
      (reducedPotential 1 (mass n) (coupling n) (π - 1 * (mass n - 1))) (u n) (v n)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => |1 * sin (u n) -
      largeLambdaSineFormula 1 (mass n) (π - 1 * (mass n - 1))|) atTop (𝓝 L) := by
  have hp : Tendsto (fun n => coupling n * |mass n - 1|) atTop (𝓝 1) := by
    simp only [product_eq, tendsto_const_nhds]
  obtain ⟨x, ⟨hx, hl⟩, -⟩ := signed_joint_finite one_pos mass_pos coupling_pos mass_tendsto
    coupling_tendsto (.of_forall mass_ne) zero_le_one hp hm
  refine ⟨_, ?_, hl⟩
  have h2 : √(1 + (1 * 1 : ℝ) ^ 2) = √2 := by norm_num
  have h1 : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  rw [h2] at hx ⊢
  simp only [one_mul, one_pow, abs_one] at hx ⊢
  have hS : √2 / (√2 + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hH : 1 / √2 < 1 := (div_lt_one (by positivity)).2 h1
  have hpos := (layer_error_positive_iff (a := 1) one_pos ⟨by positivity, hS.le⟩
    ⟨by positivity, hH.le⟩ hx).2 ⟨hS, hH, Or.inl (by positivity)⟩
  simpa using hpos

/-- The nonzero displacements `1/(n+1)^2` from `π` give a vanishing error on the same path, where
the product stays equal to one. So the criterion of `signed_joint_zero_iff` for a fixed nonzero
slope does not extend to nonzero slopes that tend to zero. -/
theorem vanishing_slope {u v : ℕ → ℝ}
    (hm : ∀ n, IsGlobalMinimizer
      (reducedPotential 1 (mass n) (coupling n) (π - (1 / ((n : ℝ) + 1)) ^ 2)) (u n) (v n)) :
    (∀ n : ℕ, (1 / ((n : ℝ) + 1)) ^ 2 ≠ 0) ∧
    Tendsto (fun n => |1 * sin (u n) -
      largeLambdaSineFormula 1 (mass n) (π - (1 / ((n : ℝ) + 1)) ^ 2)|) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by simpa using he.pow 2
  refine ⟨fun n => by positivity, ?_⟩
  apply (arbitrary_layer_zero_iff one_pos mass_pos coupling_pos mass_tendsto coupling_tendsto
    ht hm).2
  -- upper bound for the test: the direction is at most `b * e`, the scale at least `1/(1+b^2)`
  have hb : Tendsto (fun n : ℕ => mass n * (1 / ((n : ℝ) + 1)) +
      max (1 - 2 * (1 / (1 + mass n ^ 2))) 0) atTop (𝓝 0) := by
    have hq : Tendsto (fun n => 1 / (1 + mass n ^ 2)) atTop (𝓝 (1 / (1 + 1 ^ 2))) :=
      tendsto_const_nhds.div ((mass_tendsto.pow 2).const_add 1) (by norm_num)
    have h := (mass_tendsto.mul he).add
      (((hq.const_mul 2).const_sub 1).max (tendsto_const_nhds (x := (0 : ℝ))))
    rwa [show (1 : ℝ) * 0 + max (1 - 2 * (1 / (1 + 1 ^ 2))) 0 = 0 by norm_num] at h
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hb
  · have hs := scale_mem 1 (mass_pos n) (coupling_pos n) ((1 / ((n : ℝ) + 1)) ^ 2)
    have hd := dir_mem 1 (mass n) ((1 / ((n : ℝ) + 1)) ^ 2)
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hd.2))
      (add_nonneg hd.1 (le_max_right _ _))
  · set e : ℝ := 1 / ((n : ℝ) + 1) with hedef
    have hepos : 0 < e := by positivity
    have hbp := mass_pos n
    have hcp := coupling_pos n
    have hbe : mass n - 1 = e := by unfold mass; ring
    have hce : coupling n * e = 1 := by
      have := product_eq n
      rwa [hbe, abs_of_pos hepos] at this
    have hs := scale_mem 1 hbp hcp (e ^ 2)
    have hd := dir_mem 1 (mass n) (e ^ 2)
    -- the radius is at least the mass difference
    have hr : e ≤ rad 1 (mass n) (e ^ 2) := by
      apply (sq_le_sq₀ hepos.le (rad_nonneg ..)).1
      rw [rad_sq, ← hbe]
      nlinarith [sin_sq_add_cos_sq (e ^ 2), cos_le_one ((mass n - 1) ^ 2),
        sin_sq_add_cos_sq ((mass n - 1) ^ 2)]
    have hrp := hepos.trans_le hr
    have hdir : dir 1 (mass n) (e ^ 2) ≤ mass n * e := by
      unfold dir
      rw [div_le_iff₀ hrp, abs_mul, abs_of_pos hbp, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hbp.le
      calc |sin (e ^ 2)| ≤ |e ^ 2| := abs_sin_le_abs
        _ = e * e := by rw [abs_of_nonneg (sq_nonneg e), sq]
        _ ≤ _ := mul_le_mul_of_nonneg_left hr hepos.le
    have hscale : 1 / (1 + mass n ^ 2) ≤ scale 1 (mass n) (coupling n) (e ^ 2) := by
      have hq : 1 ≤ coupling n * rad 1 (mass n) (e ^ 2) :=
        hce.symm.le.trans (mul_le_mul_of_nonneg_left hr hcp.le)
      rw [scale_from_product hcp, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg (mass n))]
    unfold layerTest
    have h1 : (1 - scale 1 (mass n) (coupling n) (e ^ 2)) * (1 - dir 1 (mass n) (e ^ 2)) ≤ 1 :=
      by nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hd.2), hd.1]
    have h2 : 0 ≤ dir 1 (mass n) (e ^ 2) +
        max (1 - 2 * scale 1 (mass n) (coupling n) (e ^ 2)) 0 :=
      add_nonneg hd.1 (le_max_right _ _)
    calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ _ := by
        rw [one_mul]
        exact add_le_add hdir (max_le_max (by linarith) le_rfl)

/-- The condition in `flat_joint_zero_iff`, with `A = a²` and `q n = c n * |b n - a|`, says that
`A ≤ liminf q`. The lower limit is taken in the extended reals and covers unbounded `q`. -/
theorem flat_iff_liminf (A : ℝ) (q : ℕ → ℝ) :
    (∀ r : ℝ, r < A → ∀ᶠ n in atTop, r < q n) ↔
      (A : EReal) ≤ liminf (fun n => (q n : EReal)) atTop := by
  rw [le_liminf_iff]
  constructor
  · intro h y hy
    induction y with
    | bot => exact .of_forall fun n => EReal.bot_lt_coe _
    | coe r =>
      filter_upwards [h r (EReal.coe_lt_coe_iff.1 hy)] with n hn
      exact EReal.coe_lt_coe_iff.2 hn
    | top => exact absurd hy (not_lt.2 le_top)
  · intro h r hr
    filter_upwards [h r (EReal.coe_lt_coe_iff.2 hr)] with n hn
    exact EReal.coe_lt_coe_iff.1 hn

/-- For positive `b` and `c` with `b → a > 0`, `c → ∞` and `t → 0`, suppose the scaled radius tends
to zero. Then `|a sin u|` at the global minima tends to `a`, whether or not the direction
converges. -/
theorem zeroScale_current {a : ℝ} {b c t u v : ℕ → ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop) (ht : Tendsto t atTop (𝓝 0))
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (π - t n)) (u n) (v n))
    (hS : Tendsto (fun n => scale a (b n) (c n) (t n)) atTop (𝓝 0)) :
    Tendsto (fun n => |a * sin (u n)|) atTop (𝓝 a) := by
  have hden : Tendsto (fun n => c n - b n) atTop atTop := by
    simpa [sub_eq_add_neg] using hc'.atTop_add hb'.neg
  have herr : Tendsto (fun n => 2 * (|t n| + b n / (c n - b n))) atTop (𝓝 0) := by
    simpa using (ht.abs.add (hb'.div_atTop hden)).const_mul 2
  have hbound : Tendsto (fun n => 4 * (scale a (b n) (c n) (t n) +
      2 * (|t n| + b n / (c n - b n)))) atTop (𝓝 0) := by
    simpa using (hS.add herr).const_mul 4
  have hcos : Tendsto (fun n => cos (u n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => sq_nonneg _) ?_ hbound
    filter_upwards [hden.eventually_gt_atTop 0, hS.eventually_lt_const (show (0 : ℝ) < 1 / 2 by
      norm_num)] with n hn hs
    have hmem : |cos (u n)| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_cos_le_one _⟩
    have hd := dir_mem a (b n) (t n)
    have hsm := scale_mem a (hb n) (hc n) (t n)
    have hp := layer_profile_bound (hb n) (sub_pos.1 hn) (hm n) (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from
      ⟨le_rfl, zero_le_one⟩)
    have hal := alignment_le_one hd hmem
    have h0 : 0 ≤ profile (scale a (b n) (c n) (t n)) (dir a (b n) (t n)) 0 := by
      simpa [profile, arcY] using mul_nonneg hsm.1 hd.1
    unfold profile at hp h0
    rw [sq_abs] at hp
    nlinarith [mul_le_mul_of_nonneg_left hal hsm.1, sq_nonneg (cos (u n))]
  have hsin : Tendsto (fun n => √(1 - cos (u n) ^ 2)) atTop (𝓝 1) := by
    simpa using (hcos.const_sub 1).sqrt
  have := hsin.const_mul a
  rw [mul_one] at this
  refine this.congr fun n => ?_
  rw [abs_mul, abs_of_pos ha, abs_sin_eq_sqrt_one_sub_cos_sq]

/-- With `f = B = 1`, both masses equal to two, coupling one half, `θ = 0` and `ξ = π`, the origin
is a global minimum. The lower eigenvalue and the equal-phase curvature vanish there, while the
upper eigenvalue is four. The inequality `0 ≤ A + B + 4K` of `spectrum_classification` is
therefore attained. -/
theorem singlet_boundary :
    IsGlobalMinimizer (chiralCondensatePotential 1 1 2 2 (1 / 2) 0 π) 0 0 ∧
    lightEigenvalue 1 1 2 2 (1 / 2) 0 π 0 0 = 0 ∧
    etaPrimeMassSq 1 1 2 2 (1 / 2) 0 π 0 0 = 0 ∧
    heavyEigenvalue 1 1 2 2 (1 / 2) 0 π 0 0 = 4 := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  refine ⟨fun x y => ?_, ?_, ?_, ?_⟩
  · have hc : cos (π - x - y) = 1 - 2 * cos ((x + y) / 2) ^ 2 := by
      rw [sub_sub, cos_pi_sub, cos_sq, mul_div_cancel₀ _ two_ne_zero]
      ring
    have hs := cos_add_cos x y
    simp only [chiralCondensatePotential, sub_zero, cos_pi, zero_div, zero_add, cos_zero, hc]
    nlinarith [sq_nonneg (cos ((x + y) / 2) - cos ((x - y) / 2)),
      sin_sq_add_cos_sq ((x - y) / 2), sq_nonneg (sin ((x - y) / 2))]
  · norm_num [lightEigenvalue, h4]
  · norm_num [etaPrimeMassSq]
  · norm_num [heavyEigenvalue, h4]

end LeanHEP.Topics.StrongCP.Audits.R001_142
