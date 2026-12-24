import Mathlib
import LeanHEP.Topics.StrongCP.Extensions.T001_134
import LeanHEP.Common.Provenance

/-!
# The two-flavour stationary current near equal masses and total angle π

Ai:2025quf, arXiv:2511.04216v1, clearingcomment.tex lines 203–209 and 218.

Write the total angle as π − t. The variables `rad`, `dir` and `scale` describe the
length, direction and relative strength of the two terms in the reduced potential.
In the joint limit we take global minima with positive a, b and c, as b tends to a,
t tends to zero and c tends to infinity. The fixed-coupling results hold c positive and fixed.
The minimizing phases can be chosen independently at each index. The comparison below concerns the absolute error of the source formula.

At equal positive masses and t = 0 the inverse-mass expression has a vanishing
denominator. The exact-centre theorem states its value under Lean's division convention.
The punctured limit has its own statement. The estimates near π extend beyond the
first quadrant specified in clearingcomment.tex, line 203.

@arossia94 | gpt-6.2-astra | ultra
-/

open Real Set Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.ChiralVacuumClassification LeanHEP.Topics.StrongCP.Extensions.T001_116

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_142


noncomputable def arcY (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

noncomputable def profile (s h x : ℝ) : ℝ :=
  s * (arcY h * x + h * arcY x) - (1 - s) * x ^ 2 / 2

def IsProfileMax (s h x : ℝ) : Prop :=
  x ∈ Icc (0 : ℝ) 1 ∧ ∀ z ∈ Icc (0 : ℝ) 1, profile s h z ≤ profile s h x

theorem arcY_nonneg (x : ℝ) : 0 ≤ arcY x := Real.sqrt_nonneg _

theorem arcY_sq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : arcY x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])

theorem arcY_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : arcY x ∈ Icc (0 : ℝ) 1 :=
  ⟨arcY_nonneg _, by nlinarith [arcY_sq hx, sq_nonneg x]⟩

theorem arcY_arcY {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : arcY (arcY x) = x := by
  unfold arcY
  rw [show (√(1 - x ^ 2)) ^ 2 = 1 - x ^ 2 from arcY_sq hx, sub_sub_cancel,
    Real.sqrt_sq hx.1]

theorem alignment_le_one {h x : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : arcY h * x + h * arcY x ≤ 1 := by
  nlinarith [arcY_sq hh, arcY_sq hx, sq_nonneg (arcY h - x), sq_nonneg (h - arcY x)]

theorem alignment_eq_one {h x : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (he : 1 ≤ arcY h * x + h * arcY x) : x = arcY h := by
  have he' : (x - arcY h) ^ 2 ≤ 0 := by
    nlinarith [arcY_sq hh, arcY_sq hx, sq_nonneg (h - arcY x)]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm he' (sq_nonneg _)))

theorem aligned_profile (s : ℝ) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    profile s h (arcY h) = s - (1 - s) * (arcY h) ^ 2 / 2 := by
  unfold profile
  rw [arcY_arcY hh, show arcY h * arcY h + h * h = 1 by nlinarith [arcY_sq hh], mul_one]

theorem arcY_midpoint {x z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    (arcY x + arcY z) / 2 ≤ arcY ((x + z) / 2) := by
  have hm : (x + z) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩
  have hsq : ((arcY x + arcY z) / 2) ^ 2 ≤ (arcY ((x + z) / 2)) ^ 2 := by
    nlinarith [arcY_sq hx, arcY_sq hz, arcY_sq hm, sq_nonneg (x - z),
      sq_nonneg (arcY x - arcY z)]
  exact le_of_sq_le_sq hsq (arcY_nonneg _)

theorem full_profileMax {h x : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (hm : IsProfileMax 1 h x) : x = arcY h := by
  apply alignment_eq_one hh hm.1
  have he := hm.2 _ (arcY_mem hh)
  rw [aligned_profile _ hh] at he
  simpa [profile] using he

theorem existsUnique_profileMax {s h : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hh : h ∈ Icc (0 : ℝ) 1) : ∃! x, IsProfileMax s h x := by
  have hc : Continuous (profile s h) := by unfold profile arcY; fun_prop
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hc.continuousOn
  have hm : IsProfileMax s h x := ⟨hx, isMaxOn_iff.mp hmax⟩
  refine ⟨x, hm, ?_⟩
  intro z hz
  by_cases hs1 : s = 1
  · subst s
    exact (full_profileMax hh hz).trans (full_profileMax hh hm).symm
  by_contra hne
  have hmemb : (x + z) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hx.1, hz.1.1], by linarith [hx.2, hz.1.2]⟩
  have hav := hm.2 _ hmemb
  have heq := hz.2 _ hx
  have hstrict := mul_pos (sub_pos.mpr (lt_of_le_of_ne hs.2 hs1))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hconc := mul_nonneg (mul_nonneg hs.1 hh.1)
    (sub_nonneg.mpr (arcY_midpoint hx hz.1))
  unfold profile at hav heq
  nlinarith only [hav, heq, hstrict, hconc]

theorem profileMax_arcY_ge {s h x : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hh : h ∈ Icc (0 : ℝ) 1) (hm : IsProfileMax s h x) : h ≤ arcY x := by
  by_cases hs1 : s = 1
  · subst s
    rw [full_profileMax hh hm, arcY_arcY hh]
  have hx : x ≤ arcY h := by
    by_contra! hlt
    have hsq : (arcY h) ^ 2 < x ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < x + arcY h by linarith [arcY_nonneg h])]
    have hc := hm.2 _ (arcY_mem hh)
    rw [aligned_profile s hh] at hc
    unfold profile at hc
    nlinarith only [hc, mul_nonneg hs.1 (sub_nonneg.mpr (alignment_le_one hh hm.1)),
      mul_pos (sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)) (sub_pos.mpr hsq)]
  apply le_of_sq_le_sq _ (arcY_nonneg _)
  nlinarith [arcY_sq hh, arcY_sq hm.1, mul_nonneg (sub_nonneg.mpr hx)
    (add_nonneg (arcY_nonneg h) hm.1.1)]


theorem zero_profileMax_at_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsProfileMax s 0 1 ↔ 1 / 2 ≤ s := by
  constructor
  · intro hm
    by_contra! hsmall
    have hden : 0 < 1 - s := by linarith
    let z := s / (1 - s)
    have hz0 : 0 ≤ z := div_nonneg hs.1 hden.le
    have hz1 : z < 1 := (div_lt_one hden).mpr (by linarith)
    have hrel : (1 - s) * z = s := by dsimp [z]; field_simp [hden.ne']
    have hcomp := hm.2 z ⟨hz0, hz1.le⟩
    simp [profile, arcY] at hcomp
    have hstrict := mul_pos hden (sq_pos_of_pos (sub_pos.mpr hz1))
    nlinarith only [hcomp, hrel, congrArg (· * z) hrel, hstrict]
  · intro hlarge
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    intro z hz
    have hfac : 0 ≤ 2 * s - (1 - s) * (1 + z) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hz.2)]
    simp [profile, arcY]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz.2) hfac]

theorem interior_anchor_forces_full {s h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (hh0 : 0 < h) (hh1 : h < 1) (hm : IsProfileMax s h (arcY h)) : s = 1 := by
  let a := arcY h
  have ha0 : 0 < a := Real.sqrt_pos.2 (by nlinarith [mul_pos (sub_pos.mpr hh1) (by linarith : 0 < 1 + h)])
  have ha1 : a < 1 := by have := arcY_sq hh; change arcY h < 1; nlinarith [sq_pos_of_pos hh0]
  have hrad : 1 - a ^ 2 = h ^ 2 := by dsimp [a]; linarith [arcY_sq hh]
  have hdx : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * a)) a := by
    convert (hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_id a).pow 2) using 1
    · rfl
    · norm_num
  have hdy : HasDerivAt arcY (-(2 * a) / (2 * h)) a := by
    have hd := hdx.sqrt (by rw [hrad]; positivity)
    change HasDerivAt arcY (-(2 * a) / (2 * arcY a)) a at hd
    rwa [show arcY a = h from arcY_arcY hh] at hd
  have hd := ((((hasDerivAt_id a).const_mul a).add (hdy.const_mul h)).const_mul s).sub
    ((((hasDerivAt_id a).pow 2).const_mul (1 - s)).div_const 2)
  have hp : HasDerivAt (profile s h) (-(1 - s) * a) a := by
    convert hd using 1
    · rfl
    · dsimp
      field_simp [hh0.ne']
      ring
  have hloc := (isMaxOn_iff.mpr hm.2).isLocalMax (Icc_mem_nhds ha0 ha1)
  have he := hp.deriv.symm.trans hloc.deriv_eq_zero
  rcases mul_eq_zero.mp he with hz | hz
  · linarith
  · exact (ha0.ne' hz).elim

theorem profileMax_arcY_eq_iff {s h x : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hh : h ∈ Icc (0 : ℝ) 1) (hm : IsProfileMax s h x) :
    arcY x = h ↔ s = 1 ∨ h = 1 ∨ (h = 0 ∧ 1 / 2 ≤ s) := by
  constructor
  · intro he
    have he' : x = arcY h := by rw [← he, arcY_arcY hm.1]
    rw [he'] at hm
    by_cases hh1 : h = 1
    · exact Or.inr (Or.inl hh1)
    by_cases hh0 : h = 0
    · exact Or.inr (Or.inr ⟨hh0, (zero_profileMax_at_one hs).mp (by simpa [hh0, arcY] using hm)⟩)
    exact Or.inl (interior_anchor_forces_full hh (lt_of_le_of_ne hh.1 (Ne.symm hh0))
      (lt_of_le_of_ne hh.2 hh1) hm)
  · rintro (rfl | rfl | ⟨rfl, hlarge⟩)
    · rw [full_profileMax hh hm, arcY_arcY hh]
    · exact le_antisymm (arcY_mem hm.1).2 (profileMax_arcY_ge hs hh hm)
    · have huniq := existsUnique_profileMax hs hh
      have hx := huniq.unique hm ((zero_profileMax_at_one hs).mpr hlarge)
      simp [hx, arcY]

noncomputable def profileMaximizer (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  let he := (existsUnique_profileMax p.1.property p.2.property).exists
  ⟨he.choose, he.choose_spec.1⟩

theorem profileMaximizer_spec (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    IsProfileMax p.1 p.2 (profileMaximizer p) :=
  (existsUnique_profileMax p.1.property p.2.property).exists.choose_spec

theorem continuous_profileMaximizer : Continuous profileMaximizer := by
  apply continuous_of_isClosed_graph
  let I := Icc (0 : ℝ) 1
  have he : profileMaximizer.graph =
      ⋂ z : I, {q : (I × I) × I | profile q.1.1 q.1.2 z ≤ profile q.1.1 q.1.2 q.2} := by
    ext ⟨p, x⟩
    rw [Set.mem_iInter]
    change profileMaximizer p = x ↔ ∀ z : I, profile p.1 p.2 z ≤ profile p.1 p.2 x
    constructor
    · rintro rfl z
      exact (profileMaximizer_spec p).2 _ z.property
    · intro hm
      apply Subtype.ext
      apply (existsUnique_profileMax p.1.property p.2.property).unique (profileMaximizer_spec p)
      exact ⟨x.property, fun z hz => hm ⟨z, hz⟩⟩
  rw [he]
  apply isClosed_iInter
  intro z
  apply isClosed_le <;> unfold profile arcY <;> fun_prop

def rad (a b t : ℝ) : ℝ := √((a-b*cos t)^2+(b*sin t)^2)

def dir (a b t : ℝ) : ℝ := |b*sin t| / rad a b t

def scale (a b c t : ℝ) : ℝ := rad a b t / (rad a b t + b^2/c)

theorem rad_sq (a b t : ℝ) : rad a b t ^ 2 = (a-b*cos t)^2+(b*sin t)^2 :=
  sq_sqrt (by positivity)

theorem rad_nonneg (a b t : ℝ) : 0 ≤ rad a b t := sqrt_nonneg _

theorem dir_mem (a b t : ℝ) : dir a b t ∈ Set.Icc (0:ℝ) 1 := by
  have hr := rad_nonneg a b t
  rcases hr.eq_or_lt with hz | hp
  · simp [dir, ← hz]
  · exact ⟨div_nonneg (abs_nonneg _) hr, (div_le_one hp).2 (abs_le_sqrt (by nlinarith [sq_nonneg (a-b*cos t)]))⟩

theorem scale_mem (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    scale a b c t ∈ Set.Icc (0:ℝ) 1 := by
  have hr := rad_nonneg a b t
  have hk : 0 < b^2/c := by positivity
  exact ⟨div_nonneg hr (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem rad_components (a b t : ℝ) :
    rad a b t * arcY (dir a b t) = |a-b*cos t| ∧ rad a b t * dir a b t = |b*sin t| := by
  have h := rad_sq a b t
  have h₀ := rad_nonneg a b t
  rcases h₀.eq_or_lt with hz | hp
  · rw [← hz] at h ⊢
    have h₁ : a-b*cos t = 0 := by nlinarith [sq_nonneg (b*sin t), sq_nonneg (a-b*cos t)]
    have h₂ : b*sin t = 0 := by nlinarith [sq_nonneg (a-b*cos t), sq_nonneg (b*sin t)]
    simp [h₁,h₂]
  · have hy : rad a b t * dir a b t = |b*sin t| := by
      unfold dir
      field_simp
    refine ⟨?_, hy⟩
    have hx := dir_mem a b t
    have hx' : 0 ≤ 1 - dir a b t ^ 2 := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2), hx.2]
    have hsq : (rad a b t * arcY (dir a b t)) ^ 2 = |a-b*cos t| ^ 2 := by
      rw [mul_pow, arcY, sq_sqrt hx', sq_abs]
      have hy' := congrArg (fun z : ℝ => z^2) hy
      simp only [mul_pow, sq_abs] at hy'
      nlinarith
    exact (sq_eq_sq₀ (mul_nonneg h₀ (sqrt_nonneg _)) (abs_nonneg _)).mp hsq

theorem layer_arc_cos (u : ℝ) : arcY |cos u| = |sin u| := by
  rw [arcY, sq_abs, ← abs_sin_eq_sqrt_one_sub_cos_sq]

def layerEnvelope (a b c t u : ℝ) : ℝ := a*cos u + radius b c (π-(t+u))

theorem layerEnvelope_max {a b c t u v : ℝ}
    (hm : IsGlobalMinimizer (reducedPotential a b c (π-t)) u v) (w : ℝ) :
    layerEnvelope a b c t w ≤ layerEnvelope a b c t u := by
  obtain ⟨y, hy⟩ := fixedSum_radius_attained b c (π-(t+w))
  have h := hm w y
  have hu := fixedSum_le_radius b c (π-(t+u)) v
  unfold reducedPotential at h
  rw [show π-t-u = π-(t+u) by ring, show π-t-w = π-(t+w) by ring] at h
  unfold layerEnvelope
  linarith

theorem layer_sin_sign {a b c t u v : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hm : IsGlobalMinimizer (reducedPotential a b c (π-t)) u v) :
    0 ≤ sin t * sin u := by
  have hh := layerEnvelope_max hm (-u)
  unfold layerEnvelope at hh
  rw [cos_neg] at hh
  have hr : radius b c (π-(t+-u)) ≤ radius b c (π-(t+u)) := by linarith
  have hh' := pow_le_pow_left₀ (radius_nonneg ..) hr 2
  rw [radius_sq, radius_sq, cos_pi_sub, cos_pi_sub, cos_add, cos_add, cos_neg, sin_neg] at hh'
  exact nonneg_of_mul_nonneg_right (a := 4*b*c) (b := sin t*sin u) (by nlinarith) (by positivity)

theorem layer_error_eq {a b c t u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : IsGlobalMinimizer (reducedPotential a b c (π-t)) u v) :
    |a*sin u - largeLambdaSineFormula a b (π-t)| = a*|arcY |cos u| - dir a b t| := by
  have hr := rad_nonneg a b t
  have hrad : radius a b (π-t) = rad a b t := by
    apply (sq_eq_sq₀ (radius_nonneg ..) hr).mp
    rw [radius_sq, rad_sq, cos_pi_sub]
    linear_combination -(b^2)*sin_sq_add_cos_sq t
  have hden : 1/a^2+1/b^2+2*cos (π-t)/(a*b) = (rad a b t/(a*b))^2 := by
    rw [div_pow, ← hrad, radius_sq]
    field_simp
    ring
  have hp : largeLambdaSineFormula a b (π-t) = a*(b*sin t/rad a b t) := by
    rw [largeLambdaSineFormula, hden, sqrt_sq (div_nonneg hr (mul_pos ha hb).le), sin_pi_sub,
      div_div_eq_mul_div]
    ring
  have hd : |b*sin t/rad a b t| = dir a b t := by rw [abs_div, abs_of_nonneg hr]; rfl
  rw [hp, ← mul_sub, abs_mul, abs_of_pos ha, layer_arc_cos, ← hd]
  congr 1
  have hs : 0 ≤ sin u * (b*sin t / rad a b t) := by
    rw [← mul_div_assoc]
    apply div_nonneg _ hr
    simpa only [mul_left_comm, mul_comm, mul_assoc] using (mul_nonneg hb.le (layer_sin_sign hb hc hm))
  generalize he : b*sin t / rad a b t = q at hs ⊢
  rcases le_total 0 (sin u) with hu | hu <;> rcases le_total 0 q with hq | hq
  · simp [abs_of_nonneg hu, abs_of_nonneg hq]
  · rcases hu.eq_or_lt with h | h
    · simp [← h]
    · have h' := nonneg_of_mul_nonneg_right hs h
      simp [abs_of_nonneg hu, abs_of_nonneg h']
  · rcases hq.eq_or_lt with h | h
    · simp [← h]
    · have h' := nonneg_of_mul_nonneg_left hs h
      simp [abs_of_nonneg h', abs_of_nonneg hq]
  · rw [abs_of_nonpos hu, abs_of_nonpos hq, neg_sub_neg, abs_sub_comm]

/-- Rationalized second-order term of the heavy-pair radius, with a uniform remainder. -/
theorem layer_root_bound {b c z R : ℝ} (hb : 0 < b) (hbc : b < c) (hz : |z| ≤ 1)
    (hR : 0 ≤ R) (hR2 : R^2 = c^2+b^2-2*b*c*z) :
    |R-c+b*z - (b^2/c)*(1-z^2)/2| ≤ (b^2/c)*(b/(c-b)) := by
  have hc := hb.trans hbc
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hz₂ : z^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-z) (by linarith : 0 ≤ 1+z)]
  have hL : c-b ≤ R := by
    apply (sq_le_sq₀ (sub_pos.mpr hbc).le hR).mp
    nlinarith [mul_nonneg (mul_pos hb hc).le (show 0 ≤ 1-z by linarith)]
  have hU : R ≤ c+b := by
    apply (sq_le_sq₀ hR (add_pos hc hb).le).mp
    nlinarith [mul_nonneg (mul_pos hb hc).le (show 0 ≤ 1+z by linarith)]
  let d := R-c+b*z
  let D := R+c-b*z
  have hlow : 2*(c-b) ≤ D := by
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left hu hb.le]
  have hD : 0 < D := by linarith
  have hdD : d*D = b^2*(1-z^2) := by dsimp [d,D]; nlinarith
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_left (by rw [hdD]; exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz₂)) hD
  have hcap : d*(c-b) ≤ b^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlow hd, mul_nonneg (sq_nonneg b) (sq_nonneg z),
      mul_nonneg hd (sub_pos.mpr hbc).le]
  have hgap : |2*c-D| ≤ 2*b := by
    apply abs_le.mpr
    dsimp [D]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl hb.le, mul_le_mul_of_nonneg_left hu hb.le]
  have hid : R-c+b*z-(b^2/c)*(1-z^2)/2 = d*(2*c-D)/(2*c) := by
    apply (eq_div_iff (by positivity : 2*c ≠ 0)).2
    change (d-_) * _ = _
    rw [show (d-(b^2/c)*(1-z^2)/2)*(2*c) = d*(2*c)-b^2*(1-z^2) by field_simp, ← hdD]
    ring
  rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2*c), abs_mul, abs_of_nonneg hd]
  apply (div_le_iff₀ (by positivity : 0 < 2*c)).2
  calc
    d*|2*c-D| ≤ d*(2*b) := mul_le_mul_of_nonneg_left hgap hd
    _ ≤ (b^2 / (c-b))*(2*b) := by
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (sub_pos.mpr hbc)).2 hcap) (by positivity)
    _ = _ := by field_simp

def layerModel (a b c t u : ℝ) : ℝ :=
  (a-b*cos t)*cos u + b*sin t*sin u - (b^2/c)*(cos u)^2/2

theorem layer_model_bound {a b c t u : ℝ} (hb : 0 < b) (hbc : b < c) :
    |layerEnvelope a b c t u - (c+(b^2/c)/2+layerModel a b c t u)| ≤
      (b^2/c)*(|t|+b/(c-b)) := by
  let z := cos (t+u)
  let R := radius b c (π-(t+u))
  have hz : |z| ≤ 1 := abs_le.mpr ⟨neg_one_le_cos _, cos_le_one _⟩
  have hr : R^2 = c^2+b^2-2*b*c*z := by dsimp [R,z]; rw [radius_sq, cos_pi_sub]; ring
  have h := layer_root_bound hb hbc hz (radius_nonneg ..) hr
  have he : |z-cos u| ≤ |t| := by simpa [z] using abs_cos_sub_cos_le (t+u) u
  have hs : |z+cos u| ≤ 2 := (abs_add_le ..).trans (by linarith [abs_le.mpr ⟨neg_one_le_cos u, cos_le_one u⟩])
  have hk : 0 ≤ b^2/c := div_nonneg (sq_nonneg _) (hb.trans hbc).le
  have hsq : |(b^2/c)*((cos u)^2-z^2)/2| ≤ (b^2/c)*|t| := by
    rw [show (b^2/c)*((cos u)^2-z^2)/2 = (b^2/c)*((cos u-z)*(z+cos u))/2 by ring,
      abs_div, abs_mul, abs_mul, abs_of_nonneg hk, abs_sub_comm (cos u) z]
    norm_num
    have hh := mul_le_mul he hs (abs_nonneg _) (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hh hk]
  have hid : layerEnvelope a b c t u - (c+(b^2/c)/2+layerModel a b c t u) =
      (R-c+b*z-(b^2/c)*(1-z^2)/2) + (b^2/c)*((cos u)^2-z^2)/2 := by
    change a*cos u+R - (c+(b^2/c)/2+layerModel a b c t u) = _
    unfold layerModel
    rw [show z = cos t*cos u - sin t*sin u from cos_add ..]
    ring
  rw [hid]
  exact (abs_add_le ..).trans (by nlinarith only [h, hsq])

theorem layer_quadrant (A B : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ w, A*cos w=|A| * x ∧ B*sin w=|B| * arcY x ∧ (cos w)^2=x^2 := by
  have hc := cos_arccos (show -1 ≤ x by linarith [hx.1]) hx.2
  have hn := cos_arccos (show -1 ≤ -x by linarith [hx.2]) (show -x ≤ 1 by linarith [hx.1])
  have hs : sin (arccos x) = arcY x := sin_arccos _
  have hs' : sin (arccos (-x)) = arcY x := by simp [sin_arccos, arcY]
  by_cases hA : 0 ≤ A <;> by_cases hB : 0 ≤ B
  · exact ⟨arccos x, by rw [hc, abs_of_nonneg hA], by rw [hs, abs_of_nonneg hB], by rw [hc]⟩
  · refine ⟨-(arccos x), ?_, ?_, ?_⟩ <;> simp [hc, hs, abs_of_nonneg hA, abs_of_neg (not_le.mp hB)]
  · refine ⟨arccos (-x), ?_, ?_, ?_⟩ <;> simp [hn, hs', abs_of_neg (not_le.mp hA), abs_of_nonneg hB]
  · refine ⟨-(arccos (-x)), ?_, ?_, ?_⟩ <;>
      simp [hn, hs', abs_of_neg (not_le.mp hA), abs_of_neg (not_le.mp hB)]

theorem layer_weighted_profile {a b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (x : ℝ) :
    (rad a b t + b^2/c)*profile (scale a b c t) (dir a b t) x =
      |a-b*cos t| * x + |b*sin t| * arcY x - (b^2/c)*x^2/2 := by
  have h₀ : 0 < rad a b t + b^2/c := add_pos_of_nonneg_of_pos (rad_nonneg ..) (by positivity)
  have he : (rad a b t + b^2/c)*scale a b c t = rad a b t := by
    rw [scale, mul_comm, div_mul_cancel₀ _ h₀.ne']
  have h' := rad_components a b t
  unfold profile
  linear_combination (arcY (dir a b t)*x+dir a b t*arcY x+x^2/2)*he + x*h'.1 + arcY x*h'.2

theorem layer_profile_bound {a b c t u v x : ℝ} (hb : 0 < b) (hbc : b < c)
    (hm : IsGlobalMinimizer (reducedPotential a b c (π-t)) u v) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    profile (scale a b c t) (dir a b t) x ≤ profile (scale a b c t) (dir a b t) |cos u| +
      2*(|t| + b/(c-b)) := by
  have hc := hb.trans hbc
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := layer_quadrant (a-b*cos t) (b*sin t) hx
  have hw : layerModel a b c t w = (rad a b t + b^2/c)*profile (scale a b c t) (dir a b t) x := by
    rw [layerModel, hw₁, hw₂, hw₃, layer_weighted_profile hb hc]
  have hu : layerModel a b c t u ≤ (rad a b t + b^2/c)*profile (scale a b c t) (dir a b t) |cos u| := by
    rw [layerModel, layer_weighted_profile hb hc, layer_arc_cos, sq_abs]
    have h₁ := le_abs_self ((a-b*cos t)*cos u)
    have h₂ := le_abs_self (b*sin t*sin u)
    rw [abs_mul] at h₁
    rw [abs_mul] at h₂
    linarith
  obtain ⟨h₁,_⟩ := abs_le.mp (layer_model_bound (a := a) (t := t) (u := w) hb hbc)
  obtain ⟨_,h₂⟩ := abs_le.mp (layer_model_bound (a := a) (t := t) (u := u) hb hbc)
  have h₃ := layerEnvelope_max hm w
  have hk : 0 < b^2/c := by positivity
  have hr := rad_nonneg a b t
  have hbudget : 0 ≤ |t| + b/(c-b) := add_nonneg (abs_nonneg _) (div_nonneg hb.le (sub_pos.mpr hbc).le)
  apply le_of_mul_le_mul_left (a := rad a b t + b^2/c) _ (by linarith)
  rw [← hw, mul_add]
  nlinarith [mul_nonneg hr hbudget]

/-- A continuous numerical test in the two scaled coordinates. Its zero set includes
the threshold on the zero-direction edge. -/
def layerTest (s h : ℝ) : ℝ := (1-s) * (1-h) * (h + max (1-2*s) 0)

theorem layerTest_zero {s h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) :
    layerTest s h = 0 ↔ s = 1 ∨ h = 1 ∨ (h = 0 ∧ 1/2 ≤ s) := by
  simp only [layerTest, mul_eq_zero]
  constructor
  · rintro ((hs|hd)|hz)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr ⟨by linarith [hh.1, le_max_right (1-2*s) 0],
        by linarith [hh.1, le_max_left (1-2*s) 0]⟩)
  · rintro (rfl|rfl|⟨rfl,hs⟩)
    · exact Or.inl (Or.inl (by ring))
    · exact Or.inl (Or.inr (by ring))
    · exact Or.inr (by rw [max_eq_right (by linarith : 1-2*s ≤ 0)]; ring)

theorem profile_tendsto {s h x : ℕ → ℝ} {S H X : ℝ} (hs : Tendsto s atTop (𝓝 S))
    (hh : Tendsto h atTop (𝓝 H)) (hx : Tendsto x atTop (𝓝 X)) :
    Tendsto (fun n => profile (s n) (h n) (x n)) atTop (𝓝 (profile S H X)) := by
  have hy : Tendsto (fun n => arcY (h n)) atTop (𝓝 (arcY H)) :=
    (tendsto_const_nhds.sub (hh.pow 2)).sqrt
  have hz : Tendsto (fun n => arcY (x n)) atTop (𝓝 (arcY X)) :=
    (tendsto_const_nhds.sub (hx.pow 2)).sqrt
  exact (hs.mul ((hy.mul hx).add (hh.mul hz))).sub
    (((tendsto_const_nhds.sub hs).mul (hx.pow 2)).div_const 2)

/-- Every convergent pair of scaled coordinates determines the same limiting error
for all choices of global minimizers. -/
theorem classified_layer_limit {a : ℝ} {b c t u v : ℕ → ℝ} {S H X : ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop)
    (ht : Tendsto t atTop (𝓝 0))
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (π - t n)) (u n) (v n))
    (hS : Tendsto (fun n => scale a (b n) (c n) (t n)) atTop (𝓝 S))
    (hH : Tendsto (fun n => dir a (b n) (t n)) atTop (𝓝 H))
    (hX : IsProfileMax S H X) :
    Tendsto (fun n => |a*sin (u n) - largeLambdaSineFormula a (b n) (π-t n)|)
      atTop (𝓝 (a * |arcY X - H|)) := by
  have sm := fun n => scale_mem a (hb n) (hc n) (t n)
  have dm := fun n => dir_mem a (b n) (t n)
  have hSm := isClosed_Icc.mem_of_tendsto hS (.of_forall sm)
  have hHm := isClosed_Icc.mem_of_tendsto hH (.of_forall dm)
  have hden : Tendsto (fun n => c n-b n) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hc'.eventually_ge_atTop (M+a+1),
      hb'.eventually_lt_const (show a < a+1 by linarith)] with n hn bn
    linarith
  have herr : Tendsto (fun n => 2 * (|t n|+b n/(c n-b n))) atTop (𝓝 0) := by
    simpa using (ht.abs.add (hb'.div_atTop hden)).const_mul 2
  have hbc : ∀ᶠ n in atTop, b n < c n := by
    filter_upwards [hden.eventually_gt_atTop 0] with n hn
    linarith
  have hx : Tendsto (fun n => |cos (u n)|) atTop (𝓝 X) := by
    apply tendsto_of_subseq_tendsto
    intro φ hφ
    obtain ⟨y, hy, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq
      (fun n => show |cos (u (φ n))| ∈ Set.Icc (0:ℝ) 1 from ⟨abs_nonneg _, abs_cos_le_one _⟩)
    let f := fun n => φ (ψ n)
    have hf : Tendsto f atTop atTop := hφ.comp hψ.tendsto_atTop
    have hs := hS.comp hf
    have hd := hH.comp hf
    have hy' : IsProfileMax S H y := by
      refine ⟨hy, fun z hz => ?_⟩
      have hl : Tendsto (fun n => profile (scale a (b (f n)) (c (f n)) (t (f n)))
          (dir a (b (f n)) (t (f n))) z) atTop (𝓝 (profile S H z)) := by
        exact profile_tendsto hs hd tendsto_const_nhds
      have hlim' : Tendsto (fun n => |cos (u (f n))|) atTop (𝓝 y) := hlim
      have hr : Tendsto (fun n => profile (scale a (b (f n)) (c (f n)) (t (f n)))
          (dir a (b (f n)) (t (f n))) |cos (u (f n))|) atTop (𝓝 (profile S H y)) := by
        exact profile_tendsto hs hd hlim'
      apply le_of_tendsto_of_tendsto hl (show Tendsto _ _ (𝓝 (profile S H y)) from
        by simpa only [add_zero] using hr.add (herr.comp hf))
      filter_upwards [hf.eventually hbc] with n hn
      exact layer_profile_bound (hb _) hn (hm _) hz
    have he := (existsUnique_profileMax hSm hHm).unique hy' hX
    exact ⟨ψ, he ▸ hlim⟩
  have hy : Tendsto (fun n => arcY |cos (u n)|) atTop (𝓝 (arcY X)) := by
    exact (show Continuous arcY by unfold arcY; fun_prop).continuousAt.tendsto.comp hx
  exact (((hy.sub hH).abs.const_mul a).congr (fun n => (layer_error_eq ha (hb n) (hc n) (hm n)).symm))

/-- The test applies equally to oscillatory paths and to points on the degenerate axes.
Both coefficients along the sequence are positive; the limiting mass is strictly positive. -/
theorem arbitrary_layer_zero_iff {a : ℝ} {b c t u v : ℕ → ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop)
    (ht : Tendsto t atTop (𝓝 0))
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (π - t n)) (u n) (v n)) :
    Tendsto (fun n => |a*sin (u n) - largeLambdaSineFormula a (b n) (π-t n)|) atTop (𝓝 0) ↔
    Tendsto (fun n => layerTest (scale a (b n) (c n) (t n)) (dir a (b n) (t n))) atTop (𝓝 0) := by
  let p := fun n => (scale a (b n) (c n) (t n), dir a (b n) (t n))
  have hmem n : p n ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 :=
    ⟨scale_mem a (hb n) (hc n) _, dir_mem ..⟩
  have extract (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
      ∃ (ψ : ℕ → ℕ) (E T : ℝ),
      Tendsto (fun n => |a*sin (u (φ (ψ n))) -
        largeLambdaSineFormula a (b (φ (ψ n))) (π-t (φ (ψ n)))|) atTop (𝓝 E) ∧
      Tendsto (fun n => layerTest (p (φ (ψ n))).1 (p (φ (ψ n))).2) atTop (𝓝 T) ∧
      Tendsto (φ ∘ ψ) atTop atTop ∧ (E = 0 ↔ T = 0) := by
    obtain ⟨q, hq, ψ, hψ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      (fun n => hmem (φ n))
    let f := φ ∘ ψ
    have hf : Tendsto f atTop atTop := hφ.comp hψ.tendsto_atTop
    obtain ⟨x, hx, -⟩ := existsUnique_profileMax hq.1 hq.2
    have hs : Tendsto (fun n => (p (f n)).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hlim
    have hd : Tendsto (fun n => (p (f n)).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hlim
    refine ⟨ψ, a*|arcY x-q.2|, layerTest q.1 q.2, ?_, ?_, hf, ?_⟩
    · exact classified_layer_limit ha (fun n => hb (f n)) (fun n => hc (f n))
        (hb'.comp hf) (hc'.comp hf) (ht.comp hf) (fun n => hm (f n)) hs hd hx
    · change Tendsto (fun n => layerTest (p (f n)).1 (p (f n)).2) _ _
      have F : Continuous (fun q : ℝ × ℝ => layerTest q.1 q.2) := by unfold layerTest; fun_prop
      exact (F.tendsto q).comp hlim
    · rw [mul_eq_zero, or_iff_right ha.ne', abs_eq_zero, sub_eq_zero,
        profileMax_arcY_eq_iff hq.1 hq.2 hx, layerTest_zero hq.2]
  constructor <;> intro H <;> apply tendsto_of_subseq_tendsto <;> intro φ hφ
  · obtain ⟨ψ,E,T,hE,hT,hf,he⟩ := extract φ hφ
    exact ⟨ψ, he.mp (tendsto_nhds_unique hE (H.comp hf)) ▸ hT⟩
  · obtain ⟨ψ,E,T,hE,hT,hf,he⟩ := extract φ hφ
    exact ⟨ψ, he.mpr (tendsto_nhds_unique hT (H.comp hf)) ▸ hE⟩

/-- The cluster values of the absolute error are precisely a·|arcY x − H|, where (S,H)
is a cluster point of the scaled inputs and x maximizes profile S H on [0,1]. -/
theorem error_cluster_iff {a e : ℝ} {b c t u v : ℕ → ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop)
    (ht : Tendsto t atTop (𝓝 0))
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (π - t n)) (u n) (v n)) :
    MapClusterPt e atTop (fun n => |a*sin (u n) - largeLambdaSineFormula a (b n) (π-t n)|) ↔
    ∃ (q : ℝ × ℝ) (x : ℝ), MapClusterPt q atTop (fun n =>
      (scale a (b n) (c n) (t n), dir a (b n) (t n))) ∧
      IsProfileMax q.1 q.2 x ∧ e = a*|arcY x - q.2| := by
  let p := fun n => (scale a (b n) (c n) (t n), dir a (b n) (t n))
  have hmem n : p n ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 :=
    ⟨scale_mem a (hb n) (hc n) _, dir_mem ..⟩
  have along {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
      {q : ℝ × ℝ} (hq : Tendsto (p ∘ φ) atTop (𝓝 q)) {x : ℝ} (hx : IsProfileMax q.1 q.2 x) :
      Tendsto (fun n => |a*sin (u (φ n))-largeLambdaSineFormula a (b (φ n)) (π-t (φ n))|)
        atTop (𝓝 (a*|arcY x-q.2|)) :=
    classified_layer_limit ha (fun n => hb (φ n)) (fun n => hc (φ n)) (hb'.comp hφ)
      (hc'.comp hφ) (ht.comp hφ) (fun n => hm (φ n))
      ((continuous_fst.tendsto q).comp hq) ((continuous_snd.tendsto q).comp hq) hx
  constructor
  · intro he
    obtain ⟨φ,hφ,hE⟩ := he.tendsto_subseq
    obtain ⟨q,hq,ψ,hψ,hp⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (fun n => hmem (φ n))
    obtain ⟨x,hx,-⟩ := existsUnique_profileMax hq.1 hq.2
    have hf := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    refine ⟨q, x, MapClusterPt.of_comp (φ := φ ∘ ψ) hf hp.mapClusterPt, hx, ?_⟩
    exact tendsto_nhds_unique (hE.comp hψ.tendsto_atTop) (along hf hp hx)
  · rintro ⟨q,x,hq,hx,rfl⟩
    obtain ⟨φ,hφ,hp⟩ := hq.tendsto_subseq
    exact MapClusterPt.of_comp hφ.tendsto_atTop (along hφ.tendsto_atTop hp hx).mapClusterPt


theorem slope_components {ι : Type*} {l : Filter ι} {a k : ℝ} {b : ι → ℝ}
    (hb : Tendsto b l (𝓝 a)) (hne : ∀ᶠ n in l, b n ≠ a) :
    Tendsto (fun n => (a-b n*cos (k*(b n-a)))/(b n-a)) l (𝓝 (-1)) ∧
    Tendsto (fun n => b n*sin (k*(b n-a))/(b n-a)) l (𝓝 (a*k)) := by
  have hpun : Tendsto b l (𝓝[≠] a) := tendsto_nhdsWithin_iff.mpr ⟨hb,hne⟩
  have ht := ((hasDerivAt_id a).sub_const a).const_mul k
  have h₁ := ((hasDerivAt_const a a).sub ((hasDerivAt_id a).mul ht.cos)).tendsto_slope.comp hpun
  have h₂ := ((hasDerivAt_id a).mul ht.sin).tendsto_slope.comp hpun
  constructor
  · simpa [Function.comp_def, slope_def_field] using h₁
  · simpa [Function.comp_def, slope_def_field] using h₂

/-- Normalized radius along either side of the equal-mass point. -/
theorem slope_rad_tendsto {ι : Type*} {l : Filter ι} {a k : ℝ} {b : ι → ℝ}
    (hb : Tendsto b l (𝓝 a)) (hne : ∀ᶠ n in l, b n ≠ a) :
    Tendsto (fun n => rad a (b n) (k*(b n-a))/|b n-a|) l (𝓝 (√(1+(a*k)^2))) := by
  obtain ⟨h₁,h₂⟩ := slope_components (k := k) hb hne
  have hl := (((h₁.pow 2).add (h₂.pow 2)).sqrt)
  norm_num at hl
  apply hl.congr
  intro n
  simp only [rad, div_pow, ← add_div]
  rw [sqrt_div (by positivity), sqrt_sq_eq_abs]

theorem slope_dir_tendsto {ι : Type*} {l : Filter ι} {a k : ℝ} {b : ι → ℝ} (ha : 0 < a)
    (hb : Tendsto b l (𝓝 a)) (hne : ∀ᶠ n in l, b n ≠ a) :
    Tendsto (fun n => dir a (b n) (k*(b n-a))) l (𝓝 (a*|k| / √(1+(a*k)^2))) := by
  have hd := ((slope_components (k := k) hb hne).2.abs).div (slope_rad_tendsto hb hne)
    (by positivity : √(1+(a*k)^2) ≠ 0)
  rw [abs_mul, abs_of_pos ha] at hd
  apply hd.congr'
  filter_upwards [hne] with n hn
  change |_ / _| / (_ / _) = dir _ _ _
  rw [abs_div, dir, div_div_div_cancel_right₀ (abs_ne_zero.mpr (sub_ne_zero.mpr hn))]

theorem scale_from_product {a b c t : ℝ} (hc : 0 < c) :
    scale a b c t = c*rad a b t/(c*rad a b t+b^2) := by
  unfold scale
  rw [← div_div_div_cancel_right₀ hc.ne' (c*rad a b t) (c*rad a b t+b^2)]
  simp [add_div, hc.ne']

theorem slope_product_tendsto {a k r : ℝ} {b c : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 a)) (hne : ∀ᶠ n in atTop, b n ≠ a)
    (hr : Tendsto (fun n => c n*|b n-a|) atTop (𝓝 r)) :
    Tendsto (fun n => c n*rad a (b n) (k*(b n-a))) atTop (𝓝 (r*√(1+(a*k)^2))) := by
  apply (hr.mul (slope_rad_tendsto hb hne)).congr'
  filter_upwards [hne] with n hn
  field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hn)]

theorem slope_scale_finite {a k r : ℝ} {b c : ℕ → ℝ} (ha : 0 < a) (hc : ∀ n, 0 < c n)
    (hb : Tendsto b atTop (𝓝 a)) (hne : ∀ᶠ n in atTop, b n ≠ a)
    (hr0 : 0 ≤ r) (hr : Tendsto (fun n => c n*|b n-a|) atTop (𝓝 r)) :
    Tendsto (fun n => scale a (b n) (c n) (k*(b n-a))) atTop
      (𝓝 (r*√(1+(a*k)^2)/(r*√(1+(a*k)^2)+a^2))) := by
  have hp := slope_product_tendsto (k := k) hb hne hr
  exact (hp.div (hp.add (hb.pow 2)) (by positivity)).congr
    (fun n => (scale_from_product (hc n)).symm)

theorem slope_product_atTop {a k : ℝ} {b c : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 a)) (hne : ∀ᶠ n in atTop, b n ≠ a)
    (hr : Tendsto (fun n => c n*|b n-a|) atTop atTop) :
    Tendsto (fun n => c n*rad a (b n) (k*(b n-a))) atTop atTop := by
  apply (hr.atTop_mul_pos (by positivity : 0 < √(1+(a*k)^2)) (slope_rad_tendsto hb hne)).congr'
  filter_upwards [hne] with n hn
  change _ * |b n-a| * (_/|b n-a|) = _
  field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hn)]

theorem slope_scale_atTop {a k : ℝ} {b c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (hb : Tendsto b atTop (𝓝 a)) (hne : ∀ᶠ n in atTop, b n ≠ a)
    (hr : Tendsto (fun n => c n*|b n-a|) atTop atTop) :
    Tendsto (fun n => scale a (b n) (c n) (k*(b n-a))) atTop (𝓝 1) := by
  have hp := slope_product_atTop (k := k) hb hne hr
  have hq := (hb.pow 2).div_atTop hp
  have hinv := (tendsto_const_nhds (x := (1 : ℝ))).add hq
  have hl := hinv.inv₀ (by norm_num : (1 : ℝ)+0 ≠ 0)
  norm_num at hl
  apply hl.congr'
  filter_upwards [hp.eventually_gt_atTop 0] with n hn
  rw [scale_from_product (hc n)]
  change (1 + _ / (c n * rad a (b n) (k*(b n-a))))⁻¹ = _
  rw [← div_self hn.ne', ← add_div, inv_div]

theorem slope_test_limit {s h : ℕ → ℝ} {S H : ℝ} (hs : Tendsto s atTop (𝓝 S))
    (hh : Tendsto h atTop (𝓝 H)) : Tendsto (fun n => layerTest (s n) (h n)) atTop
      (𝓝 (layerTest S H)) :=
  ((tendsto_const_nhds.sub hs).mul (tendsto_const_nhds.sub hh)).mul
    (hh.add ((tendsto_const_nhds.sub (hs.const_mul 2)).max tendsto_const_nhds))

/-- For nonzero slope the product criterion applies even to paths that visit exact
mass equality. -/
theorem nonzero_slope_test_iff {a k : ℝ} {b c : ℕ → ℝ} (ha : 0 < a) (hk : k ≠ 0)
    (hc : ∀ n, 0 < c n) (hb : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun n => layerTest (scale a (b n) (c n) (k*(b n-a)))
      (dir a (b n) (k*(b n-a)))) atTop (𝓝 0) ↔
    Tendsto (fun n => c n * |b n-a|) atTop atTop := by
  let D := √(1+(a*k)^2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hH₀ : 0 < a*|k|/D := div_pos (mul_pos ha (abs_pos.mpr hk)) hD
  have hH₁ : a*|k|/D < 1 := by
    apply (div_lt_one hD).mpr
    have hsq : D^2 = 1+(a*k)^2 := sq_sqrt (by positivity)
    have hlt : (a*|k|)^2 < D^2 := by rw [hsq, mul_pow, sq_abs, mul_pow]; linarith
    exact (sq_lt_sq₀ (mul_nonneg ha.le (abs_nonneg _)) hD.le).mp hlt
  constructor
  · intro ht
    have hne : ∀ᶠ n in atTop, b n ≠ a := by
      filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with n hn he
      simp [he, layerTest, scale, dir, rad] at hn
    rw [tendsto_atTop]
    intro M
    by_contra hn
    have hfreq : ∃ᶠ n in atTop, c n*|b n-a| < M := by simpa only [Filter.Frequently, not_lt] using hn
    obtain ⟨r, hr, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq'
      (hfreq.mono (fun n hh => show c n * |b n-a| ∈ Icc 0 M from
        ⟨mul_nonneg (hc n).le (abs_nonneg _), hh.le⟩))
    let S := r*D/(r*D+a^2)
    have hs : Tendsto (fun n => scale a (b (φ n)) (c (φ n)) (k*(b (φ n)-a))) atTop (𝓝 S) :=
      slope_scale_finite ha (fun n => hc (φ n)) (hb.comp hφ.tendsto_atTop)
        (hφ.tendsto_atTop.eventually hne) hr.1 hlim
    have hd := (slope_dir_tendsto (k := k) ha hb hne).comp hφ.tendsto_atTop
    have ht' : Tendsto (fun n => layerTest (scale a (b (φ n)) (c (φ n)) (k*(b (φ n)-a)))
        (dir a (b (φ n)) (k*(b (φ n)-a)))) atTop (𝓝 (layerTest S (a*|k|/D))) := by
      change Tendsto (fun n => dir a (b (φ n)) (k*(b (φ n)-a))) atTop (𝓝 (a*|k|/D)) at hd
      exact slope_test_limit hs hd
    have hS : S < 1 := (div_lt_one (add_pos_of_nonneg_of_pos (mul_nonneg hr.1 hD.le)
      (sq_pos_of_pos ha))).mpr (by linarith [sq_pos_of_pos ha])
    have hT : 0 < layerTest S (a*|k|/D) :=
      mul_pos (mul_pos (sub_pos.mpr hS) (sub_pos.mpr hH₁))
        (add_pos_of_pos_of_nonneg hH₀ (le_max_right _ _))
    exact hT.ne' (tendsto_nhds_unique ht' (ht.comp hφ.tendsto_atTop))
  · intro hp
    have hne : ∀ᶠ n in atTop, b n ≠ a := by
      filter_upwards [hp.eventually_gt_atTop 0] with n hn he
      simp [he] at hn
    have hs := slope_scale_atTop (k := k) hc hb hne hp
    have hd := slope_dir_tendsto (k := k) ha hb hne
    have hl : Tendsto (fun n => layerTest (scale a (b n) (c n) (k*(b n-a)))
        (dir a (b n) (k*(b n-a)))) atTop (𝓝 (layerTest 1 (a*|k|/√(1+(a*k)^2)))) := by
      exact slope_test_limit hs hd
    simpa [layerTest] using hl

theorem zero_slope_values {a b c : ℝ} (hc : 0 < c) :
    scale a b c 0 = c*|b-a|/(c*|b-a|+b^2) ∧ dir a b 0 = 0 := by
  rw [scale_from_product hc]
  simp [rad, dir, sqrt_sq_eq_abs, abs_sub_comm a b]

theorem zero_test_bounds {q B : ℝ} (hq : 0 ≤ q) (hB : 0 < B) :
    let T := layerTest (q/(q+B)) 0
    0 ≤ T ∧ B-min q B ≤ 4*B*T ∧ T ≤ (B-min q B)/B := by
  dsimp only
  have hd : 0 < q+B := add_pos_of_nonneg_of_pos hq hB
  have hsub : 1-2*(q/(q+B)) = (B-q)/(q+B) := by field_simp; ring
  have hsub' : 1-q/(q+B) = B/(q+B) := by field_simp; ring
  unfold layerTest
  rw [hsub,hsub']
  simp only [sub_zero, mul_one, zero_add]
  rcases le_total q B with h | h
  · rw [min_eq_left h, max_eq_left (div_nonneg (sub_nonneg.mpr h) hd.le)]
    have hid : B/(q+B)*((B-q)/(q+B)) = B*(B-q)/(q+B)^2 := by rw [div_mul_div_comm, pow_two]
    rw [hid]
    have h₁ : (q+B)^2 ≤ (2*B)^2 := pow_le_pow_left₀ hd.le (by linarith) 2
    have h₂ : B^2 ≤ (q+B)^2 := pow_le_pow_left₀ hB.le (by linarith) 2
    refine ⟨div_nonneg (mul_nonneg hB.le (sub_nonneg.mpr h)) (sq_nonneg _), ?_, ?_⟩
    · rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hd)]
      nlinarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h)]
    · apply (div_le_div_iff₀ (sq_pos_of_pos hd) hB).mpr
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le)]
    simp

/-- At zero slope the lower-limit condition includes the exact threshold and permits
an unbounded or oscillatory scaled mass difference. -/
theorem zero_slope_test_iff {a : ℝ} {b c : ℕ → ℝ} (ha : 0 < a) (hb₀ : ∀ n, 0 < b n)
    (hc : ∀ n, 0 < c n) (hb : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun n => layerTest (scale a (b n) (c n) 0) (dir a (b n) 0)) atTop (𝓝 0) ↔
    ∀ r : ℝ, r < a^2 → ∀ᶠ n in atTop, r < c n*|b n-a| := by
  let q := fun n => c n*|b n-a|
  let B := fun n => b n^2
  let m := fun n => min (q n) (B n)
  let T := fun n => layerTest (scale a (b n) (c n) 0) (dir a (b n) 0)
  have hB : Tendsto B atTop (𝓝 (a^2)) := hb.pow 2
  have HB (n) : 0 < B n := sq_pos_of_pos (hb₀ n)
  have hbound (n) : 0 ≤ T n ∧ B n-m n ≤ 4*B n*T n ∧ T n ≤ (B n-m n)/B n := by
    dsimp [T]
    rw [(zero_slope_values (a := a) (b := b n) (hc n)).1, (zero_slope_values (hc n)).2]
    exact zero_test_bounds (mul_nonneg (hc n).le (abs_nonneg _)) (HB n)
  constructor
  · intro ht
    have hmul : Tendsto (fun n => 4*B n*T n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((hB.const_mul 4).mul ht)
    have hgap : Tendsto (fun n => B n-m n) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => sub_nonneg.mpr (min_le_right _ _)) (fun n => (hbound n).2.1) hmul
    have hm : Tendsto m atTop (𝓝 (a^2)) := by
      simpa only [sub_zero, sub_sub_cancel] using hB.sub hgap
    intro r hr
    filter_upwards [hm.eventually_const_lt hr] with n hn
    exact hn.trans_le (min_le_left _ _)
  · intro h
    have hm : Tendsto m atTop (𝓝 (a^2)) := by
      apply tendsto_order.mpr
      constructor
      · intro r hr
        filter_upwards [h r hr, hB.eventually_const_lt hr] with n hq hB'
        exact lt_min hq hB'
      · intro r hr
        filter_upwards [hB.eventually_lt_const hr] with n hn
        exact (min_le_right _ _).trans_lt hn
    have hgap : Tendsto (fun n => (B n-m n)/B n) atTop (𝓝 0) := by
      have hg := (hB.sub hm).div hB (sq_pos_of_pos ha).ne'
      rw [sub_self, zero_div] at hg
      exact hg
    exact squeeze_zero (fun n => (hbound n).1) (fun n => (hbound n).2.2) hgap

open LeanHEP.Topics.StrongCP.Extensions.T001_134

/-- Uniform displacement of the absolute cosine of half the total quark phase at fixed positive coupling. -/
theorem fixed_half_bound {a b c t u v : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hm : IsGlobalMinimizer (reducedPotential a b c (π-t)) u v) :
    (|cos ((u+v)/2)| - min 1 (a/(2*c)))^2 ≤ (|b-a| + c*|t|)/c := by
  let m := min 1 (a/(2*c))
  let z := |cos ((u+v)/2)|
  have hm₀ : 0 ≤ m := le_min (by norm_num) (by positivity)
  have hm₁ : m ≤ 1 := min_le_left .. 
  have hz₁ : z ≤ 1 := abs_cos_le_one _
  have proj : 0 ≤ (a-2*c*m)*(m-z) := by
    rcases min_choice 1 (a/(2*c)) with he | he
    · change m = 1 at he
      have hh := min_le_right (1:ℝ) (a/(2*c))
      change m ≤ a/(2*c) at hh
      rw [le_div_iff₀ (by positivity)] at hh
      exact mul_nonneg (by nlinarith) (by linarith)
    · change m = a/(2*c) at he
      rw [he, mul_div_cancel₀ _ (by positivity), sub_self, zero_mul]
  have changeV (x y : ℝ) : |reducedPotential a b c (π-t) x y - reducedPotential a a c π x y| ≤
      |b-a|+c*|t| := by
    have e : reducedPotential a b c (π-t) x y - reducedPotential a a c π x y =
        -(b-a)*cos y + c*(cos (π-x-y)-cos (π-t-x-y)) := by unfold reducedPotential; ring
    rw [e]
    calc
      _ ≤ |-(b-a)*cos y| + |c*(cos (π-x-y)-cos (π-t-x-y))| := abs_add_le .. 
      _ ≤ _ := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos hc]
        apply add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
        apply mul_le_mul_of_nonneg_left _ hc.le
        exact (abs_cos_sub_cos_le ..).trans_eq (by ring_nf)
  have cosp (x y : ℝ) : cos (π-x-y) = 1-2*|cos ((x+y)/2)|^2 := by
    rw [sub_sub, cos_pi_sub, sq_abs, cos_sq, mul_div_cancel₀ _ two_ne_zero]
    ring
  have lower : -(2*a*z)-c*(1-2*z^2) ≤ reducedPotential a a c π u v := by
    have h := fixedSum_le_radius a a (u+v) u
    rw [add_sub_cancel_left] at h
    have h' := (radius_flat ha le_rfl (u+v)).2
    unfold reducedPotential
    rw [cosp]
    dsimp only [z]
    linarith
  let w := arccos m
  have hw : cos w=m := cos_arccos (by linarith) hm₁
  have upper : reducedPotential a a c π w w = -(2*a*m)-c*(1-2*m^2) := by
    unfold reducedPotential
    rw [cosp, show (w+w)/2=w by ring, hw, abs_of_nonneg hm₀]
    ring
  have h₁ := (abs_le.mp (changeV u v)).1
  have h₂ := (abs_le.mp (changeV w w)).2
  have h₃ := hm w w
  rw [upper] at h₂
  apply (le_div_iff₀ hc).2
  change (z-m)^2*c ≤ _
  nlinarith only [h₁,h₂,h₃,lower,proj]

theorem fixed_current_bound {a b c t u v : ℝ} (hc : 0 < c)
    (hm : IsGlobalMinimizer (reducedPotential a b c (π-t)) u v) :
    abs (|a*sin u| - 2*c*|cos ((u+v)/2)| * arcY |cos ((u+v)/2)|) ≤ c*|t| := by
  have h := (stationary_of_min hm).1
  rw [show π-t-u-v = π-(t+(u+v)) by ring, sin_pi_sub] at h
  have hd : |sin (u+v)| = 2*|cos ((u+v)/2)| * arcY |cos ((u+v)/2)| := by
    rw [layer_arc_cos]
    conv_lhs => rw [show u+v=2*((u+v)/2) by ring, sin_two_mul, abs_mul, abs_mul, abs_two]
    ring
  rw [h, abs_mul, abs_of_pos hc, show 2*c*|cos ((u+v)/2)| * arcY |cos ((u+v)/2)| =
    c*|sin (u+v)| by rw [hd]; ring, ← mul_sub, abs_mul, abs_of_pos hc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact (abs_abs_sub_abs_le ..).trans ((abs_sin_sub_sin_le ..).trans_eq (by ring_nf))

/-- The current magnitude has the same limit for every approach to the equal-mass point
at fixed positive coupling. Both signs of the current at the endpoint are included. -/
theorem fixed_current_abs_tendsto {ι : Type*} {l : Filter ι} {a c : ℝ} {b t u v : ι → ℝ}
    (ha : 0 < a) (hc : 0 < c) (hb : Tendsto b l (𝓝 a)) (ht : Tendsto t l (𝓝 0))
    (hm : ∀ i, IsGlobalMinimizer (reducedPotential a (b i) c (π-t i)) (u i) (v i)) :
    Tendsto (fun i => |a*sin (u i)|) l (𝓝 (currentLimit a c)) := by
  let z := fun i => |cos ((u i+v i)/2)|
  let m := min 1 (a/(2*c))
  have hz : Tendsto z l (𝓝 m) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbud : Tendsto (fun i => √((|b i-a|+c*|t i|)/c)) l (𝓝 0) := by
      simpa using (((hb.sub_const a).abs.add (ht.abs.const_mul c)).div_const c).sqrt
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => abs_le_sqrt (fixed_half_bound ha hc (hm i))) hbud
  have hj : Continuous fun x => 2*c*x*arcY x := by unfold arcY; fun_prop
  have happrox : Tendsto (fun i => 2*c*z i*arcY (z i)) l (𝓝 (currentLimit a c)) :=
    (hj.tendsto m).comp hz
  apply happrox.congr_dist
  have h0 : Tendsto (fun i => c*|t i|) l (𝓝 0) := by simpa using ht.abs.const_mul c
  apply squeeze_zero (fun _ => dist_nonneg) _ h0
  intro i
  rw [dist_comm, Real.dist_eq]
  exact fixed_current_bound hc (hm i)

/-- The fixed-coupling limit of the absolute error for a convergent radial direction. -/
theorem fixed_error_direction {ι : Type*} {l : Filter ι} {a c h : ℝ} {b t u v : ι → ℝ}
    (ha : 0 < a) (hc : 0 < c) (hb : Tendsto b l (𝓝 a)) (ht : Tendsto t l (𝓝 0))
    (hd : Tendsto (fun i => dir a (b i) (t i)) l (𝓝 h))
    (hm : ∀ i, IsGlobalMinimizer (reducedPotential a (b i) c (π-t i)) (u i) (v i)) :
    Tendsto (fun i => |a*sin (u i) - largeLambdaSineFormula a (b i) (π-t i)|) l
      (𝓝 |currentLimit a c - a*h|) := by
  apply (((fixed_current_abs_tendsto ha hc hb ht hm).sub (hd.const_mul a)).abs).congr'
  filter_upwards [hb.eventually_const_lt ha] with i hi
  rw [layer_error_eq ha hi hc (hm i), layer_arc_cos, abs_mul, abs_of_pos ha, ← mul_sub, abs_mul,
    abs_of_pos ha]


/-- For either mass ordering and every real slope, the fixed-coupling absolute error tends
to the absolute difference of the current magnitudes at the limiting direction. Masses may alternate
between the two sides provided they are eventually unequal. -/
theorem fixed_slope_error_tendsto {ι : Type*} {l : Filter ι} {a c k : ℝ} {b u v : ι → ℝ}
    (ha : 0 < a) (hc : 0 < c) (hb : Tendsto b l (𝓝 a)) (hne : ∀ᶠ i in l, b i ≠ a)
    (hm : ∀ i, IsGlobalMinimizer (reducedPotential a (b i) c (π-k*(b i-a))) (u i) (v i)) :
    Tendsto (fun i => |a*sin (u i) - largeLambdaSineFormula a (b i) (π-k*(b i-a))|) l
      (𝓝 |currentLimit a c - a*(a*|k| / √(1+(a*k)^2))|) := by
  apply fixed_error_direction ha hc hb _ (slope_dir_tendsto ha hb hne) hm
  simpa using (hb.sub_const a).const_mul k

/-- On the edge with zero scaled angle, the absolute cosine maximizes a quadratic on [0,1]. -/
def zeroAngleCos (s : ℝ) : ℝ := if s < 1/2 then s/(1-s) else 1

theorem zeroAngle_profile {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    IsProfileMax s 0 (zeroAngleCos s) := by
  by_cases h : s < 1/2
  · simp only [zeroAngleCos, h, ↓reduceIte]
    have hd : 0 < 1-s := by linarith
    have hr : (1-s)*(s/(1-s)) = s := by field_simp
    refine ⟨⟨div_nonneg hs.1 hd.le, (div_le_one hd).2 (by linarith)⟩, fun z hz => ?_⟩
    simp [profile, arcY]
    nlinarith only [mul_nonneg hd.le (sq_nonneg (z - s/(1-s))),
      congrArg (· * z) hr, congrArg (· * (s/(1-s))) hr]
  · simp only [zeroAngleCos, h, ↓reduceIte]
    exact (zero_profileMax_at_one hs).2 (le_of_not_gt h)

/-- At zero scaled radius, zero maximizes the profile. For a limiting direction h,
the limiting magnitudes of the minimizing and printed currents are a and a·h, respectively. -/
theorem zeroScale_profile (h : ℝ) : IsProfileMax 0 h 0 := by
  refine ⟨⟨le_rfl, zero_le_one⟩, fun z hz => ?_⟩
  simp [profile]
  positivity

/-- The nonzero error regimes are exactly the complement of the three vanishing cases. -/
theorem layer_error_positive_iff {a s h x : ℝ} (ha : 0 < a) (hs : s ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Icc (0:ℝ) 1) (hm : IsProfileMax s h x) :
    0 < a*|arcY x-h| ↔ s < 1 ∧ h < 1 ∧ (0 < h ∨ s < 1/2) := by
  have he := profileMax_arcY_eq_iff hs hh hm
  rw [mul_pos_iff_of_pos_left ha,abs_pos,sub_ne_zero]
  have hsle := hs.2
  have hhle := hh.2
  have hhge := hh.1
  grind

/-- On the zero-angle edge the limiting absolute error is a times the sine of the explicitly
known maximizing angle. -/
theorem zeroAngle_limit {a : ℝ} {b c t u v : ℕ → ℝ} {S : ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop)
    (ht : Tendsto t atTop (𝓝 0))
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (π-t n)) (u n) (v n))
    (hS : Tendsto (fun n => scale a (b n) (c n) (t n)) atTop (𝓝 S))
    (hH : Tendsto (fun n => dir a (b n) (t n)) atTop (𝓝 0)) :
    Tendsto (fun n => |a*sin (u n) - largeLambdaSineFormula a (b n) (π-t n)|)
      atTop (𝓝 (a*arcY (zeroAngleCos S))) := by
  have hs := isClosed_Icc.mem_of_tendsto hS (.of_forall fun n => scale_mem a (hb n) (hc n) (t n))
  simpa only [sub_zero,abs_of_nonneg (arcY_nonneg _)] using
    classified_layer_limit ha hb hc hb' hc' ht hm hS hH (zeroAngle_profile hs)

theorem zeroScale_limit {a : ℝ} {b c t u v : ℕ → ℝ} {H : ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop) (ht : Tendsto t atTop (𝓝 0))
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (π-t n)) (u n) (v n))
    (hS : Tendsto (fun n => scale a (b n) (c n) (t n)) atTop (𝓝 0))
    (hH : Tendsto (fun n => dir a (b n) (t n)) atTop (𝓝 H)) :
    Tendsto (fun n => |a*sin (u n) - largeLambdaSineFormula a (b n) (π-t n)|)
      atTop (𝓝 (a*(1-H))) := by
  have hh := isClosed_Icc.mem_of_tendsto hH (.of_forall fun n => dir_mem a (b n) (t n))
  simpa [arcY, abs_of_nonneg (sub_nonneg.mpr hh.2)] using
    classified_layer_limit ha hb hc hb' hc' ht hm hS hH (zeroScale_profile H)

/-- At equal masses the direction has a removable limit through nonzero displacements. -/
theorem equal_dir {a t : ℝ} (ha : 0 < a) (ht : sin (t/2) ≠ 0) :
    dir a a t = |cos (t/2)| := by
  have sh : sin t = 2*sin (t/2)*cos (t/2) := by
    conv_lhs => rw [show t = 2*(t/2) by ring, sin_two_mul]
  have ch : cos t = 1-2*sin (t/2)^2 := by
    conv_lhs => rw [show t = 2*(t/2) by ring, cos_two_mul_eq_one_sub]
  have hr : rad a a t = 2*a*|sin (t/2)| := by
    apply (sq_eq_sq₀ (rad_nonneg ..) (by positivity)).1
    rw [rad_sq, mul_pow (2*a), sq_abs, sh,ch]
    linear_combination 4*a^2*sin (t/2)^2 * sin_sq_add_cos_sq (t/2)
  rw [dir,hr,sh,div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') (abs_ne_zero.mpr ht))]
  simp only [abs_mul, abs_of_pos ha, abs_of_pos (zero_lt_two' ℝ)]
  ring

theorem equal_dir_tendsto {a : ℝ} {t : ℕ → ℝ} (ha : 0 < a)
    (ht : Tendsto t atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, t n ≠ 0) :
    Tendsto (fun n => dir a a (t n)) atTop (𝓝 1) := by
  have hhalf : Tendsto (fun n => t n/2) atTop (𝓝 0) := by simpa using ht.div_const 2
  have hlim : Tendsto (fun n => |cos (t n/2)|) atTop (𝓝 1) := by
    simpa using ((continuous_cos.tendsto 0).comp hhalf).abs
  apply hlim.congr'
  filter_upwards [hhalf.eventually (Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos), hn] with n hh hne
  exact (equal_dir ha (fun e => hne (by have := (sin_eq_zero_iff_of_lt_of_lt hh.1 hh.2).1 e; linarith))).symm

/-- For equal masses and eventually nonzero displacement from π, the error vanishes
for every relative rate at which the angle and coupling approach their limits. -/
theorem equal_punctured_error {a : ℝ} {c t u v : ℕ → ℝ} (ha : 0 < a) (hc : ∀ n, 0 < c n)
    (hc' : Tendsto c atTop atTop) (ht : Tendsto t atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, t n ≠ 0)
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a a (c n) (π-t n)) (u n) (v n)) :
    Tendsto (fun n => |a*sin (u n) - largeLambdaSineFormula a a (π-t n)|) atTop (𝓝 0) := by
  apply (arbitrary_layer_zero_iff ha (fun _ => ha) hc tendsto_const_nhds hc' ht hm).2
  have hh := equal_dir_tendsto ha ht hn
  have hb : Tendsto (fun n => 2*(1-dir a a (t n))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hh).const_mul 2
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hb
  · have hs := scale_mem a ha (hc n) (t n)
    have hd := dir_mem a a (t n)
    unfold layerTest
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hd.2))
      (add_nonneg hd.1 (le_max_right _ _))
  · have hs := scale_mem a ha (hc n) (t n)
    have hd := dir_mem a a (t n)
    let S := scale a a (c n) (t n)
    let H := dir a a (t n)
    change (1-S)*(1-H)*(H+max (1-2*S) 0) ≤ 2*(1-H)
    have h₁ : 0 ≤ 1-H := sub_nonneg.mpr hd.2
    have h₂ : (1-S)*(1-H) ≤ 1-H := by nlinarith [mul_nonneg hs.1 h₁]
    have h₃ : H+max (1-2*S) 0 ≤ 2 := by
      have : max (1-2*S) 0 ≤ 1 := max_le (by linarith [hs.1]) zero_le_one
      linarith [hd.2]
    calc
      _ ≤ ((1-S)*(1-H))*2 := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (sub_nonneg.mpr hs.2) h₁)
      _ ≤ _ := by linarith

/-- At the exactly degenerate mass and angle, the printed expression is zero and
the magnitude of the minimizing current tends to the mass. -/
theorem equal_exact_error {a : ℝ} {c u v : ℕ → ℝ} (ha : 0 < a) (hc : ∀ n, 0 < c n)
    (hc' : Tendsto c atTop atTop)
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a a (c n) π) (u n) (v n)) :
    largeLambdaSineFormula a a π = 0 ∧
    Tendsto (fun n => |a*sin (u n) - largeLambdaSineFormula a a π|) atTop (𝓝 a) := by
  have hr : rad a a 0 = 0 := by simp [rad]
  have hs : ∀ n, scale a a (c n) 0 = 0 := fun n => by simp [scale,hr]
  have hh : dir a a 0 = 0 := by simp [dir]
  refine ⟨by simp [largeLambdaSineFormula], ?_⟩
  have hlim := zeroScale_limit (b := fun _ => a) (t := fun _ => 0)
    ha (fun _ => ha) hc tendsto_const_nhds hc' tendsto_const_nhds
    (by simpa only [sub_zero] using hm) (by simpa only [hs] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop)))
    (by simpa only [hh] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop)))
  simpa using hlim

/-- At equal masses a path, including an oscillatory one, has vanishing error precisely when
it eventually avoids the point with exactly zero angular displacement. -/
theorem equal_error_zero_iff {a : ℝ} {c t u v : ℕ → ℝ} (ha : 0 < a) (hc : ∀ n, 0 < c n)
    (hc' : Tendsto c atTop atTop) (ht : Tendsto t atTop (𝓝 0))
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a a (c n) (π-t n)) (u n) (v n)) :
    Tendsto (fun n => |a*sin (u n) - largeLambdaSineFormula a a (π-t n)|) atTop (𝓝 0) ↔
      ∀ᶠ n in atTop, t n ≠ 0 := by
  refine ⟨fun h => ?_, fun hn => equal_punctured_error ha hc hc' ht hn hm⟩
  have hh := (arbitrary_layer_zero_iff ha (fun _ => ha) hc tendsto_const_nhds hc' ht hm).1 h
  filter_upwards [hh.eventually_lt_const zero_lt_one] with n hn
  intro e
  norm_num [e,layerTest,scale,dir,rad] at hn

/-- On the punctured equal-mass axis both amplitudes tend in magnitude to the limiting mass,
including when the sign of the displacement oscillates. -/
theorem equal_punctured_currents {a : ℝ} {c t u v : ℕ → ℝ} (ha : 0 < a) (hc : ∀ n, 0 < c n)
    (hc' : Tendsto c atTop atTop) (ht : Tendsto t atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, t n ≠ 0)
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a a (c n) (π-t n)) (u n) (v n)) :
    Tendsto (fun n => |a*sin (u n)|) atTop (𝓝 a) ∧
    Tendsto (fun n => |largeLambdaSineFormula a a (π-t n)|) atTop (𝓝 a) := by
  let J := fun n => a*sin (u n)
  let P := fun n => largeLambdaSineFormula a a (π-t n)
  let D := fun n => dir a a (t n)
  let Y := fun n => arcY |cos (u n)|
  have hE : Tendsto (fun n => |J n-P n|) atTop (𝓝 0) := equal_punctured_error ha hc hc' ht hn hm
  have hD : Tendsto D atTop (𝓝 1) := equal_dir_tendsto ha ht hn
  have hdiv : Tendsto (fun n => |J n-P n|/a) atTop (𝓝 0) := by simpa using hE.div_const a
  have hdiff : Tendsto (fun n => Y n - D n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    exact hdiv.congr (fun n => by
      change |a*sin (u n)-largeLambdaSineFormula a a (π-t n)|/a = _
      rw [layer_error_eq ha ha (hc n) (hm n),mul_div_cancel_left₀ _ ha.ne']
      rfl)
  have hY : Tendsto Y atTop (𝓝 1) := by simpa using hdiff.add hD
  have hJ : Tendsto (fun n => |J n|) atTop (𝓝 a) := by
    simpa [Y,J,layer_arc_cos,abs_mul,abs_of_pos ha] using hY.const_mul a
  refine ⟨hJ, ?_⟩
  have hLo : Tendsto (fun n => |J n|-|J n-P n|) atTop (𝓝 a) := by simpa using hJ.sub hE
  have hHi : Tendsto (fun n => |J n|+|J n-P n|) atTop (𝓝 a) := by simpa using hJ.add hE
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hHi
  · intro n
    linarith only [abs_sub_abs_le_abs_sub (J n) (P n)]
  · intro n
    have hh := abs_sub_abs_le_abs_sub (P n) (J n)
    rw [abs_sub_comm (P n) (J n)] at hh
    linarith

/-- At exactly π, the product of the coupling and the absolute mass splitting alone
controls the limiting magnitude of the current. The transition occurs at the squared limiting mass. -/
theorem zero_slope_finite_error {a r : ℝ} {b c u v : ℕ → ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n) (hb' : Tendsto b atTop (𝓝 a))
    (hc' : Tendsto c atTop atTop)
    (hprod : Tendsto (fun n => c n * |b n-a|) atTop (𝓝 r))
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) π) (u n) (v n)) :
    Tendsto (fun n => |a*sin (u n) - largeLambdaSineFormula a (b n) π|)
      atTop (𝓝 (a * √(1 - (min 1 (r/a^2))^2))) := by
  have ha2 : 0 < a^2 := sq_pos_of_pos ha
  have hd : 0 < r+a^2 := add_pos_of_nonneg_of_pos hr ha2
  have hR (n : ℕ) : rad a (b n) 0 = |b n-a| := by simp [rad,sqrt_sq_eq_abs,abs_sub_comm]
  have hS : Tendsto (fun n => scale a (b n) (c n) 0) atTop (𝓝 (r/(r+a^2))) := by
    apply (hprod.div (hprod.add (hb'.pow 2)) hd.ne').congr
    intro n
    change c n * |b n-a| / (c n * |b n-a| + b n^2) = _
    rw [scale,hR,mul_comm (c n)]
    field_simp [(hc n).ne']
  have hH : Tendsto (fun n => dir a (b n) 0) atTop (𝓝 0) := by simp [dir]
  have hz : zeroAngleCos (r/(r+a^2)) = min 1 (r/a^2) := by
    have hh : r/(r+a^2) < 1/2 ↔ r < a^2 := by rw [div_lt_iff₀ hd]; constructor <;> intro H <;> linarith
    have he : 1 - r/(r+a^2) = a^2/(r+a^2) := by field_simp; ring
    simp only [zeroAngleCos, hh]
    by_cases h : r < a^2
    · simp only [h,↓reduceIte,min_eq_right ((div_lt_one ha2).2 h).le,he]
      field_simp
    · simp only [h,↓reduceIte,min_eq_left ((one_le_div ha2).2 (le_of_not_gt h))]
  have hl := zeroAngle_limit (t := fun _ => 0) ha hb hc hb' hc' tendsto_const_nhds
    (by simpa only [sub_zero] using hm) hS hH
  simpa only [sub_zero, hz, arcY] using hl

/-- For nonzero slope the absolute product decides convergence of the error to zero along the whole sequence.
The masses can cross or attain equality infinitely often in the hypotheses. -/
theorem signed_joint_zero_iff {a k : ℝ} {b c u v : ℕ → ℝ}
    (ha : 0 < a) (hk : k ≠ 0) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop)
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (π-k*(b n-a))) (u n) (v n)) :
    Tendsto (fun n => |a*sin (u n)-largeLambdaSineFormula a (b n) (π-k*(b n-a))|)
      atTop (𝓝 0) ↔ Tendsto (fun n => c n * |b n-a|) atTop atTop := by
  have ht : Tendsto (fun n => k*(b n-a)) atTop (𝓝 0) := by simpa using (hb'.sub_const a).const_mul k
  exact (arbitrary_layer_zero_iff ha hb hc hb' hc' ht hm).trans (nonzero_slope_test_iff ha hk hc hb')

/-- For any real slope with eventually unequal masses, a finite limiting product gives
the error at the unique maximizer of the indicated scalar profile. -/
theorem signed_joint_finite {a k r : ℝ} {b c u v : ℕ → ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop)
    (hne : ∀ᶠ n in atTop, b n ≠ a) (hr : 0 ≤ r)
    (hr' : Tendsto (fun n => c n*|b n-a|) atTop (𝓝 r))
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (π-k*(b n-a))) (u n) (v n)) :
    let D := √(1+(a*k)^2)
    let S := r*D/(r*D+a^2)
    let H := a*|k|/D
    ∃! x, IsProfileMax S H x ∧ Tendsto
      (fun n => |a*sin (u n)-largeLambdaSineFormula a (b n) (π-k*(b n-a))|)
      atTop (𝓝 (a*|arcY x-H|)) := by
  dsimp only
  have ht : Tendsto (fun n => k*(b n-a)) atTop (𝓝 0) := by simpa using (hb'.sub_const a).const_mul k
  have hs := slope_scale_finite (k := k) ha hc hb' hne hr hr'
  have hh := slope_dir_tendsto (k := k) ha hb' hne
  have hSm := isClosed_Icc.mem_of_tendsto hs (.of_forall fun n => scale_mem a (hb n) (hc n) _)
  have hHm := isClosed_Icc.mem_of_tendsto hh (.of_forall fun n => dir_mem ..)
  obtain ⟨x,hx,uniq⟩ := existsUnique_profileMax hSm hHm
  exact ⟨x, ⟨hx, classified_layer_limit ha hb hc hb' hc' ht hm hs hh hx⟩, fun y hy => uniq y hy.1⟩

/-- At zero slope the finite threshold is included. This eventual lower-bound formulation
of the liminf condition also applies when the product has no limit. -/
theorem flat_joint_zero_iff {a : ℝ} {b c u v : ℕ → ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop)
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) π) (u n) (v n)) :
    Tendsto (fun n => |a*sin (u n)-largeLambdaSineFormula a (b n) π|) atTop (𝓝 0) ↔
      ∀ r : ℝ, r < a^2 → ∀ᶠ n in atTop, r < c n*|b n-a| := by
  have H := arbitrary_layer_zero_iff (t := fun _ => 0) ha hb hc hb' hc' tendsto_const_nhds
    (by simpa only [sub_zero] using hm)
  simpa only [sub_zero] using H.trans (zero_slope_test_iff ha hb hc hb')


/-- Each real potential attains its minimum, including vanishing or signed coefficients. -/
theorem reduced_attained (a b c s : ℝ) :
    ∃ u v, IsGlobalMinimizer (reducedPotential a b c s) u v := by
  let F (t : ℝ) := -radius a b t - c * cos (s-t)
  have hF : Continuous F := by unfold F radius; fun_prop
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (le_of_lt two_pi_pos)) hF.continuousOn
  obtain ⟨u, hu⟩ := fixedSum_radius_attained a b t
  refine ⟨u, t-u, (global_min_iff_envelope ..).2 ?_⟩
  rw [show u+(t-u) = t by ring]
  refine ⟨hu, fun x => ?_⟩
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc two_pi_pos x 0
  rw [zsmul_eq_mul] at hk
  have h := isMinOn_iff.mp ht _ (show x + k * (2 * π) ∈ Set.Icc 0 (2*π) from
    ⟨hk.1.le, by linarith [hk.2]⟩)
  simpa only [F, radius, cos_add_int_mul_two_pi,
    show s-(x+k*(2*π)) = (s-x)-k*(2*π) by ring, cos_sub_int_mul_two_pi] using h

/-- Determinant of the Hessian in the two unscaled phase coordinates. -/
def phaseDet (a b c s u v : ℝ) : ℝ :=
  (a*cos u)*(b*cos v) + (a*cos u + b*cos v)*(c*cos (s-u-v))

theorem sine_orientation {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    0 ≤ sin s * sin (s-u-v) := by
  let d := s-u-v
  have ht : u+v = s-d := by dsimp [d]; ring
  have he := ((global_min_iff_envelope ..).1 h).2 (s+d)
  rw [ht, show s-(s-d)=d by ring, show s-(s+d) = -d by ring, cos_neg] at he
  have hr : radius a b (s+d) ≤ radius a b (s-d) := by linarith
  have hsq := pow_le_pow_left₀ (radius_nonneg ..) hr 2
  rw [radius_sq, radius_sq, cos_add s d, cos_sub s d] at hsq
  change 0 ≤ sin s * sin d
  apply nonneg_of_mul_nonneg_right (a := a*b) _ (mul_pos ha hb)
  linarith only [hsq]

theorem det_current {a b c s u v : ℝ}
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    phaseDet a b c s u v = (c*sin (s-u-v))^2 + a*b*cos (u+v) +
        radius a b (u+v)*(c*cos (s-u-v)) ∧
    (c*sin (s-u-v))*(phaseDet a b c s u v-(c*sin (s-u-v))^2) = a*b*c*sin s := by
  obtain ⟨hu,hv⟩ := stationary_of_min h
  have hR := ((global_min_iff_envelope ..).1 h).1
  have hJ := min_current_radius h (hu.trans hv.symm)
  rw [hu] at hJ
  have hid : phaseDet a b c s u v = (c*sin (s-u-v))^2 + a*b*cos (u+v) +
        radius a b (u+v)*(c*cos (s-u-v)) := by
    rw [phaseDet, ← hR, cos_add]
    linear_combination b*sin v * hu + (c*sin (s-u-v))*hv
  refine ⟨hid, ?_⟩
  rw [hid]
  conv_rhs => rw [show s = (u+v)+(s-u-v) by ring, sin_add]
  linear_combination c*cos (s-u-v)*hJ

theorem current_det_pos {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) (hn : c*sin (s-u-v) ≠ 0) :
    0 < phaseDet a b c s u v := by
  have hi := (det_current h).2
  have hpos := sine_orientation ha hb h
  have hmul : 0 ≤ (c*sin (s-u-v))^2*(phaseDet a b c s u v-(c*sin (s-u-v))^2) := by
    calc
      0 ≤ (a*b*c^2)*(sin s * sin (s-u-v)) := mul_nonneg (by positivity) hpos
      _ = _ := by linear_combination -(c*sin (s-u-v))*hi
  have hs := sq_pos_of_ne_zero hn
  have := nonneg_of_mul_nonneg_right hmul hs
  linarith

/-- The neutral direction carries the one-flavour mass terms and four times the reduced
anomaly curvature. Multiplication by the squared decay constant restores the reduced units. -/
theorem eta_normalization (f B m n l θ ξ x y : ℝ) :
    f^2 * etaPrimeMassSq f B m n l θ ξ x y =
      (f^2*B*m)*cos (θ/2+x) + (f^2*B*n)*cos (θ/2+y) +
      4*(2*l*f^4)*cos ((ξ+θ)-(θ/2+x)-(θ/2+y)) := by
  rw [show (ξ+θ)-(θ/2+x)-(θ/2+y) = ξ-x-y by ring, etaPrimeMassSq]
  ring

theorem strict_product {r t : ℝ} (hr : 0 < r) : r*t < 0 ↔ t < 0 := by
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hr : r*t < r*0 ↔ t < 0)

/-- Sign of the contribution of the anomaly to the equal-phase curvature in reduced units. -/
theorem anomaly_sign {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    (4*c*cos (s-u-v) < 0 ↔ c < T001_134.threshold a b s) ∧
    (4*c*cos (s-u-v) = 0 ↔ c = T001_134.threshold a b s) ∧
    (0 < 4*c*cos (s-u-v) ↔ T001_134.threshold a b s < c) := by
  obtain ⟨hm,hz⟩ := T001_134.residual_sign ha hb hc h
  have hp : 0 < 4*c := by positivity
  rw [strict_product hp, mul_eq_zero, or_iff_right hp.ne', mul_pos_iff_of_pos_left hp]
  exact ⟨hm, hz, by grind⟩

theorem pi_det {a b c u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsGlobalMinimizer (reducedPotential a b c π) u v) :
    0 ≤ phaseDet a b c π u v ∧ (phaseDet a b c π u v = 0 ↔
      a*b = c*(a+b) ∨ a*b = c*|a-b|) := by
  let q := a*b/c
  have hq : q*c = a*b := (div_mul_cancel₀ _ hc.ne')
  have lo : |a-b| < a+b := abs_lt.mpr ⟨by linarith, by linarith⟩
  have proj := ((pi_global_min_iff ha hb hc u v).1 h).2
  change radius a b (u+v) = max |a-b| (min (a+b) q) at proj
  have sq := radius_sq a b (u+v)
  have he := (det_current h).1
  rw [sub_sub, cos_pi_sub, sin_pi_sub] at he
  have end_sin (x : ℝ) (hx : cos (u+v) = x) (hxx : x^2 = 1) : sin (u+v) = 0 := by
    have := sin_sq_add_cos_sq (u+v)
    rw [hx,hxx] at this
    nlinarith [sq_nonneg (sin (u+v))]
  rcases le_or_gt q |a-b| with hl | hl
  · rw [min_eq_right (hl.trans lo.le), max_eq_left hl] at proj
    rw [proj, sq_abs] at sq
    have ht : cos (u+v) = -1 := by
      apply mul_left_cancel₀ (mul_pos ha hb).ne'
      linarith only [sq]
    rw [end_sin (-1) ht (by norm_num), ht, proj] at he
    have hd : phaseDet a b c π u v = c*|a-b| - a*b := by linarith only [he]
    rw [hd]
    have h₁ := mul_le_mul_of_nonneg_right hl hc.le
    have h₂ := mul_lt_mul_of_pos_right lo hc
    refine ⟨by linarith, ⟨fun hz => Or.inr (by linarith), ?_⟩⟩
    rintro (hz|hz) <;> linarith
  · rcases le_or_gt (a+b) q with hh | hh
    · rw [min_eq_left hh, max_eq_right lo.le] at proj
      rw [proj] at sq
      have ht : cos (u+v) = 1 := by
        apply mul_left_cancel₀ (mul_pos ha hb).ne'
        linarith only [sq]
      rw [end_sin 1 ht (by norm_num), ht, proj] at he
      have hd : phaseDet a b c π u v = a*b-c*(a+b) := by linarith only [he]
      rw [hd]
      have h₁ := mul_le_mul_of_nonneg_right hh hc.le
      have h₂ := mul_lt_mul_of_pos_right lo hc
      refine ⟨by linarith, ⟨fun hz => Or.inl (by linarith), ?_⟩⟩
      rintro (hz|hz) <;> linarith
    · have hJ := (pi_current_ne_zero_iff ha hb hc h).2 ⟨hl,hh⟩
      have hp := current_det_pos ha hb hc h hJ
      have h₁ := mul_lt_mul_of_pos_right hl hc
      have h₂ := mul_lt_mul_of_pos_right hh hc
      exact ⟨hp.le, iff_of_false hp.ne' (by rintro (e|e) <;> linarith)⟩

/-- For positive a, b and c, the phase determinant is nonnegative at every global minimum. It vanishes only at the two
endpoints of the interval of nonzero current at odd multiples of π. -/
theorem phaseDet_classification {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    0 ≤ phaseDet a b c s u v ∧ (phaseDet a b c s u v = 0 ↔
      cos s = -1 ∧ (a*b = c*(a+b) ∨ a*b = c*|a-b|)) := by
  by_cases ho : cos s = -1
  · have hs : sin s = 0 := by nlinarith [sin_sq_add_cos_sq s, sq_nonneg (sin s)]
    have he (x y : ℝ) : cos (s-x-y) = cos (π-x-y) := by
      rw [sub_sub, sub_sub, cos_pi_sub, cos_sub, ho, hs]
      ring
    have hp : IsGlobalMinimizer (reducedPotential a b c π) u v := by
      intro x y
      simpa only [reducedPotential, he] using h x y
    simpa only [phaseDet, he, ho, true_and] using pi_det ha hb hc hp
  · suffices hp : 0 < phaseDet a b c s u v from ⟨hp.le, by simp [hp.ne',ho]⟩
    by_cases hn : c*sin (s-u-v) = 0
    · have hi := (det_current h).2
      rw [hn,zero_mul] at hi
      have hs : sin s = 0 := (mul_eq_zero.mp hi.symm).resolve_left (by positivity)
      have hs1 : cos s = 1 := by
        have hsq := sin_sq_add_cos_sq s
        rw [hs] at hsq
        exact (sq_eq_one_iff.mp (by linarith : cos s ^ 2 = 1)).resolve_right ho
      have he (x y : ℝ) : cos (s-x-y) = cos (0-x-y) := by
        rw [sub_sub, sub_sub, cos_sub, hs, hs1, zero_sub, cos_neg]
        ring
      have hp : IsGlobalMinimizer (reducedPotential a b c 0) u v := by
        intro x y
        simpa only [reducedPotential, he] using h x y
      obtain ⟨e₁,e₂,e₃⟩ := (reducedPotential_aligned_isGlobalMinimizer_iff ha.le hb.le hc.le u v).1 hp
      have hu := (mul_eq_zero.mp e₁).resolve_left ha.ne'
      have hv := (mul_eq_zero.mp e₂).resolve_left hb.ne'
      have hd := (mul_eq_zero.mp e₃).resolve_left hc.ne'
      rw [phaseDet, he, sub_sub, zero_sub, cos_neg,
        show cos u = 1 by linarith, show cos v = 1 by linarith, show cos (u+v)=1 by linarith]
      positivity
    · exact current_det_pos ha hb hc h hn

/-- Canonical eigenvalues in units where the phase potential is divided by the squared
decay constant. The canonical matrix is twice the Hessian in those units. -/
def upperMass (A B K : ℝ) : ℝ := A+B+2*K + √((A-B)^2+(2*K)^2)
def lowerMass (A B K : ℝ) : ℝ := A+B+2*K - √((A-B)^2+(2*K)^2)

/-- Translation from the physical parameters to reduced coordinates, including the factor of
two from the canonical kinetic term. -/
theorem canonical_curvatures (f B m n l θ ξ x y : ℝ) :
    let A := (B*m)*cos (θ/2+x)
    let D := (B*n)*cos (θ/2+y)
    let K := (2*l*f^2)*cos ((ξ+θ)-(θ/2+x)-(θ/2+y))
    etaPrimeMassSq f B m n l θ ξ x y = A+D+4*K ∧
    heavyEigenvalue f B m n l θ ξ x y = upperMass A D K ∧
    lightEigenvalue f B m n l θ ξ x y = lowerMass A D K := by
  dsimp only
  rw [show (ξ+θ)-(θ/2+x)-(θ/2+y) = ξ-x-y by ring]
  unfold etaPrimeMassSq heavyEigenvalue lightEigenvalue upperMass lowerMass
  constructor
  · ring
  · constructor <;> ring_nf

/-- For positive a, b and c, at every global minimum the upper eigenvalue is positive and the lower eigenvalue is
nonnegative. The lower eigenvalue vanishes exactly on the two endpoint loci. -/
theorem spectrum_classification {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    let A := a*cos u
    let B := b*cos v
    let K := c*cos (s-u-v)
    0 < upperMass A B K ∧ 0 ≤ lowerMass A B K ∧ 0 ≤ A+B+4*K ∧
    (lowerMass A B K = 0 ↔ cos s = -1 ∧ (a*b = c*(a+b) ∨ a*b = c*|a-b|)) := by
  let A := a*cos u
  let B := b*cos v
  let K := c*cos (s-u-v)
  change 0 < upperMass A B K ∧ 0 ≤ lowerMass A B K ∧ 0 ≤ A+B+4*K ∧ _
  have hR : 0 < A+B := ((global_min_iff_envelope ..).1 h).1.symm ▸ min_radius_pos ha h
  obtain ⟨hd,hz⟩ := phaseDet_classification ha hb hc h
  change 0 ≤ A*B + (A+B)*K at hd
  have he : 0 ≤ A+B+4*K := by
    apply nonneg_of_mul_nonneg_right (a := A+B) _ hR
    nlinarith only [sq_nonneg (A-B),hd]
  let r := √((A-B)^2+(2*K)^2)
  have hr : r^2 = (A-B)^2+(2*K)^2 := sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hP : 0 < upperMass A B K := by change 0 < A+B+2*K+r; linarith
  have prod : upperMass A B K * lowerMass A B K = 4*phaseDet a b c s u v := by
    change (A+B+2*K+r)*(A+B+2*K-r) = 4*(A*B+(A+B)*K)
    linear_combination -hr
  have hL : 0 ≤ lowerMass A B K := by
    apply nonneg_of_mul_nonneg_right _ hP
    rw [prod]
    change 0 ≤ 4*(A*B+(A+B)*K)
    linarith
  refine ⟨hP,hL,he, ?_⟩
  rw [← hz]
  constructor
  · intro e
    rw [e,mul_zero] at prod
    linarith
  · intro e
    rw [e,mul_zero] at prod
    exact (mul_eq_zero.mp prod).resolve_left hP.ne'

/-- At the anomaly sign change the mixing element is zero and both diagonal entries are
strictly positive. The formulas include equal masses and odd multiples of π. -/
theorem threshold_spectrum {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) (he : c = T001_134.threshold a b s) :
    let R := √(a^2+b^2+2*a*b*|sin s|)
    let A := a*(a+b*|sin s|)/R
    let B := b*(b+a*|sin s|)/R
    c*cos (s-u-v) = 0 ∧ a*cos u = A ∧ b*cos v = B ∧ 0 < A ∧ 0 < B ∧
    upperMass (a*cos u) (b*cos v) (c*cos (s-u-v)) = 2*max A B ∧
    lowerMass (a*cos u) (b*cos v) (c*cos (s-u-v)) = 2*min A B := by
  have hd := (T001_134.residual_sign ha hb hc h).2.2 he
  let d := s-u-v
  have hsd : |sin d| = 1 := by
    have hh := sin_sq_add_cos_sq d
    change cos d = 0 at hd
    rw [hd] at hh
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 (by rw [sq_abs]; linarith)
  have hct : cos (u+v) = |sin s| := by
    rw [show u+v = s-d by dsimp [d]; ring, cos_sub, show cos d = 0 from hd, mul_zero, zero_add]
    rw [← abs_of_nonneg (sine_orientation ha hb h), abs_mul, hsd, mul_one]
  let R := √(a^2+b^2+2*a*b*|sin s|)
  have hR : radius a b (u+v) = R := by rw [radius,hct]
  have hR0 : 0 < R := T001_134.threshold_root_pos ha hb s
  obtain ⟨hu,hv⟩ := T001_134.angle_of_sum h
  rw [hR,hct] at hu hv
  let A := a*(a+b*|sin s|)/R
  let B := b*(b+a*|sin s|)/R
  have hA : a*cos u = A := (eq_div_iff hR0.ne').2 (by linear_combination a*hu)
  have hB : b*cos v = B := (eq_div_iff hR0.ne').2 (by linear_combination b*hv)
  change c*cos (s-u-v) = 0 ∧ a*cos u = A ∧ b*cos v = B ∧ 0 < A ∧ 0 < B ∧ _
  refine ⟨by rw [hd,mul_zero],hA,hB,by dsimp [A]; positivity,by dsimp [B]; positivity, ?_⟩
  change upperMass (a*cos u) (b*cos v) (c*cos (s-u-v)) = 2*max A B ∧
    lowerMass (a*cos u) (b*cos v) (c*cos (s-u-v)) = 2*min A B
  simp only [hd, mul_zero, hA,hB,upperMass,lowerMass,zero_pow (by decide : 2 ≠ 0),add_zero,sqrt_sq_eq_abs]
  rcases le_total A B with h|h
  · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> ring
  · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> ring

/-- The measured equal-phase curvature lies below, at or above its mass contribution
according to the sign of the reduced residual cosine. -/
theorem physical_anomaly_sign {f B m n l θ ξ x y : ℝ} (hf : 0 < f) (hB : 0 < B)
    (hm : 0 < m) (hn : 0 < n) (hl : l ≠ 0)
    (h : IsGlobalMinimizer (chiralCondensatePotential f B m n |l| θ ξ) x y) :
    let M := B*(m*cos (θ/2+x)+n*cos (θ/2+y))
    let E := etaPrimeMassSq f B m n |l| θ ξ x y
    let c := T001_104.strength f B l
    (E < M ↔ c < T001_134.threshold m n (ξ+θ)) ∧
    (E = M ↔ c = T001_134.threshold m n (ξ+θ)) ∧
    (M < E ↔ T001_134.threshold m n (ξ+θ) < c) := by
  have hc : 0 < T001_104.strength f B l := by
    unfold T001_104.strength
    exact div_pos (mul_pos (mul_pos (by norm_num) (abs_pos.mpr hl)) (sq_pos_of_pos hf)) hB
  have hmin := (physical_min_iff hf hB ..).mp h
  obtain ⟨neg,zero,pos⟩ := anomaly_sign hm hn hc hmin
  have hang : (ξ+θ)-(θ/2+x)-(θ/2+y) = ξ-x-y := by ring
  rw [hang] at neg zero pos
  have hp : 0 < 8 * |l| * f^2 := mul_pos (mul_pos (by norm_num) (abs_pos.mpr hl)) (sq_pos_of_pos hf)
  have hc' : 0 < 4*T001_104.strength f B l := by positivity
  dsimp only [etaPrimeMassSq]
  have sublt (q w : ℝ) : q+w < w ↔ q < 0 := by constructor <;> intro H <;> linarith
  have subeq (q w : ℝ) : q+w = w ↔ q = 0 := by constructor <;> intro H <;> linarith
  have subgt (q w : ℝ) : w < q+w ↔ 0 < q := by constructor <;> intro H <;> linarith
  rw [sublt,subeq,subgt,
    strict_product hp,mul_eq_zero,or_iff_right hp.ne',mul_pos_iff_of_pos_left hp]
  rw [strict_product hc'] at neg
  rw [mul_eq_zero,or_iff_right hc'.ne'] at zero
  rw [mul_pos_iff_of_pos_left hc'] at pos
  exact ⟨neg,zero,pos⟩

def reduced_attained_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.reduced_attained"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def fixed_slope_error_tendsto_provenance : ProvenanceRecord :=
  { reduced_attained_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.fixed_slope_error_tendsto" }

def signed_joint_finite_provenance : ProvenanceRecord :=
  { reduced_attained_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.signed_joint_finite" }

def equal_punctured_error_provenance : ProvenanceRecord :=
  { reduced_attained_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.equal_punctured_error" }

def equal_exact_error_provenance : ProvenanceRecord :=
  { reduced_attained_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.equal_exact_error" }

def equal_error_zero_iff_provenance : ProvenanceRecord :=
  { reduced_attained_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.equal_error_zero_iff" }

def arbitrary_layer_zero_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.arbitrary_layer_zero_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def classified_layer_limit_provenance : ProvenanceRecord :=
  { arbitrary_layer_zero_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.classified_layer_limit" }

def error_cluster_iff_provenance : ProvenanceRecord :=
  { arbitrary_layer_zero_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.error_cluster_iff" }

def layer_error_positive_iff_provenance : ProvenanceRecord :=
  { arbitrary_layer_zero_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.layer_error_positive_iff" }

def signed_joint_zero_iff_provenance : ProvenanceRecord :=
  { arbitrary_layer_zero_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.signed_joint_zero_iff" }

def flat_joint_zero_iff_provenance : ProvenanceRecord :=
  { arbitrary_layer_zero_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.flat_joint_zero_iff" }

def zeroAngle_limit_provenance : ProvenanceRecord :=
  { arbitrary_layer_zero_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.zeroAngle_limit" }

def zeroScale_limit_provenance : ProvenanceRecord :=
  { arbitrary_layer_zero_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.zeroScale_limit" }

def physical_anomaly_sign_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.physical_anomaly_sign"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 218
    lineEnd := 218
    latexLabel := none
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def eta_normalization_provenance : ProvenanceRecord :=
  { physical_anomaly_sign_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.eta_normalization" }

def phaseDet_classification_provenance : ProvenanceRecord :=
  { physical_anomaly_sign_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.phaseDet_classification" }

def canonical_curvatures_provenance : ProvenanceRecord :=
  { physical_anomaly_sign_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.canonical_curvatures" }

def spectrum_classification_provenance : ProvenanceRecord :=
  { physical_anomaly_sign_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.spectrum_classification" }

def threshold_spectrum_provenance : ProvenanceRecord :=
  { physical_anomaly_sign_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_142.threshold_spectrum" }

end LeanHEP.Topics.StrongCP.Extensions.T001_142
