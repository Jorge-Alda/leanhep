/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_130

/-!
# Variable tilts, omitted zeros and the order of the limits

Ai:2020ptm (2001.07152v5), CPlimits.tex L1219–1224 (ASSUMP-04),
L1441–1451 (EQ-07), L1532–1535 (LIMIT-02). These are mathematical extensions
of the Bessel model. The cutoffs, test classes and path restrictions are explicit.

@philip-soerensen-physics | GPT-6.3-Astra | ultra
-/

open Filter MeasureTheory Topology Set LeanHEP
open LeanHEP.Topics.StrongCP.Extensions.T001_97 LeanHEP.Topics.StrongCP.Extensions.T001_102
open LeanHEP.Topics.StrongCP.Extensions.T001_107 LeanHEP.Topics.StrongCP.Extensions.T001_125
open LeanHEP.Topics.StrongCP.Extensions.T001_130

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_138

/-- Only consider arguments where the quotient is defined in ordinary complex arithmetic. -/
def punctured (m : ℤ) (ε : ℝ → ℝ) : Filter ℝ :=
  atTop ⊓ 𝓟 {x | besselIC m (tilted x (ε x)) ≠ 0}

theorem diagonal_punctured {n m : ℤ} (h : n.natAbs = m.natAbs) (ε : ℝ → ℝ) :
    ∀ᶠ x in punctured m ε, besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x)) = 1 := by
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with x hx
  rw [besselIC_natAbs n, h, ← besselIC_natAbs m, div_self (show besselIC m _ ≠ 0 from hx)]

section Path
variable {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x) (h1 : ∀ x, ε x ≤ Real.pi / 2)
include h0 h1

/-- Uniform in the rate at which a positive tilt approaches zero. -/
theorem positive_ne (m : ℤ) :
    ∀ᶠ x in atTop, 0 < ε x → besselIC m (tilted x (ε x)) ≠ 0 := by
  obtain ⟨κ, hκ, hb⟩ := scaled_lower m.natAbs
  filter_upwards [(tilted_tendsto h0 h1).eventually hb, eventually_gt_atTop 0] with x hx hx0 he hz
  have hs := Real.sin_pos_of_pos_of_lt_pi he (by linarith [h1 x, Real.pi_pos])
  rw [tilted_re] at hx
  have hp := lt_of_lt_of_le (mul_pos hκ (lt_min one_pos (mul_pos hx0 hs))) hx
  rw [scaled, ← besselIC_natAbs m, hz] at hp
  simp at hp

theorem positive_punctured_eq (m : ℤ) (hp : ∀ᶠ x in atTop, 0 < ε x) :
    punctured m ε = atTop := by
  exact inf_eq_left.mpr (le_principal_iff.mpr (by
    filter_upwards [positive_ne h0 h1 m, hp] with x h p using h p))

-- Adapt the two phase samples in T001_130.sampled to the smaller filter.
-- The denominator estimate must precede composition with the quotient limit.
lemma sample_domain {n m : ℕ} {L : ℂ} (hL : Tendsto (fun x => besselIC n (tilted x (ε x)) /
    besselIC m (tilted x (ε x))) (punctured m ε) (𝓝 L)) {a : ℝ} {τ : ℂ} (hτ : τ = 1 ∨ τ = -1)
    (ha : ∀ k : ℕ, Complex.exp (-(2 * ((k * Real.pi + a : ℝ) : ℂ)) * Complex.I) = τ) :
    Tendsto (fun k : ℕ => (1 - L) + ((-1) ^ n - L * (-1) ^ m) * (Complex.I * τ) *
      Real.exp (-(2 * ((k * Real.pi + a) * Real.sin (ε (k * Real.pi + a)))))) atTop (𝓝 0) := by
  have sq := seq_tendsto a
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, X = fun k : ℕ => (k : ℝ) * Real.pi + a := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun k => Real.exp (-(2 * (X k * Real.sin (ε (X k))))) := ⟨_, rfl⟩
  rw [← hX] at sq
  have hτ1 : ‖τ‖ = 1 := by rcases hτ with h | h <;> simp [h]
  have sec : Tendsto (fun k => second (tilted (X k) (ε (X k))) - ρ k * (Complex.I * τ)) atTop (𝓝 0) := by
    have l : Tendsto (fun k => 2 / X k) atTop (𝓝 0) := sq.const_div_atTop 2
    refine squeeze_zero_norm' ?_ l
    filter_upwards [sq.eventually_gt_atTop 0] with k hk
    have := second_phase h0 h1 hk
    have e := ha k
    rw [show (k * Real.pi + a : ℝ) = X k by rw [hX]] at e
    have r : ρ k = Real.exp (-(2 * (X k * Real.sin (ε (X k))))) := by rw [hρ]
    rwa [e, ← r] at this
  have sc (j : ℕ) : Tendsto (fun k => scaled j (tilted (X k) (ε (X k))) -
      (1 + (-1) ^ j * (ρ k * (Complex.I * τ)))) atTop (𝓝 0) := by
    have := ((path_scaled h0 h1 j).comp sq).add (sec.const_mul ((-1) ^ j))
    rw [mul_zero, add_zero] at this
    refine this.congr fun k => ?_
    simp only [Function.comp]
    ring
  have ne : ∀ᶠ k in atTop, scaled m (tilted (X k) (ε (X k))) ≠ 0 := by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (sc m)).eventually_lt_const one_pos]
      with k hk h
    rw [h, zero_sub, norm_neg] at hk
    have hre : (1 + (-1 : ℂ) ^ m * (ρ k * (Complex.I * τ))).re = 1 := by
      rcases hτ with h | h <;> rcases neg_one_pow_eq_or ℂ m with h' | h' <;> simp [h, h']
    have := Complex.abs_re_le_norm (1 + (-1 : ℂ) ^ m * (ρ k * (Complex.I * τ)))
    rw [hre, abs_one] at this
    linarith
  have bd : ∀ᶠ k in atTop, ‖scaled m (tilted (X k) (ε (X k)))‖ ≤ 3 := by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (sc m)).eventually_le_const one_pos,
      sq.eventually_ge_atTop 0] with k hk hx
    have hs := (tilted_quadrant h0 h1 hx).1
    rw [tilted_re] at hs
    have r1 : ρ k ≤ 1 := by rw [hρ]; exact Real.exp_le_one_iff.mpr (by linarith)
    have r0 : 0 ≤ ρ k := by rw [hρ]; exact (Real.exp_pos _).le
    have : ‖1 + (-1 : ℂ) ^ m * (ρ k * (Complex.I * τ))‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_mul,
        Complex.norm_I, hτ1, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg r0]
      linarith
    calc _ = ‖(scaled m (tilted (X k) (ε (X k))) - (1 + (-1) ^ m * (ρ k * (Complex.I * τ)))) +
          (1 + (-1) ^ m * (ρ k * (Complex.I * τ)))‖ := by rw [sub_add_cancel]
      _ ≤ 1 + 2 := (norm_add_le _ _).trans (add_le_add hk this)
      _ = 3 := by norm_num
  have rel : Tendsto (fun k => scaled n (tilted (X k) (ε (X k))) -
      L * scaled m (tilted (X k) (ε (X k)))) atTop (𝓝 0) := by
    have dom : Tendsto X atTop (punctured m ε) := by
      refine tendsto_inf.mpr ⟨sq, tendsto_principal.mpr ?_⟩
      filter_upwards [ne] with k hk hz
      exact hk (by rw [scaled, hz]; simp)
    have z := ((hL.comp dom).sub_const L)
    rw [sub_self] at z
    refine (z.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le bd)).congr' ?_
    filter_upwards [ne, sq.eventually_gt_atTop 0] with k hk hx
    have w0 : tilted (X k) (ε (X k)) ≠ 0 := norm_pos_iff.mp (by rwa [norm_tilted hx.le])
    simp only [Function.comp]
    rw [ratio_scaled w0, sub_mul, div_mul_cancel₀ _ hk]
  have fin := (rel.sub (sc n)).add ((sc m).const_mul L)
  rw [mul_zero, sub_zero, add_zero] at fin
  refine fin.congr fun k => ?_
  rw [hρ, hX]
  ring

/-- After deleting all denominator zeros, every finite limit equals one. -/
theorem punctured_limit_one {n m : ℤ} {L : ℂ} (hL : Tendsto (fun x => besselIC n (tilted x (ε x)) /
    besselIC m (tilted x (ε x))) (punctured m ε) (𝓝 L)) : L = 1 := by
  unfold punctured at hL
  simp only [besselIC_natAbs n, besselIC_natAbs m] at hL
  obtain ⟨n, hn⟩ : ∃ k, k = n.natAbs := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ k, k = m.natAbs := ⟨_, rfl⟩
  rw [← hn, ← hm] at hL
  have s1 := sample_domain h0 h1 hL (a := 0) (Or.inl rfl) fun k => by rw [add_zero]; exact exp_kpi k
  have s2 := sample_domain h0 h1 hL (a := Real.pi / 2) (Or.inr rfl) exp_kpi_half
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = (-1) ^ n - L * (-1) ^ m := ⟨_, rfl⟩
  rw [← hb] at s1 s2
  -- `b ρ → 0`, since the two samples carry opposite signs and `ρ ≥ 0`
  by_cases b0 : b = 0
  · simp only [b0, zero_mul, add_zero] at s1
    exact (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds s1)).symm
  have d := (s1.sub s2).norm
  rw [sub_zero, norm_zero] at d
  have z : Tendsto (fun k : ℕ => ‖b‖ *
      Real.exp (-(2 * ((k * Real.pi + 0) * Real.sin (ε (k * Real.pi + 0)))))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) d
    have e (u v : ℝ) : (1 - L) + b * (Complex.I * 1) * u - ((1 - L) + b * (Complex.I * -1) * v) =
        b * Complex.I * ((u + v : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    gcongr
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have z' : Tendsto (fun k : ℕ => b * (Complex.I * 1) *
      Real.exp (-(2 * ((k * Real.pi + 0) * Real.sin (ε (k * Real.pi + 0)))))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine z.congr fun k => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, norm_one, mul_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have := s1.sub z'
  simp only [add_sub_cancel_right, sub_zero] at this
  exact (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds this)).symm

end Path

/-- Fill deleted arguments on the positive real ray, where all ratios tend to one. -/
def fill (m : ℤ) (ε : ℝ → ℝ) (x : ℝ) : ℝ :=
  if besselIC m (tilted x (ε x)) = 0 then Real.pi / 2 else ε x

lemma fill_iff {α : Type*} {l : Filter α} {m : ℤ} {ε : ℝ → ℝ} (f : ℝ → ℝ → α)
    (h : Tendsto (fun x => f x (Real.pi / 2)) atTop l) :
    Tendsto (fun x => f x (fill m ε x)) atTop l ↔
      Tendsto (fun x => f x (ε x)) (punctured m ε) l := by
  constructor
  · intro ht
    refine (ht.mono_left (show punctured m ε ≤ atTop from inf_le_left)).congr' ?_
    unfold punctured
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with x hx
    rw [fill, ite_eq_right (show besselIC m (tilted x (ε x)) ≠ 0 from hx)]
  · intro ht s hs
    have hh := ht.eventually (show ∀ᶠ y in l, y ∈ s from hs)
    rw [punctured, eventually_inf_principal] at hh
    change ∀ᶠ x in atTop, f x (fill m ε x) ∈ s
    filter_upwards [hh, h.eventually (show ∀ᶠ y in l, y ∈ s from hs)] with x hx hr
    rw [fill]
    split
    · exact hr
    · exact hx ‹_›

lemma real_ray : Tendsto (fun x => (tilted x (Real.pi / 2)).re) atTop atTop := by
  simp only [tilted_re, Real.sin_pi_div_two, mul_one]
  exact tendsto_id

section Criteria
variable {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x) (h1 : ∀ x, ε x ≤ Real.pi / 2)
include h0 h1

lemma fill_bounds (m : ℤ) :
    (∀ x, 0 ≤ fill m ε x) ∧ (∀ x, fill m ε x ≤ Real.pi / 2) := by
  constructor <;> intro x <;> unfold fill <;> split <;> first | positivity | exact h0 x | exact h1 x | exact le_rfl

lemma transfer {n m : ℤ} :
    (∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x)))
      (punctured m ε) (𝓝 L)) ↔
    ∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (fill m ε x)) /
      besselIC m (tilted x (fill m ε x))) atTop (𝓝 L) := by
  have eq := fill_iff (m := m) (ε := ε)
    (fun x e => besselIC n (tilted x e) / besselIC m (tilted x e))
    (ratio_large real_ray n m).2
  obtain ⟨p, q⟩ := fill_bounds h0 h1 m
  constructor
  · rintro ⟨L, hl⟩
    exact ⟨1, eq.mpr (punctured_limit_one h0 h1 hl ▸ hl)⟩
  · rintro ⟨L, hl⟩
    exact ⟨1, eq.mp (ratio_limit_one p q hl ▸ hl)⟩

/-- For odd order difference, divergence of xε is tested only on retained arguments. -/
theorem punctured_odd_iff {n m : ℤ} (ho : Odd (n - m)) :
    (∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x)))
      (punctured m ε) (𝓝 L)) ↔ Tendsto (fun x => x * ε x) (punctured m ε) atTop := by
  obtain ⟨p, q⟩ := fill_bounds h0 h1 m
  rw [transfer h0 h1, odd_ratio_iff p q ho]
  exact fill_iff (fun x e => x * e) (tendsto_id.atTop_mul_const (by positivity))

/-- The denominator growth criterion for unequal absolute orders of the same parity. -/
theorem punctured_even_iff {n m : ℤ} (he : Even (n - m)) (hne : n.natAbs ≠ m.natAbs) :
    (∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x)))
      (punctured m ε) (𝓝 L)) ↔
    Tendsto (fun x => x * ‖scaled m.natAbs (tilted x (ε x))‖) (punctured m ε) atTop := by
  obtain ⟨p, q⟩ := fill_bounds h0 h1 m
  rw [transfer h0 h1, even_ratio_iff p q he hne, ← scaled_iff]
  apply fill_iff (fun x e => x * ‖scaled m.natAbs (tilted x e)‖)
  exact tendsto_id.atTop_mul_pos (by simp) (scaled_large real_ray m.natAbs).norm

/-- The necessary condition on the zero set is restricted to *retained* zeros. -/
theorem punctured_zeros {n m : ℤ} (he : Even (n - m)) (hne : n.natAbs ≠ m.natAbs)
    (h : ∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x)))
      (punctured m ε) (𝓝 L)) :
    Tendsto (fun x => x ^ 2 * ε x) (punctured m ε ⊓ 𝓟 {x | besselJ m x = 0}) atTop := by
  obtain ⟨p, q⟩ := fill_bounds h0 h1 m
  have ht := even_ratio_necessary p q he hne ((transfer h0 h1).mp h)
  refine (ht.mono_left (inf_le_inf (show punctured m ε ≤ atTop from inf_le_left) le_rfl)).congr' ?_
  unfold punctured
  filter_upwards [mem_inf_of_left (mem_inf_of_right (mem_principal_self _))] with x hx
  rw [fill, ite_eq_right (show besselIC m (tilted x (ε x)) ≠ 0 from hx)]

end Criteria

/-- The two phase estimates give a lower bound at kπ independent of the tilt. -/
lemma lattice_bound {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x) (h1 : ∀ x, ε x ≤ Real.pi / 2)
    (m : ℕ) : ∀ᶠ k : ℕ in atTop, 1 / 2 ≤ ‖scaled m (tilted (k * Real.pi) (ε (k * Real.pi)))‖ := by
  have sq : Tendsto (fun k : ℕ => k * Real.pi) atTop atTop := by simpa using seq_tendsto 0
  have hs := (tendsto_zero_iff_norm_tendsto_zero.mp (path_scaled h0 h1 m)).comp sq
  have ht := sq.const_div_atTop (2 : ℝ)
  filter_upwards [hs.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4), sq.eventually_gt_atTop 0] with k hk ht hx
  let x := (k : ℝ) * Real.pi
  let w := tilted x (ε x)
  let r := Real.exp (-(2 * (x * Real.sin (ε x))))
  have hp := second_phase h0 h1 hx
  rw [exp_kpi] at hp
  have he : ‖scaled m w - (1 + (-1) ^ m * (r * (Complex.I * 1)))‖ ≤ 1 / 2 := by
    calc _ = ‖(scaled m w - (1 + (-1) ^ m * second w)) +
        (-1) ^ m * (second w - r * (Complex.I * 1))‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := by
        refine add_le_add (le_of_lt hk) ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact hp.trans (le_of_lt ht)
      _ = 1 / 2 := by norm_num
  have hr := Complex.abs_re_le_norm (scaled m w - (1 + (-1) ^ m * (r * (Complex.I * 1))))
  have hb : (1 + (-1 : ℂ) ^ m * (r * (Complex.I * 1))).re = 1 := by
    rcases neg_one_pow_eq_or ℂ m with h | h <;> simp [h]
  rw [Complex.sub_re, hb] at hr
  exact le_trans (by linarith [(abs_le.mp (hr.trans he)).1] : 1 / 2 ≤ (scaled m w).re)
    (Complex.re_le_norm _)

def envelope (x : ℝ) : ℝ := 1 / (1 + |x|)

lemma envelope_pos (x : ℝ) : 0 < envelope x := by unfold envelope; positivity

lemma envelope_le (x : ℝ) : envelope x ≤ Real.pi / 2 :=
  le_trans (div_le_self zero_le_one (le_add_of_nonneg_right (abs_nonneg x)))
    (by linarith [Real.pi_gt_three])

lemma envelope_zero : Tendsto envelope atTop (𝓝 0) := by
  refine (tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_id).const_div_atTop 1 |>.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  simp [envelope, abs_of_nonneg hx]

lemma envelope_grows : Tendsto (fun x => x ^ 2 * envelope x) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1/2))
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp only [id, envelope, abs_of_nonneg (by linarith : 0 ≤ x), ← mul_div_assoc, mul_one]
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- A positive tilt tending to zero can be as small as 1/(1+x²) on an unbounded
set while the ratio still converges. No smoothness assumption is used. -/
theorem slow_on_lattice {n m : ℤ} (he : Even (n - m)) (hne : n.natAbs ≠ m.natAbs) :
    ∃ ε : ℝ → ℝ, (∀ x, 0 < ε x) ∧ (∀ x, ε x ≤ Real.pi / 2) ∧ Tendsto ε atTop (𝓝 0) ∧
      (¬ Tendsto (fun x => x ^ 2 * ε x) atTop atTop) ∧
      Tendsto (fun x => besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x)))
        (punctured m ε) (𝓝 1) := by
  let a : ℝ → ℝ := fun x => 1 / (1 + x ^ 2)
  let b := envelope
  have b0 := envelope_pos
  have b1 := envelope_le
  have bz := envelope_zero
  have a0 : ∀ x, 0 < a x := fun x => by dsimp [a]; positivity
  have a1 : ∀ x, a x ≤ Real.pi / 2 := fun x => le_trans
    (div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg x))) (by linarith [Real.pi_gt_three])
  have az : Tendsto a atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ (1 : ℝ) (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_div_atTop 1
  let ε := fun x => if 1 / 2 ≤ ‖scaled m.natAbs (tilted x (a x))‖ then a x else b x
  have ep : ∀ x, 0 < ε x := by intro x; unfold ε; split <;> [exact a0 x; exact b0 x]
  have eq : ∀ x, ε x ≤ Real.pi / 2 := by intro x; unfold ε; split <;> [exact a1 x; exact b1 x]
  have en := fun x => (ep x).le
  refine ⟨ε, ep, eq, ?_, ?_, ?_⟩
  · intro s hs
    change ∀ᶠ x in atTop, ε x ∈ s
    filter_upwards [az.eventually (show ∀ᶠ y in 𝓝 0, y ∈ s from hs),
      bz.eventually (show ∀ᶠ y in 𝓝 0, y ∈ s from hs)] with x ha hb
    unfold ε
    split <;> assumption
  · intro h
    have sq : Tendsto (fun k : ℕ => k * Real.pi) atTop atTop := by simpa using seq_tendsto 0
    obtain ⟨k, hk, hk'⟩ := ((lattice_bound (fun x => (a0 x).le) a1 m.natAbs).and
      ((h.comp sq).eventually_gt_atTop 1)).exists
    simp only [Function.comp_apply, ε, ite_eq_left hk, a, ← mul_div_assoc, mul_one] at hk'
    exact (not_lt.mpr (div_le_one_of_le₀ (by linarith) (by positivity))) hk'
  · have bg := envelope_grows
    have bn := fun x => (b0 x).le
    have bl := even_ratio_sufficient bn b1 he hne bg
    have bs := (scaled_iff (ε := b) m).mpr ((even_ratio_iff bn b1 he hne).mp ⟨1, bl⟩)
    have g : Tendsto (fun x => x * ‖scaled m.natAbs (tilted x (ε x))‖) atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ (T001_130.tendsto_min
        (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1/2)) bs)
      filter_upwards [eventually_ge_atTop 0] with x hx
      unfold ε
      split
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ‹_› hx)
      · exact min_le_right _ _
    obtain ⟨L, hl⟩ := (punctured_even_iff en eq he hne).mpr (g.mono_left inf_le_left)
    exact punctured_limit_one en eq hl ▸ hl

/-- The converse on the zero set fails. At each exact zero take the envelope.
Nearby, let the tilt fall with |J_m|. The path is positive everywhere and tends
to zero, but the scaled denominator can still be arbitrarily small. -/
theorem zeros_insufficient {n m : ℤ} (he : Even (n - m)) (hne : n.natAbs ≠ m.natAbs) :
    ∃ ε : ℝ → ℝ, (∀ x, 0 < ε x) ∧ (∀ x, ε x ≤ Real.pi / 2) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun x => x ^ 2 * ε x) (atTop ⊓ 𝓟 {x | besselJ m x = 0}) atTop ∧
      ¬ ∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x)))
        (punctured m ε) (𝓝 L) := by
  let a := fun x => min (envelope x) |besselJ m x|
  let ε := fun x => if besselJ m x = 0 then envelope x else a x
  have ep : ∀ x, 0 < ε x := by
    intro x
    unfold ε
    split
    · exact envelope_pos x
    · exact lt_min (envelope_pos x) (abs_pos.mpr ‹_›)
  have eb : ∀ x, ε x ≤ envelope x := by
    intro x
    unfold ε
    split <;> [exact le_rfl; exact min_le_left _ _]
  have en := fun x => (ep x).le
  have eq := fun x => (eb x).trans (envelope_le x)
  refine ⟨ε, ep, eq, squeeze_zero en eb envelope_zero, ?_, ?_⟩
  · refine (envelope_grows.mono_left inf_le_left).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with x hx
    rw [show ε x = envelope x from ite_eq_left (show besselJ m x = 0 from hx)]
  · intro h
    rw [positive_punctured_eq en eq m (Eventually.of_forall ep)] at h
    have g := (even_ratio_iff en eq he hne).mp h
    obtain ⟨R, hR⟩ := eventually_atTop.1 (g.eventually_gt_atTop 1)
    obtain ⟨z, hz, hj, hd⟩ := besselJ_exists_simple_zero m (a := max R (2 * |(m : ℝ)| + 1))
      (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
    have hr : R < z := (le_max_left _ _).trans_lt hz.1
    have sl := (besselJ_hasDerivAt m z).tendsto_slope
    rw [← (besselJ_hasDerivAt m z).deriv] at sl
    have nz : ∀ᶠ x in 𝓝[≠] z, besselJ m x ≠ 0 := by
      filter_upwards [sl.eventually_ne hd] with x hx hzero
      rw [slope_def_field, hj, hzero, sub_self, zero_div] at hx
      exact hx rfl
    have ca : Continuous a := by
      have cj : Continuous (besselJ m) := continuous_iff_continuousAt.mpr fun x =>
        (besselJ_hasDerivAt m x).continuousAt
      exact Continuous.min (by unfold envelope; fun_prop (disch := intro x; positivity)) cj.abs
    let F := fun x => x * √x * Real.exp (-(x * Real.sin (a x))) * ‖besselIC m (tilted x (a x))‖
    have cf : Continuous F := by
      have ci : Continuous (besselIC m) := continuous_iff_continuousAt.mpr fun w =>
        (besselIC_hasDerivAt m w).continuousAt
      unfold F tilted
      fun_prop
    have az : a z = 0 := by simp [a, hj, (envelope_pos z).le]
    have fz : F z = 0 := by simp [F, az, tilted, besselIC_pure_imag, hj]
    have near : ∀ᶠ x in 𝓝[≠] z, F x < 1 ∧ R < x :=
      ((cf.continuousAt.eventually (gt_mem_nhds (show F z < 1 by rw [fz]; exact one_pos))).and
        (lt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hn, hf, hx⟩ := (nz.and near).exists
    have hg := hR x hx.le
    rw [show ε x = a x from ite_eq_right hn] at hg
    exact (not_lt.mpr hf.le) hg

/-! ### Individual tests. Keep both endpoint terms in the integration by parts of T001-130. -/

lemma half_error {h h' : ℝ → ℂ} (hh : ∀ t, HasDerivAt h (h' t) t) (hc : Continuous h')
    {B : ℝ} (hB : ∫ t in (0 : ℝ)..Real.pi / 2, ‖h' t‖ ^ 2 ≤ B) {w : ℂ} (hw : w ≠ 0)
    {m : ℝ} (hm : 0 ≤ m) (m1 : ∀ t ∈ Icc 0 (Real.pi / 2), ‖ker w t‖ ≤ m) :
    ‖(∫ t in (0 : ℝ)..Real.pi / 2, h t * ker w t) - h 0 * tail w 0‖ ≤
      m * ‖w‖ ^ (-(2 / 3) : ℝ) * (B + 150) / 2 := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have sqi (a b : ℝ) : IntervalIntegrable (fun t => ‖h' t‖ ^ 2) volume a b :=
    (hc.norm.pow 2).intervalIntegrable _ _
  rw [ker_by_parts w hh hc, add_sub_cancel_left]
  obtain ⟨L, hL⟩ : ∃ L, L = m * ‖w‖ ^ (-(2 / 3) : ℝ) := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  rw [← hL]
  have ri : IntervalIntegrable (fun u : ℝ => u ^ (-(2 / 3) : ℝ)) volume 0 (Real.pi / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have rv : ∫ u in (0 : ℝ)..Real.pi / 2, u ^ (-(2 / 3) : ℝ) ≤ 6 := by
    rw [integral_rpow (Or.inl (by norm_num)),
      show (-(2 / 3) : ℝ) + 1 = 1 / 3 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
    have : (Real.pi / 2) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (Real.pi / 2) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := by
            gcongr
            linarith
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    linarith
  have b : ‖∫ t in (0 : ℝ)..Real.pi / 2, h' t * tail w t‖ ≤
      ∫ t in (0 : ℝ)..Real.pi / 2, L / 2 * (‖h' t‖ ^ 2 + 25 * t ^ (-(2 / 3) : ℝ)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun t ht => ?_) (((sqi _ _).add (ri.const_mul 25)).const_mul _)
    have b := tail_le_rpow hw ht.1 ht.2 m1
    rw [← hL] at b
    have e : t ^ (-(2 / 3) : ℝ) = (t ^ (-(1 / 3) : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
      norm_num
    rw [norm_mul, e]
    calc ‖h' t‖ * ‖tail w t‖ ≤ ‖h' t‖ * (5 * L * t ^ (-(1 / 3) : ℝ)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg L0 (sq_nonneg (‖h' t‖ - 5 * t ^ (-(1 / 3) : ℝ)))]
  refine b.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (sqi _ _)
    (ri.const_mul 25), intervalIntegral.integral_const_mul]
  nlinarith

lemma endpoints_error {h h' : ℝ → ℂ} (hh : ∀ t, HasDerivAt h (h' t) t) (hc : Continuous h')
    (h0 : h 0 = 0) {B : ℝ} (hB : ∫ t in (0 : ℝ)..Real.pi, ‖h' t‖ ^ 2 ≤ B) {w : ℂ} (hw : w ≠ 0)
    (hr : 0 ≤ w.re) :
    ‖((∫ t in (0 : ℝ)..Real.pi, h t * ker w t) - h Real.pi * tail (-w) 0) *
        Complex.exp (-w) / root w‖ ≤ (B + 150) * ‖w‖ ^ (-(1 / 6) : ℝ) := by
  have hpi := Real.pi_pos
  have nw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  have m1 (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 2)) : ‖ker w t‖ ≤ Real.exp w.re := by
    rw [norm_ker]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hr (Real.cos_le_one t))
  have m2 (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 2)) : ‖ker (-w) t‖ ≤ 1 := by
    rw [norm_ker, Real.exp_le_one_iff, Complex.neg_re, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hr (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩))
  have sqi (a b : ℝ) : IntervalIntegrable (fun t => ‖h' t‖ ^ 2) volume a b :=
    (hc.norm.pow 2).intervalIntegrable _ _
  have split2 := intervalIntegral.integral_add_adjacent_intervals (sqi 0 (Real.pi / 2))
    (sqi (Real.pi / 2) Real.pi)
  have p1 : 0 ≤ ∫ t in (0 : ℝ)..Real.pi / 2, ‖h' t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
  have p2 : 0 ≤ ∫ t in Real.pi / 2..Real.pi, ‖h' t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
  have e2 : ∫ t in Real.pi / 2..Real.pi, h t * ker w t =
      ∫ t in (0 : ℝ)..Real.pi / 2, h (Real.pi - t) * ker (-w) t := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
      (fun t => h t * ker w t) Real.pi
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [T001_130.ker, Real.cos_pi_sub]
    push_cast
    ring_nf
  have hk (t : ℝ) : HasDerivAt (fun t => h (Real.pi - t)) (-h' (Real.pi - t)) t := by
    have h := (hh (Real.pi - t)).scomp t ((hasDerivAt_id t).const_sub Real.pi)
    rw [neg_one_smul] at h
    exact h
  have cn : Continuous fun t => -h' (Real.pi - t) := (hc.comp (continuous_const.sub continuous_id)).neg

  have p3 : ∫ t in (0 : ℝ)..Real.pi / 2, ‖-h' (Real.pi - t)‖ ^ 2 ≤ B := by
    simp only [norm_neg]
    have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
      (fun t => ‖h' t‖ ^ 2) Real.pi
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at e
    rw [e]
    linarith
  have m3 (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 2)) : ‖ker (-w) t‖ ≤ Real.exp w.re :=
    (m2 t ht).trans (Real.one_le_exp_iff.mpr hr)
  have f1 := half_error hh hc (B := B) (by linarith) hw (Real.exp_pos _).le m1
  have f2 := half_error hk cn p3 (neg_ne_zero.mpr hw) (Real.exp_pos _).le m3
  rw [h0, zero_mul, sub_zero] at f1
  rw [sub_zero, norm_neg] at f2
  have hi (a b : ℝ) : IntervalIntegrable (fun t => h t * ker w t) volume a b :=
    (hhc.mul (ker_continuous w)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi / 2)) (hi _ Real.pi),
    e2, add_sub_assoc, norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, div_eq_mul_one_div]
  have b0 : 0 ≤ B := by linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add f1 f2))
    (Real.exp_pos _).le) (inv_norm_root_le hw) (by positivity) (by positivity)).trans ?_
  have em : Real.exp w.re * Real.exp (-w.re) = 1 := by rw [← Real.exp_add]; simp
  apply le_of_eq
  calc _ = (B + 150) * (Real.exp w.re * Real.exp (-w.re)) * (‖w‖ ^ (-(2 / 3) : ℝ) * √‖w‖) := by ring
    _ = _ := by rw [em, mul_one, rpow_sixth nw]

/-- Partial Fourier sums at the two stationary points, with the factor of 2π included. -/
def atZero (f : ℝ → ℂ) (N : ℕ) := ∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d
def atPi (f : ℝ → ℂ) (N : ℕ) := ∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d * (-1 : ℂ) ^ d.natAbs

/-- Scaled difference from the zero-angle contribution, before division by the zeroth mode. -/
def defect (r A w : ℂ) := Real.pi * (r - A * besselIC 0 w) * Complex.exp (-w) / root w

def reflectedTail (w : ℂ) := tail (-w) 0 * Complex.exp (-w) / root w

/-- Uniform two-endpoint estimate. Assume w ≠ 0 and Re w ≥ 0. No positive lower bound on Re w or on the denominator is required. -/
theorem individual_bound {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (w : ℂ), w ≠ 0 → 0 ≤ w.re →
      ‖defect (pair f (rawSum N w)) (atZero f N) w - (atPi f N - atZero f N) * reflectedTail w‖ ≤
        B * ‖w‖ ^ (-(1 / 6) : ℝ) := by
  have sm := summable_sq_moment (hf.continuous_deriv le_rfl)
  obtain ⟨A, hA⟩ : ∃ A, A = ∑' d : ℤ, ‖moment (deriv f) d‖ ^ 2 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact tsum_nonneg fun _ => by positivity
  refine ⟨Real.pi * A + 150, by positivity, fun N w hw hr => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Finset.Icc (-(N : ℤ)) N := ⟨_, rfl⟩
  have hB : ∑ d ∈ F, ‖(d : ℂ) * moment f d‖ ^ 2 ≤ A := by
    rw [hA]
    refine le_trans (le_of_eq ?_) (sm.sum_le_tsum F fun _ _ => by positivity)
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [moment_deriv hf hp, neg_mul, norm_neg, mul_assoc, norm_mul Complex.I, Complex.norm_I, one_mul]
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => ∑ d ∈ F, moment f d * ((Real.cos (d * t) : ℂ) - 1))
      (∑ d ∈ F, -((d : ℂ) * moment f d) * (Real.sin (d * t) : ℂ)) t := by
    refine HasDerivAt.fun_sum fun d _ => ?_
    have h : HasDerivAt (fun t : ℝ => Real.cos (d * t)) (-Real.sin (d * t) * (d * 1)) t :=
      HasDerivAt.comp (h₂ := Real.cos) t (Real.hasDerivAt_cos (d * t))
        ((hasDerivAt_id' t).const_mul (d : ℝ))
    convert (h.ofReal_comp.sub_const 1).const_mul (moment f d) using 1
    push_cast
    ring
  have b := endpoints_error hd (by fun_prop) (by simp) (B := Real.pi * A) ?_ hw hr
  · have e : ∫ t in (0 : ℝ)..Real.pi, (∑ d ∈ F, moment f d * ((Real.cos (d * t) : ℂ) - 1)) * ker w t =
        Real.pi * (pair f (rawSum N w) - (∑ d ∈ F, moment f d) * besselIC 0 w) := by
      rw [pair_rawSum hf.continuous, ← hF, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [Finset.sum_mul]
      rw [intervalIntegral.integral_finsetSum (f := fun (d : ℤ) (t : ℝ) =>
        moment f d * ((Real.cos (d * t) : ℂ) - 1) * ker w t) fun d _ =>
        ((by fun_prop : Continuous fun t : ℝ => moment f d * ((Real.cos (d * t) : ℂ) - 1)).mul
          (ker_continuous w)).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [show (Real.pi : ℂ) * (moment f d * besselIC d w - moment f d * besselIC 0 w) =
        moment f d * (Real.pi * besselIC d w - Real.pi * besselIC 0 w) by ring, pi_bessel, pi_bessel,
        ← intervalIntegral.integral_sub (ker_cos_int _ _ _ _) (ker_cos_int _ _ _ _),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [Int.cast_zero, zero_mul, Real.cos_zero, Complex.ofReal_one]
      ring

    have v : (∑ d ∈ F, moment f d * ((Real.cos (d * Real.pi) : ℂ) - 1)) = atPi f N - atZero f N := by
      unfold atPi atZero
      rw [hF, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_sub, mul_one, Real.cos_int_mul_pi]
      push_cast
      congr 2
      rcases Int.natAbs_eq d with h | h
      · conv_lhs => rw [h, zpow_natCast]
      · conv_lhs => rw [h, zpow_neg, zpow_natCast]
        rcases neg_one_pow_eq_or ℂ d.natAbs with h' | h' <;> simp [h']
    rw [e, v, hF] at b
    unfold atZero at b
    unfold defect atZero reflectedTail
    convert b using 2
    ring
  · refine (sin_sum_bound F fun d => -((d : ℂ) * moment f d)).trans ?_
    simp only [norm_neg]
    gcongr

lemma reflected_tail_limit :
    Tendsto (fun w => reflectedTail w - second w) quadrant (𝓝 0) := by
  have t : Tendsto (fun w => (minusI w - 2 * tail (-w) 0) * Complex.exp (-w) / root w)
      quadrant (𝓝 0) := by
    let B := ∫ t in (0 : ℝ)..Real.pi, ‖(Real.sin t : ℂ)‖ ^ 2
    have d (t : ℝ) : HasDerivAt (fun t : ℝ => 1 - (Real.cos t : ℂ)) (Real.sin t : ℂ) t := by
      simpa using (Real.hasDerivAt_cos t).ofReal_comp.const_sub (1 : ℂ)
    have r := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      (norm_tendsto_rightHalf.mono_left quadrant_le)).const_mul (B + 150)
    rw [mul_zero] at r
    refine squeeze_zero_norm' ?_ r
    filter_upwards [ev_quadrant] with w hw
    have b := endpoints_error d (by fun_prop) (by simp) (B := B) le_rfl hw.1 hw.2
    rw [Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add, one_add_one_eq_two] at b
    exact b
  have r := (minus_tendsto.sub t).div_const 2
  rw [sub_zero, zero_div] at r
  exact r.congr fun w => by unfold reflectedTail; ring

section
attribute [local irreducible] besselIC

lemma raw_integral_limit {f : ℝ → ℂ} (hf : Continuous f) (w : ℂ) :
    Tendsto (fun N => pair f (rawSum N w)) atTop (𝓝 (pair f (T001_130.ker w))) := by
  have hc (N : ℕ) : Continuous (rawSum N w) := by
    unfold rawSum
    exact continuous_finsetSum _ fun (d : ℤ) _ =>
      (((continuous_const (y := Complex.I * d)).mul Complex.continuous_ofReal).cexp.mul
        (continuous_const (y := besselIC d w)))
  unfold pair
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖f t‖ * (∑' d : ℤ, ‖besselIC d w‖)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun N => (hf.mul (hc N)).aestronglyMeasurable
  · exact Eventually.of_forall fun N => Eventually.of_forall fun t _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_rawSum_le N w t) (norm_nonneg _)
  · exact (hf.norm.mul_const _).intervalIntegrable _ _
  · exact Eventually.of_forall fun t _ => (rawSum_tendsto w t).const_mul _

end

/-- The uniform estimate also controls the untruncated kernel by taking the cutoff to infinity. -/
lemma full_bound {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : ℂ), w ≠ 0 → 0 ≤ w.re →
      ‖defect (pair f (ker w)) (2 * Real.pi * f 0) w -
        (2 * Real.pi * f Real.pi - 2 * Real.pi * f 0) * reflectedTail w‖ ≤
        B * ‖w‖ ^ (-(1 / 6) : ℝ) := by
  obtain ⟨B, b0, b⟩ := individual_bound hf hp
  refine ⟨B, b0, fun w hw hr => ?_⟩
  have h := raw_integral_limit hf.continuous w
  have z := tendsto_Icc_sum (hasSum_moment_zero hf hp)
  have p := tendsto_Icc_sum (hasSum_moment_pi hf hp)
  have d := (((h.sub (z.mul_const (besselIC 0 w))).const_mul (Real.pi : ℂ)).mul_const
    (Complex.exp (-w))).div_const (root w)
  exact le_of_tendsto (d.sub ((p.sub z).mul_const (reflectedTail w))).norm
    (Eventually.of_forall fun N => b N w hw hr)

lemma asymptotic_defect {ι : Type*} {l : Filter ι} {w r a b : ι → ℂ} {A B : ℂ}
    (hw : Tendsto w l quadrant) (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    {C : ℝ} (h : ∀ i, w i ≠ 0 → 0 ≤ (w i).re →
      ‖defect (r i) (a i) (w i) - (b i - a i) * reflectedTail (w i)‖ ≤
        C * ‖w i‖ ^ (-(1 / 6) : ℝ)) :
    Tendsto (fun i => defect (r i) A (w i) - (B - A) * second (w i)) l (𝓝 0) := by
  have t : Tendsto (fun i => defect (r i) (a i) (w i) - (b i - a i) * reflectedTail (w i))
      l (𝓝 0) := by
    have r' := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      ((norm_tendsto_rightHalf.mono_left quadrant_le).comp hw)).const_mul C
    rw [mul_zero] at r'
    refine squeeze_zero_norm' ?_ r'
    filter_upwards [hw.eventually ev_quadrant] with i hi
    exact h i hi.1 hi.2
  have d := (hb.sub ha).sub_const (B - A)
  have z := ha.sub_const A
  rw [sub_self] at d z
  have v : ∀ᶠ i in l, ‖second (w i)‖ ≤ 1 :=
    (hw.eventually ev_quadrant).mono fun _ hi => norm_second_le hi.2
  have z0 : ∀ᶠ i in l, ‖scaled 0 (w i)‖ ≤ 3 := hw.eventually (quadrant_bounded 0)
  have u := d.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le v)
  have u' := z.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le z0)
  have e := t.add (((hb.sub ha).mul (reflected_tail_limit.comp hw)).add (u.add u'))
  rw [mul_zero, add_zero, add_zero, add_zero] at e
  refine e.congr fun i => ?_
  simp only [Function.comp, defect, scaled]
  ring

/-- Test the unnormalized defect only along near-cancellations. Outside this set the
two-endpoint expansion controls division uniformly, regardless of the relative cutoff rate. -/
def nearCancellation {ι : Type*} (l : Filter ι) (w r : ι → ℂ) (A : ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ‖scaled 0 (w i)‖ < 1 / 2 →
    ‖defect (r i) A (w i)‖ ≤ δ * ‖scaled 0 (w i)‖

lemma defect_identity {w : ℂ} (hne : besselIC 0 w ≠ 0) (r A : ℂ) :
    defect r A w = (r / besselIC 0 w - A) * scaled 0 w := by
  unfold defect scaled
  rw [sub_mul, div_mul_eq_mul_div]
  field_simp

lemma regular_defect_iff {ι : Type*} {l : Filter ι} {w r : ι → ℂ} {A : ℂ}
    (hw : Tendsto w l quadrant) (hne : ∀ᶠ i in l, besselIC 0 (w i) ≠ 0)
    (hd : Tendsto (fun i => defect (r i) A (w i)) l (𝓝 0)) :
    Tendsto (fun i => r i / besselIC 0 (w i)) l (𝓝 A) ↔ nearCancellation l w r A := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h δ hδ
    filter_upwards [h δ hδ, hne] with i hi hi' _
    rw [dist_eq_norm] at hi
    rw [defect_identity hi', norm_mul]
    exact mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)
  · intro h δ hδ
    filter_upwards [h (δ/2) (half_pos hδ), hne, hw.eventually ev_quadrant,
        (tendsto_zero_iff_norm_tendsto_zero.mp hd).eventually_lt_const
          (by positivity : 0 < δ/4)] with i hi hi' hw' hdi
    have p : 0 < ‖scaled 0 (w i)‖ := norm_pos_iff.mpr (div_ne_zero (mul_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hi') (Complex.exp_ne_zero _))
      (root_ne hw'.1))
    rw [dist_eq_norm, ← mul_lt_mul_iff_left₀ p, ← norm_mul, ← defect_identity hi']
    rcases lt_or_ge ‖scaled 0 (w i)‖ (1 / 2) with u | u
    · exact (hi u).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hδ) p)
    · nlinarith
section AllPaths

variable {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x) (h1 : ∀ x, ε x ≤ Real.pi / 2)
include h0 h1

lemma retained_phase {a b : ℂ}
    (h : Tendsto (fun x => a + b * second (tilted x (ε x))) (punctured 0 ε) (𝓝 0)) :
    a = 0 ∧ (b = 0 ∨ Tendsto (fun x => x * ε x) (punctured 0 ε) atTop) := by
  have sample {u : ℝ} {τ : ℂ} (htau : τ = 1 ∨ τ = -1) (ht : ∀ k : ℕ,
      Complex.exp (-(2 * ((k * Real.pi + u : ℝ) : ℂ)) * Complex.I) = τ) :
      Tendsto (fun k : ℕ => a + b * (Complex.I * τ) *
        Real.exp (-(2 * ((k * Real.pi + u) * Real.sin (ε (k * Real.pi + u)))))) atTop (𝓝 0) := by
    let x := fun k : ℕ => k * Real.pi + u
    have hx : Tendsto x atTop atTop := seq_tendsto u
    have s : Tendsto (fun k => second (tilted (x k) (ε (x k))) -
        Real.exp (-(2 * (x k * Real.sin (ε (x k))))) * (Complex.I * τ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hx.const_div_atTop 2)
      filter_upwards [hx.eventually_gt_atTop 0] with k hk
      have := second_phase h0 h1 hk
      simpa only [x, ht] using this
    have d : Tendsto x atTop (punctured 0 ε) := by
      refine tendsto_inf.mpr ⟨hx, tendsto_principal.mpr ?_⟩
      have u := ((path_scaled h0 h1 0).comp hx).add s
      simp only [Nat.cast_zero, pow_zero, one_mul, add_zero] at u
      filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp u).eventually_lt_const one_pos]
        with k hk hz
      have z : scaled 0 (tilted (x k) (ε (x k))) = 0 := by rw [scaled, hz]; simp
      simp only [Function.comp_apply, z] at hk
      have bnd := Complex.abs_re_le_norm
        ((0 - (1 + second (tilted (x k) (ε (x k))))) +
          (second (tilted (x k) (ε (x k))) -
           Real.exp (-(2 * (x k * Real.sin (ε (x k))))) * (Complex.I * τ)))
      have bad := bnd.trans_lt hk
      have val (z : ℂ) (r : ℝ) : ((0 - (1 + z)) + (z - r * (Complex.I * τ))).re = -1 := by
        rcases htau with rfl | rfl <;> simp
      rw [val, abs_neg, abs_one] at bad
      exact (lt_irrefl _ bad)
    have r := (h.comp d).sub (s.const_mul b)
    rw [mul_zero, sub_zero] at r
    refine r.congr fun k => ?_
    simp only [Function.comp, x]
    ring
  have s1 := sample (u := 0) (τ := 1) (Or.inl rfl) fun k => by rw [add_zero]; exact exp_kpi k
  have s2 := sample (u := Real.pi / 2) (τ := -1) (Or.inr rfl) exp_kpi_half
  have d := (s1.sub s2).norm
  rw [sub_zero, norm_zero] at d
  have z : Tendsto (fun k : ℕ => ‖b‖ *
      Real.exp (-(2 * ((k * Real.pi + 0) * Real.sin (ε (k * Real.pi + 0)))))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) d
    have e (u v : ℝ) : a + b * (Complex.I * 1) * u - (a + b * (Complex.I * -1) * v) =
        b * Complex.I * ((u + v : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    gcongr
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have z' : Tendsto (fun k : ℕ => b * (Complex.I * 1) *
      Real.exp (-(2 * ((k * Real.pi + 0) * Real.sin (ε (k * Real.pi + 0)))))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine z.congr fun k => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, norm_one, mul_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have r := s1.sub z'
  simp only [add_sub_cancel_right, sub_zero] at r
  have a0 : a = 0 := tendsto_nhds_unique tendsto_const_nhds r
  refine ⟨a0, or_iff_not_imp_left.mpr fun b0 => ?_⟩
  simp only [a0, zero_add] at h
  have q := (h.div_const b).norm
  simp only [mul_div_cancel_left₀ _ b0, zero_div, norm_zero, norm_second, tilted_re] at q
  rw [tendsto_atTop]
  intro c
  filter_upwards [q.eventually_lt_const (Real.exp_pos (-(2 * c))),
    mem_inf_of_left (Ici_mem_atTop (0 : ℝ))] with x hx hx0
  have := Real.exp_lt_exp.mp hx
  linarith [sin_scale h0 (show 0 ≤ x from hx0)]

set_option maxHeartbeats 600000 in
/-- A fixed endpoint contrast forces large real tilt. With matching traces the only
additional test concerns points where the scaled denominator is small. -/
lemma retained_iff {ι : Type*} {l : Filter ι} {x : ι → ℝ} {r : ι → ℂ} {A B L : ℂ}
    (hx : Tendsto x l (punctured 0 ε)) {σ : ℝ → ι} (hs : Tendsto σ (punctured 0 ε) l) (hxs : ∀ t, x (σ t) = t)
    (hd : Tendsto (fun i => defect (r i) A (tilted (x i) (ε (x i))) -
      (B - A) * second (tilted (x i) (ε (x i)))) l (𝓝 0)) :
    Tendsto (fun i => r i / besselIC 0 (tilted (x i) (ε (x i)))) l (𝓝 L) ↔
      L = A ∧ (Tendsto (fun t => t * ε t) (punctured 0 ε) atTop ∨
        (B = A ∧ nearCancellation l (fun i => tilted (x i) (ε (x i))) r A)) := by
  let w := fun i => tilted (x i) (ε (x i))
  have hxt : Tendsto x l atTop := hx.mono_right inf_le_left
  have hw : Tendsto w l quadrant := (tilted_tendsto h0 h1).comp hxt
  have ne : ∀ᶠ i in l, besselIC 0 (w i) ≠ 0 := hx.eventually (mem_inf_of_right (mem_principal_self _))
  have hd0 (e : B = A) : Tendsto (fun i => defect (r i) A (w i)) l (𝓝 0) := by
    simpa only [e, sub_self, zero_mul, sub_zero] using hd
  constructor
  · intro ht
    have ts := ht.sub_const L
    rw [sub_self] at ts
    have bd : ∀ᶠ i in l, ‖scaled 0 (w i)‖ ≤ 3 := hw.eventually (quadrant_bounded 0)
    have z := ts.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le bd)
    have p : Tendsto (fun i => scaled 0 (w i) - (1 + second (w i))) l (𝓝 0) := by
      have v := scaled_tendsto 0
      simp only [Nat.cast_zero, pow_zero, one_mul] at v
      exact v.comp hw
    have t := (z.sub hd).sub (p.const_mul (A - L))
    rw [sub_zero, mul_zero, sub_zero] at t
    have v : Tendsto (fun i => (A - L) + (B - L) * second (w i)) l (𝓝 0) := by
      refine t.congr' ?_
      filter_upwards [ne] with i hi
      simp only [w] at hi ⊢
      rw [defect_identity hi]
      ring
    have q : Tendsto (fun t => (A - L) + (B - L) * second (tilted t (ε t))) (punctured 0 ε) (𝓝 0) := by
      refine (v.comp hs).congr fun t => ?_
      simp only [Function.comp, w, hxs]
    obtain ⟨lA, lB⟩ := retained_phase h0 h1 q
    have la := (sub_eq_zero.mp lA).symm
    subst L
    refine ⟨rfl, ?_⟩
    rcases lB with e | e
    · have eq := sub_eq_zero.mp e
      exact Or.inr ⟨eq, (regular_defect_iff hw ne (hd0 eq)).mp ht⟩
    · exact Or.inl e
  · rintro ⟨hL, h | ⟨e, he⟩⟩ <;> subst L
    · have hr : Tendsto (fun i => (w i).re) l atTop := by
        simp only [w, tilted_re]
        refine tendsto_atTop_mono' _ ?_ ((h.comp hx).const_mul_atTop
          (by positivity : 0 < 2 / Real.pi))
        filter_upwards [hxt.eventually_ge_atTop 0] with i hi
        change 2 / Real.pi * (x i * ε (x i)) ≤ _
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (Real.mul_le_sin (h0 _) (h1 _)) hi
      have t : Tendsto (fun i => second (w i)) l (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_second]
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (hr.const_mul_atTop (two_pos (α := ℝ)))
      have d := hd.add (t.const_mul (B - A))
      simp only [w, sub_add_cancel, mul_zero, add_zero] at d
      have s : Tendsto (fun i => scaled 0 (w i)) l (𝓝 1) := scaled_large hr 0
      refine (regular_defect_iff hw ne d).mpr ?_
      intro δ _
      filter_upwards [s.norm.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < ‖(1 : ℂ)‖)] with i hi h'
      exact absurd h' (not_lt.mpr hi.le)
    · exact (regular_defect_iff hw ne (hd0 e)).mpr he


/-- With totalized division, arbitrarily late exact zeros force a zero limit. -/
def zeroCompatible (ε : ℝ → ℝ) (A : ℂ) : Prop :=
  A = 0 ∨ ∀ᶠ t in atTop, besselIC 0 (tilted t (ε t)) ≠ 0

/-- Only use regular arguments to test relative errors. -/
def retained {ι : Type*} (l : Filter ι) (x : ι → ℝ) (ε : ℝ → ℝ) : Filter ι :=
  l ⊓ 𝓟 {i | besselIC 0 (tilted (x i) (ε (x i))) ≠ 0}

lemma total_test_iff {ι : Type*} {l : Filter ι} {x : ι → ℝ} {r : ι → ℂ} {A B L : ℂ}
    (hx : Tendsto x l atTop) {σ : ℝ → ι} (hs : Tendsto σ atTop l) (hxs : ∀ t, x (σ t) = t)
    (hd : Tendsto (fun i => defect (r i) A (tilted (x i) (ε (x i))) -
      (B - A) * second (tilted (x i) (ε (x i)))) l (𝓝 0)) :
    Tendsto (fun i => r i / besselIC 0 (tilted (x i) (ε (x i)))) l (𝓝 L) ↔
      L = A ∧ zeroCompatible ε A ∧ (Tendsto (fun t => t * ε t) (punctured 0 ε) atTop ∨
        (B = A ∧ nearCancellation (retained l x ε) (fun i => tilted (x i) (ε (x i))) r A)) := by
  have xr : Tendsto x (retained l x ε) (punctured 0 ε) :=
    tendsto_inf.mpr ⟨hx.mono_left inf_le_left, tendsto_principal.mpr
      (mem_inf_of_right (mem_principal_self _))⟩
  have sr : Tendsto σ (punctured 0 ε) (retained l x ε) := by
    refine tendsto_inf.mpr ⟨hs.mono_left inf_le_left, tendsto_principal.mpr ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with t ht
    rw [hxs]
    exact ht
  have rr := retained_iff h0 h1 (L := L) xr sr hxs (hd.mono_left inf_le_left)
  constructor
  · intro ht
    obtain ⟨rfl, h⟩ := rr.mp (ht.mono_left inf_le_left)
    refine ⟨rfl, or_iff_not_imp_left.mpr fun hn => ?_, h⟩
    filter_upwards [(ht.comp hs).eventually_ne hn] with t ht' hz
    simp only [Function.comp_apply, hxs, hz, div_zero, ne_eq, not_true_eq_false] at ht'
  · rintro ⟨e, hz, h⟩
    have ht := rr.mpr ⟨e, h⟩
    rcases hz with hA | hne
    · have l0 : L = 0 := e.trans hA
      intro s hs
      have t := ht.eventually (show ∀ᶠ y in 𝓝 L, y ∈ s from hs)
      rw [retained, eventually_inf_principal] at t
      change ∀ᶠ i in l, r i / besselIC 0 (tilted (x i) (ε (x i))) ∈ s
      filter_upwards [t] with i hi
      by_cases hh : besselIC 0 (tilted (x i) (ε (x i))) = 0
      · rw [hh, div_zero, ← l0]
        exact mem_of_mem_nhds hs
      · exact hi hh
    · exact ht.mono_left (le_inf le_rfl (le_principal_iff.mpr (hx.eventually hne)))

variable {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi))
include hf hp

/-- Joint criterion on arbitrary paths, using Lean’s division by zero. The limit must be
2π f(0), hence zero if exact zeros occur arbitrarily late. Away from the zeros, unequal traces force x ε → ∞. -/
theorem individual_joint_iff (L : ℂ) :
    Tendsto (fun p : ℕ × ℝ => pair f (normSum p.1 (tilted p.2 (ε p.2)))) (atTop ×ˢ atTop) (𝓝 L) ↔
      L = 2 * Real.pi * f 0 ∧ zeroCompatible ε (2 * Real.pi * f 0) ∧
      (Tendsto (fun x => x * ε x) (punctured 0 ε) atTop ∨
        (2 * Real.pi * f Real.pi = 2 * Real.pi * f 0 ∧
          nearCancellation (retained (atTop ×ˢ atTop) Prod.snd ε) (fun p : ℕ × ℝ => tilted p.2 (ε p.2))
            (fun p => pair f (rawSum p.1 (tilted p.2 (ε p.2)))) (2 * Real.pi * f 0))) := by
  obtain ⟨C, _, hc⟩ := individual_bound hf hp
  have hs : Tendsto (fun x : ℝ => (⌊x⌋₊, x)) atTop (atTop ×ˢ atTop) :=
    tendsto_nat_floor_atTop.prodMk tendsto_id
  simp only [pair_normSum_eq_div]
  refine total_test_iff h0 h1 tendsto_snd hs (fun _ => rfl) ?_
  exact asymptotic_defect ((tilted_tendsto h0 h1).comp tendsto_snd)
    ((tendsto_Icc_sum (hasSum_moment_zero hf hp)).comp tendsto_fst)
    ((tendsto_Icc_sum (hasSum_moment_pi hf hp)).comp tendsto_fst)
    (C := C) fun p => hc p.1 _

/-- Cutoff first, allowing recurring exact zeros. Only the full integral enters the relative
error test on the retained arguments. -/
theorem individual_cutoff_first_iff (L : ℂ) :
    IteratedLimit (fun (x : ℝ) (N : ℕ) => pair f (normSum N (tilted x (ε x)))) atTop atTop L ↔
      L = 2 * Real.pi * f 0 ∧ zeroCompatible ε (2 * Real.pi * f 0) ∧
      (Tendsto (fun x => x * ε x) (punctured 0 ε) atTop ∨
        (2 * Real.pi * f Real.pi = 2 * Real.pi * f 0 ∧
          nearCancellation (punctured 0 ε) (fun x => tilted x (ε x))
            (fun x => pair f (ker (tilted x (ε x)))) (2 * Real.pi * f 0))) := by
  obtain ⟨C, _, hc⟩ := full_bound hf hp
  let g := fun x => pair f (ker (tilted x (ε x))) / besselIC 0 (tilted x (ε x))
  have hg (x : ℝ) : Tendsto (fun N => pair f (normSum N (tilted x (ε x)))) atTop (𝓝 (g x)) := by
    have e (w : ℂ) : pair f (fun t => Complex.exp (w * Real.cos t) / besselIC 0 w) =
        pair f (ker w) / besselIC 0 w := by
      unfold pair T001_130.ker
      rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun t _ => by ring
    unfold g
    rw [← e]
    exact cutoff_limit hf.continuous _
  refine Iff.trans (b := Tendsto g atTop (𝓝 L)) ?_ ?_
  · constructor
    · rintro ⟨k, hk, hl⟩
      exact hl.congr' (hk.mono fun x hx => tendsto_nhds_unique hx (hg x))
    · exact fun h => ⟨g, Eventually.of_forall hg, h⟩
  · refine total_test_iff h0 h1 tendsto_id tendsto_id (fun _ => rfl) ?_
    exact asymptotic_defect (tilted_tendsto h0 h1) tendsto_const_nhds tendsto_const_nhds
      (C := C) fun _ => hc _

/-- Volume first, allowing recurring exact zeros. Zero compatibility applies to every
sufficiently large cutoff individually. When x ε fails to diverge on the retained domain,
the two truncated endpoint traces must also agree eventually. -/
theorem individual_volume_first_iff (L : ℂ) :
    IteratedLimit (fun (N : ℕ) (x : ℝ) => pair f (normSum N (tilted x (ε x)))) atTop atTop L ↔
      L = 2 * Real.pi * f 0 ∧ ∀ᶠ N in atTop, zeroCompatible ε (atZero f N) ∧
        (Tendsto (fun x => x * ε x) (punctured 0 ε) atTop ∨
          (atPi f N = atZero f N ∧
          nearCancellation (punctured 0 ε) (fun x => tilted x (ε x))
            (fun x => pair f (rawSum N (tilted x (ε x)))) (atZero f N))) := by
  obtain ⟨C, _, hc⟩ := individual_bound hf hp
  have fixed (N : ℕ) (M : ℂ) :
      Tendsto (fun x => pair f (normSum N (tilted x (ε x)))) atTop (𝓝 M) ↔
        M = atZero f N ∧ zeroCompatible ε (atZero f N) ∧ (Tendsto (fun x => x * ε x) (punctured 0 ε) atTop ∨
          (atPi f N = atZero f N ∧ nearCancellation (punctured 0 ε) (fun x => tilted x (ε x))
            (fun x => pair f (rawSum N (tilted x (ε x)))) (atZero f N))) := by
    simp only [pair_normSum_eq_div]
    refine total_test_iff h0 h1 tendsto_id tendsto_id (fun _ => rfl) ?_
    exact asymptotic_defect (tilted_tendsto h0 h1) tendsto_const_nhds tendsto_const_nhds
      (C := C) fun _ => hc N _
  have z : Tendsto (atZero f) atTop (𝓝 (2 * Real.pi * f 0)) :=
    tendsto_Icc_sum (hasSum_moment_zero hf hp)
  constructor
  · rintro ⟨g, hg, hl⟩
    have eq : g =ᶠ[atTop] atZero f := hg.mono fun N h => ((fixed N _).mp h).1
    exact ⟨tendsto_nhds_unique (hl.congr' eq) z, hg.mono fun N h => ((fixed N _).mp h).2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨atZero f, h.mono fun N hn => (fixed N _).mpr ⟨rfl, hn⟩, z⟩

end AllPaths

/-- A concrete π-periodic test which vanishes at both stationary points. -/
def twoZeros (t : ℝ) : ℂ := Complex.exp (-(Complex.I * (2 : ℤ) * t)) - 1

theorem twoZeros_properties : ContDiff ℝ 1 twoZeros ∧ Function.Periodic twoZeros Real.pi ∧
    twoZeros 0 = 0 ∧ twoZeros Real.pi = 0 := by
  have p : Function.Periodic twoZeros Real.pi := fun t => by
    unfold twoZeros
    rw [show -(Complex.I * (2 : ℤ) * ((t + Real.pi : ℝ) : ℂ)) =
      -(Complex.I * (2 : ℤ) * t) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have z : twoZeros 0 = 0 := by simp [twoZeros]
  refine ⟨?_, p, z, by simpa using (p 0).trans z⟩
  have : ContDiff ℝ 1 fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
  unfold twoZeros
  fun_prop

section
attribute [local irreducible] besselIC

lemma twoZeros_eval {N : ℕ} (hN : 2 ≤ N) {w : ℂ} (hw : besselIC 0 w ≠ 0) :
    pair twoZeros (normSum N w) = 2 * Real.pi * (mode 2 w - 1) := by
  have e : pair twoZeros (rawSum N w) =
      pair (fun t => Complex.exp (-(Complex.I * (2 : ℤ) * t))) (rawSum N w) -
        pair (fun _ => 1) (rawSum N w) := by
    unfold twoZeros pair
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub]
    · exact (by unfold rawSum; fun_prop : Continuous fun t : ℝ =>
        Complex.exp (-(Complex.I * (2 : ℤ) * t)) * rawSum N w t).intervalIntegrable _ _
    · exact (by unfold rawSum; fun_prop : Continuous fun t : ℝ =>
        (1 : ℂ) * rawSum N w t).intervalIntegrable _ _
  rw [pair_normSum_eq_div, e, pair_exp_rawSum (k := 2) hN, pair_one_rawSum, sub_div,
    mul_div_cancel_right₀ _ hw, mul_div_assoc, mode, mul_sub, mul_one]

end

/-- With eventually nonzero I₀, joint and both iterated limits for this test have the same criterion as
the second mode. Even with π-periodicity and both traces zero, convergence still requires the scaled denominator growth condition. -/
theorem twoZeros_iff {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x) (h1 : ∀ x, ε x ≤ Real.pi / 2)
    (hne : ∀ᶠ x in atTop, besselIC 0 (tilted x (ε x)) ≠ 0) :
    let P := fun (N : ℕ) (x : ℝ) => pair twoZeros (normSum N (tilted x (ε x)))
    List.TFAE [Tendsto (fun x => x * ‖scaled 0 (tilted x (ε x))‖) atTop atTop,
      ∃ L, Tendsto (fun p : ℕ × ℝ => P p.1 p.2) (atTop ×ˢ atTop) (𝓝 L),
      ∃ L, IteratedLimit P atTop atTop L,
      ∃ L, IteratedLimit (fun x N => P N x) atTop atTop L] := by
  intro P
  let g := fun x => 2 * Real.pi * (mode 2 (tilted x (ε x)) - 1)
  have he : ∀ᶠ x in atTop, ∀ N : ℕ, 2 ≤ N → P N x = g x :=
    hne.mono fun _ hw _ hn => twoZeros_eval hn hw
  have e : Tendsto (fun x => x * ‖scaled 0 (tilted x (ε x))‖) atTop atTop ↔
      ∃ L, Tendsto g atTop (𝓝 L) := by
    have q := (even_ratio_iff h0 h1 (n := 2) (m := 0) (by decide) (by decide)).trans
      (scaled_iff 0).symm
    refine q.symm.trans ⟨?_, ?_⟩
    · rintro ⟨L, h⟩
      exact ⟨_, (h.sub_const 1).const_mul (2 * Real.pi : ℂ)⟩
    · rintro ⟨L, h⟩
      refine ⟨_, ((h.div_const (2 * Real.pi : ℂ)).add_const 1).congr fun x => ?_⟩
      have c : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      unfold g
      rw [mul_div_cancel_left₀ _ c, sub_add_cancel, mode]
  have k : ∀ᶠ x in atTop, Tendsto (fun N => P N x) atTop (𝓝 (g x)) := by
    filter_upwards [he] with x hx
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun N hn => (hx N hn).symm)
  tfae_have 1 → 2 := by
    intro ht
    obtain ⟨L, hl⟩ := e.mp ht
    refine ⟨L, (hl.comp tendsto_snd).congr' ?_⟩
    filter_upwards [tendsto_snd.eventually he, tendsto_fst.eventually (eventually_ge_atTop 2)]
      with p hx hn using (hx _ hn).symm
  tfae_have 2 → 1 := by
    rintro ⟨L, hl⟩
    have hs : Tendsto (fun x : ℝ => (⌊x⌋₊, x)) atTop (atTop ×ˢ atTop) :=
      tendsto_nat_floor_atTop.prodMk tendsto_id
    refine e.mpr ⟨L, (hl.comp hs).congr' ?_⟩
    filter_upwards [he, tendsto_nat_floor_atTop.eventually (eventually_ge_atTop 2)]
      with x hx hn using hx _ hn
  tfae_have 1 → 3 := by
    intro ht
    obtain ⟨L, hl⟩ := e.mp ht
    refine ⟨L, fun _ => L, ?_, tendsto_const_nhds⟩
    filter_upwards [eventually_ge_atTop 2] with N hn
    exact hl.congr' (he.mono fun _ hx => (hx N hn).symm)
  tfae_have 3 → 1 := by
    rintro ⟨_, k', hk, _⟩
    obtain ⟨N, hn, hn'⟩ := (hk.and (eventually_ge_atTop 2)).exists
    exact e.mpr ⟨k' N, hn.congr' (he.mono fun _ hx => hx N hn')⟩
  tfae_have 1 → 4 := by
    intro ht
    obtain ⟨L, hl⟩ := e.mp ht
    exact ⟨L, g, k, hl⟩
  tfae_have 4 → 1 := by
    rintro ⟨L, k', hk, hl⟩
    refine e.mpr ⟨L, hl.congr' ?_⟩
    filter_upwards [hk, k] with x hx hx' using tendsto_nhds_unique hx hx'
  tfae_finish

/-- Half-periodicity implies equality of the two traces at every symmetric cutoff. -/
theorem pi_periodic_traces {f : ℝ → ℂ} (hp : Function.Periodic f Real.pi) (N : ℕ) :
    atPi f N = atZero f N := by
  refine Finset.sum_congr rfl fun d _ => ?_
  let g := fun t : ℝ => f t * Complex.exp (Complex.I * d * t)
  have pg : Function.Periodic g (2 * Real.pi) := by
    intro t
    have e : Complex.exp (Complex.I * d * ((t + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * d * t) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨d, by push_cast; ring⟩
    unfold g
    rw [e, show t + 2 * Real.pi = t + Real.pi + Real.pi by ring, hp, hp]
  have id (t : ℝ) : g (t + Real.pi) = g t * (-1 : ℂ) ^ d.natAbs := by
    have e : Complex.exp (Complex.I * d * (Real.pi : ℂ)) = (-1 : ℂ) ^ d.natAbs := by
      rw [show Complex.I * d * (Real.pi : ℂ) = (d : ℂ) * (Real.pi * Complex.I) by ring,
        Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
      rcases Int.natAbs_eq d with h | h
      · conv_lhs => rw [h, zpow_natCast]
      · conv_lhs => rw [h, zpow_neg, zpow_natCast]
        rcases neg_one_pow_eq_or ℂ d.natAbs with h' | h' <;> simp [h']
    unfold g
    rw [hp, Complex.ofReal_add, mul_add, Complex.exp_add, e]
    ring
  have s := intervalIntegral.integral_comp_add_right (a := -Real.pi) (b := Real.pi) g Real.pi
  have t := pg.intervalIntegral_add_eq (-Real.pi + Real.pi) (-Real.pi)
  rw [show -Real.pi + Real.pi + 2 * Real.pi = Real.pi + Real.pi by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at t
  simp_rw [id] at s
  rw [intervalIntegral.integral_mul_const, t] at s
  exact s

/-- A positive lower bound on the real part suffices for the joint and cutoff-first
limits if the traces agree. For volume first the same equality at each
sufficiently large cutoff suffices. No growth to infinity of the real part is required here. -/
theorem matched_strip {w : ℝ → ℂ} (hw : Tendsto w atTop quadrant)
    {c : ℝ} (hc : 0 < c) (hr : ∀ᶠ x in atTop, c ≤ (w x).re)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi))
    (he : f Real.pi = f 0) :
    Tendsto (fun p : ℕ × ℝ => pair f (normSum p.1 (w p.2))) (atTop ×ˢ atTop)
        (𝓝 (2 * Real.pi * f 0)) ∧
    IteratedLimit (fun (x : ℝ) (N : ℕ) => pair f (normSum N (w x))) atTop atTop (2 * Real.pi * f 0) ∧
    ((∀ᶠ N in atTop, atPi f N = atZero f N) →
      IteratedLimit (fun (N : ℕ) (x : ℝ) => pair f (normSum N (w x))) atTop atTop (2 * Real.pi * f 0)) := by
  obtain ⟨C, _, hC⟩ := individual_bound hf hp
  obtain ⟨κ, hκ, hk⟩ := scaled_lower 0
  have p : 0 < κ * min 1 c := mul_pos hκ (lt_min one_pos hc)
  have bd : ∀ᶠ x in atTop, κ * min 1 c ≤ ‖scaled 0 (w x)‖ := by
    filter_upwards [hr, hw.eventually hk] with x hx hx'
    exact (mul_le_mul_of_nonneg_left (min_le_min le_rfl hx) hκ.le).trans hx'
  have ne : ∀ᶠ x in atTop, besselIC 0 (w x) ≠ 0 := by
    filter_upwards [bd] with x hx hz
    rw [scaled, hz] at hx
    simp at hx
    exact (not_le_of_gt p) hx
  have aux {ι : Type} {l : Filter ι} {u : ι → ℝ} {n : ι → ℕ} {a : ℂ}
      (hu : Tendsto u l atTop) (ha : Tendsto (fun i => atZero f (n i)) l (𝓝 a))
      (hb : Tendsto (fun i => atPi f (n i)) l (𝓝 a)) :
      Tendsto (fun i => pair f (normSum (n i) (w (u i)))) l (𝓝 a) := by
    let r := fun i => pair f (rawSum (n i) (w (u i)))
    have d : Tendsto (fun i => defect (r i) a (w (u i))) l (𝓝 0) := by
      have t := asymptotic_defect (r := r) (hw.comp hu) ha hb (C := C) fun i => hC (n i) _
      simp only [sub_self, zero_mul, sub_zero] at t
      exact t
    simp only [pair_normSum_eq_div]
    refine (regular_defect_iff (hw.comp hu) (hu.eventually ne) d).mpr ?_
    intro δ hδ
    filter_upwards [hu.eventually bd, (tendsto_zero_iff_norm_tendsto_zero.mp d).eventually_lt_const
      (mul_pos hδ p)] with i hi hi' _
    exact hi'.le.trans (mul_le_mul_of_nonneg_left hi hδ.le)
  have z : Tendsto (atZero f) atTop (𝓝 (2 * Real.pi * f 0)) :=
    tendsto_Icc_sum (hasSum_moment_zero hf hp)
  have v : Tendsto (atPi f) atTop (𝓝 (2 * Real.pi * f 0)) := by
    have t := tendsto_Icc_sum (hasSum_moment_pi hf hp)
    rw [he] at t
    exact t
  have j := aux (ι := ℕ × ℝ) (u := Prod.snd) (n := Prod.fst) (l := atTop ×ˢ atTop) tendsto_snd
    (z.comp tendsto_fst) (v.comp tendsto_fst)
  refine ⟨j, ⟨_, Eventually.of_forall (fun x => cutoff_limit hf.continuous (w x)), ?_⟩, ?_⟩
  · exact iterated_of_joint (F := fun N x => pair f (normSum N (w x))) j
      (fun x => cutoff_limit hf.continuous (w x))
  · intro hn
    refine ⟨atZero f, ?_, z⟩
    filter_upwards [hn] with N hN
    exact aux (u := id) (n := fun _ => N) tendsto_id tendsto_const_nhds
      (by simp only [hN]; exact tendsto_const_nhds)

/-! ### Nonperiodic functions and interval windows, with the cutoff removed first -/

section Windows

variable {ι : Type*} {l : Filter ι} {w : ι → ℂ}
  (h : Tendsto (fun i => (w i).re) l atTop)

include h

/-- An oscillatory integral error estimate adapted to the normalization by the zeroth mode. -/
lemma negligible_integral {g : ι → ℂ} {A B : ℝ}
    (hg : ∀ᶠ i in l, ‖g i‖ ≤ A * Real.exp (w i).re * ‖w i‖ ^ (-(2 / 3) : ℝ) + B / √‖w i‖) :
    Tendsto (fun i => g i / besselIC 0 (w i)) l (𝓝 0) := by
  have hn : Tendsto (fun i => ‖w i‖) l atTop :=
    tendsto_atTop_mono (fun i => (le_abs_self _).trans (Complex.abs_re_le_norm (w i))) h
  have lim : Tendsto (fun i => A * ‖w i‖ ^ (-(1 / 6) : ℝ) + B * Real.exp (-(w i).re)) l (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hn).const_mul A).add
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul B)
  have z : Tendsto (fun i => g i * Complex.exp (-w i) / root (w i)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [hg, hn.eventually_gt_atTop 0] with i hi nw
    have sw := Real.sqrt_pos.mpr nw
    rw [div_eq_mul_one_div, norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, norm_div, norm_one]
    have ex : Real.exp (w i).re * Real.exp (-(w i).re) = 1 := by rw [← Real.exp_add]; simp
    calc _ ≤ (A * Real.exp (w i).re * ‖w i‖ ^ (-(2 / 3) : ℝ) + B / √‖w i‖) *
          Real.exp (-(w i).re) * √‖w i‖ := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le)
            (inv_norm_root_le (norm_pos_iff.mp nw)) (by positivity)
            (mul_nonneg ((norm_nonneg _).trans hi) (Real.exp_pos _).le)
      _ = A * (Real.exp (w i).re * Real.exp (-(w i).re)) * (‖w i‖ ^ (-(2 / 3) : ℝ) * √‖w i‖) +
          (B / √‖w i‖ * √‖w i‖) * Real.exp (-(w i).re) := by ring
      _ = _ := by rw [ex, mul_one, rpow_sixth nw, div_mul_cancel₀ _ sw.ne']
  have q := (z.const_mul (Real.pi : ℂ)).div (scaled_large h 0) one_ne_zero
  rw [mul_zero, zero_div] at q
  refine q.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  simp only [Pi.div_apply, Nat.cast_zero, scaled, ← mul_div_assoc, ← mul_assoc]
  rw [div_div_div_cancel_right₀ (root_ne (norm_pos_iff.mp hi)),
    mul_div_mul_right _ _ (Complex.exp_ne_zero _),
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

omit h in
lemma ker_mass (z : ℂ) : (∫ t in (0 : ℝ)..Real.pi, ker z t) = Real.pi * besselIC 0 z := by
  rw [pi_bessel]
  simp

lemma half_pairing {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun i => (∫ t in (0 : ℝ)..Real.pi, f t * ker (w i) t) / besselIC 0 (w i)) l
      (𝓝 (f 0 * Real.pi)) := by
  let B := ∫ t in (0 : ℝ)..Real.pi, ‖deriv f t‖ ^ 2
  have z : Tendsto (fun i => (∫ t in (0 : ℝ)..Real.pi, (f t - f 0) * ker (w i) t) /
      besselIC 0 (w i)) l (𝓝 0) := by
    refine negligible_integral h (A := 5 * B + 150) (B := 5 * B + 150) ?_
    filter_upwards [h.eventually_gt_atTop 0] with i hi
    have hw : w i ≠ 0 := fun hw => by simp [hw] at hi
    have hd (t : ℝ) : HasDerivAt (fun t => f t - f 0) (deriv f t) t :=
      ((hf.differentiable one_ne_zero t).hasDerivAt).sub_const _
    refine (vanishing_bound hd (hf.continuous_deriv le_rfl) (sub_self _) (B := B) le_rfl hw hi.le).trans_eq ?_
    ring
  have p := z.add_const (f 0 * Real.pi)
  rw [zero_add] at p
  refine p.congr' ?_
  filter_upwards [(ratio_large h 0 0).1] with i hi
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub ((hf.continuous.fun_mul (ker_continuous _)).intervalIntegrable _ _)
    (((ker_continuous (w i)).const_mul (f 0)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, ker_mass, ← mul_assoc, sub_div, mul_div_cancel_right₀ _ hi,
    sub_add_cancel]

/-- At fixed argument take the cutoff to infinity, then send the real part of the argument to
infinity. No condition on the endpoint values or derivatives at ±π is needed. -/
theorem nonperiodic_pairing {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    IteratedLimit (fun i (N : ℕ) => pair f (normSum N (w i))) l atTop (2 * Real.pi * f 0) := by
  refine ⟨fun i => pair f (fun t => ker (w i) t / besselIC 0 (w i)),
    Eventually.of_forall fun i => cutoff_limit hf.continuous (w i), ?_⟩
  have hn : ContDiff ℝ 1 (fun t => f (-t)) := hf.comp (contDiff_id.neg)
  have p := (half_pairing h hn).add (half_pairing h hf)
  rw [neg_zero, show f 0 * Real.pi + f 0 * Real.pi = 2 * Real.pi * f 0 by ring] at p
  refine p.congr fun i => ?_
  have hi := hf.continuous.fun_mul (ker_continuous (w i))
  have r := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) fun t => f t * ker (w i) t
  simp only [neg_zero, show ∀ x, ker (w i) (-x) = ker (w i) x by
    intro x; simp [T001_130.ker]] at r
  unfold pair
  simp only [← mul_div_assoc]
  rw [intervalIntegral.integral_div, ← add_div, r, intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (-Real.pi) 0) (hi.intervalIntegrable 0 Real.pi)]

/-- The oriented integral from a fixed positive endpoint to π/2 is negligible after normalization,
including the endpoint π where the phase derivative vanishes. -/
lemma window_tail {u : ℝ} (hu : 0 < u) (hp : u ≤ Real.pi) :
    Tendsto (fun i => tail (w i) u / besselIC 0 (w i)) l (𝓝 0) := by
  rcases le_total u (Real.pi / 2) with hu' | hu'
  · refine negligible_integral h (A := Real.pi / u) (B := 0) ?_
    filter_upwards [h.eventually_ge_atTop 1] with i hi
    have hn : 1 ≤ ‖w i‖ := hi.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hw := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hn)
    rw [zero_div, add_zero]
    calc _ ≤ Real.pi * Real.exp (w i).re / (‖w i‖ * u) :=
            tail_le_div hw hu hu' fun t _ => norm_ker_le (zero_le_one.trans hi) t
      _ = Real.pi / u * Real.exp (w i).re * ‖w i‖ ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
          (by positivity)
  · refine negligible_integral h (A := 0) (B := 5) ?_
    filter_upwards [h.eventually_gt_atTop 0] with i hi
    have hw : w i ≠ 0 := fun hw => by simp [hw] at hi
    have hneg : tail (w i) u = -tail (-w i) (Real.pi - u) := by
      have r := intervalIntegral.integral_comp_sub_left (a := Real.pi - u) (b := Real.pi / 2)
        (ker (w i)) Real.pi
      rw [sub_sub_cancel, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at r
      unfold tail
      rw [intervalIntegral.integral_symm, ← r]
      apply congrArg Neg.neg
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [T001_130.ker, Real.cos_pi_sub]
    have m (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 2)) : ‖ker (-w i) t‖ ≤ 1 := by
      rw [norm_ker, Real.exp_le_one_iff, Complex.neg_re, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hi.le
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩))
    have q := tail_le_sqrt (neg_ne_zero.mpr hw) (sub_nonneg.mpr hp)
      (by linarith : Real.pi - u ≤ Real.pi / 2) m
    simpa only [hneg, norm_neg, zero_mul, zero_add, mul_one] using q

lemma window_positive {u : ℝ} (hu : 0 < u) (hp : u ≤ Real.pi) :
    Tendsto (fun i => (∫ t in (0 : ℝ)..u, ker (w i) t) / besselIC 0 (w i)) l (𝓝 ↑Real.pi) := by
  have p := ((window_tail h Real.pi_pos le_rfl).sub (window_tail h hu hp)).const_add (Real.pi : ℂ)
  rw [sub_zero, add_zero] at p
  refine p.congr' ?_
  filter_upwards [(ratio_large h 0 0).1] with i hi
  have hk := ker_continuous (w i)
  have e (v : ℝ) : (∫ t in (0 : ℝ)..v, ker (w i) t) + tail (w i) v = tail (w i) 0 :=
    intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable _ _)
      (hk.intervalIntegrable _ _)
  have e' := e Real.pi
  rw [ker_mass] at e'
  rw [show (∫ t in (0 : ℝ)..u, ker (w i) t) = ↑Real.pi * besselIC 0 (w i) +
    tail (w i) Real.pi - tail (w i) u from eq_sub_of_add_eq ((e u).trans e'.symm),
    sub_div, add_div, mul_div_cancel_right₀ _ hi, add_sub_assoc]

omit h in
/-- Limiting oriented mass on the interval from 0 to a given point. -/
def windowPrimitive (u : ℝ) : ℂ := if u < 0 then -↑Real.pi else if u = 0 then 0 else ↑Real.pi

lemma window_primitive_limit {u : ℝ} (hu : u ∈ Icc (-Real.pi) Real.pi) :
    Tendsto (fun i => (∫ t in (0 : ℝ)..u, ker (w i) t) / besselIC 0 (w i)) l
      (𝓝 (windowPrimitive u)) := by
  rcases lt_trichotomy u 0 with hn | rfl | hp
  · rw [windowPrimitive, ite_eq_left hn]
    refine (window_positive h (neg_pos.mpr hn) (neg_le.mpr hu.1)).neg.congr fun i => ?_
    have r := intervalIntegral.integral_comp_neg (a := 0) (b := -u) (ker (w i))
    simp only [neg_zero, neg_neg, show ∀ x, ker (w i) (-x) = ker (w i) x by
      intro x; simp [T001_130.ker]] at r
    rw [← neg_div, r, ← intervalIntegral.integral_symm]
  · simp [windowPrimitive, tendsto_const_nhds]
  · rw [windowPrimitive, ite_eq_right hp.not_gt, ite_eq_right hp.ne']
    exact window_positive h hp hu.2

omit h in
lemma window_cutoff (a b : ℝ) (z : ℂ) :
    Tendsto (fun N => ∫ t in a..b, normSum N z t) atTop
      (𝓝 ((∫ t in a..b, ker z t) / besselIC 0 z)) := by
  have hc (N : ℕ) : Continuous (rawSum N z) := by
    have cf (d : ℤ) : Continuous (fun t : ℝ => Complex.exp (Complex.I * d * t) * besselIC d z) :=
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.const_mul (Complex.I * d))).mul_const _
    exact continuous_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun d _ => cf d
  have q : Tendsto (fun N => ∫ t in a..b, rawSum N z t) atTop (𝓝 (∫ t in a..b, ker z t)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun N => rawSum N z) (f := ker z) (fun _ => ∑' d : ℤ, ‖besselIC d z‖)
      (Eventually.of_forall fun N => (hc N).aestronglyMeasurable)
      (Eventually.of_forall fun N => Eventually.of_forall fun t _ => norm_rawSum_le N z t)
      intervalIntegrable_const (Eventually.of_forall fun t _ => rawSum_tendsto z t)
  refine (q.div_const _).congr fun N => ?_
  rw [← intervalIntegral.integral_div]
  rfl

/-- Pair the normalized sector sum with the indicator of a fixed window in [−π, π].
Take the cutoff limit first and then Re w → ∞. The integral ignores endpoint conventions. For a < b the mass tends to 2π if zero is
interior, π if it is an endpoint, and zero otherwise. A singleton has zero mass. -/
theorem indicator_pairing {a b : ℝ} (ha : -Real.pi ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IteratedLimit (fun i (N : ℕ) => ∫ t in a..b, normSum N (w i) t) l atTop
      (windowPrimitive b - windowPrimitive a) := by
  refine ⟨fun i => (∫ t in a..b, ker (w i) t) / besselIC 0 (w i),
    Eventually.of_forall fun i => window_cutoff a b (w i), ?_⟩
  · refine ((window_primitive_limit h (u := b) ⟨ha.trans hab, hb⟩).sub
      (window_primitive_limit h (u := a) ⟨ha, hab.trans hb⟩)).congr fun i => ?_
    have hk := ker_continuous (w i)
    rw [← sub_div, ← intervalIntegral.integral_add_adjacent_intervals
      (hk.intervalIntegrable 0 a) (hk.intervalIntegrable a b), add_sub_cancel_left]

omit h in
/-- The jump between the two endpoints contributes a boundary term in each Fourier moment.
It cancels in the sine series because the cutoff is symmetric. -/
lemma symmetric_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (N : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ d ∈ Finset.Icc (-(N : ℤ)) N,
      moment f d * ((Real.cos (d * s) : ℂ) - 1))
      (∑ d ∈ Finset.Icc (-(N : ℤ)) N,
        (-Complex.I * moment (deriv f) d) * (Real.sin (d * t) : ℂ)) t := by
  let jump (d : ℤ) := (f Real.pi - f (-Real.pi)) * Complex.exp (Complex.I * d * Real.pi)
  have byParts (d : ℤ) :
      Complex.I * d * moment f d = jump d - moment (deriv f) d := by
    have he (s : ℝ) : HasDerivAt (fun v : ℝ => Complex.exp (Complex.I * d * v))
        (Complex.I * d * Complex.exp (Complex.I * d * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id (s : ℂ)).const_mul (Complex.I * d)).cexp.comp_ofReal
    have h' := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -Real.pi) (b := Real.pi)
      (u := f) (v := fun s : ℝ => Complex.exp (Complex.I * d * s))
      (fun s _ => (hf.differentiable one_ne_zero s).hasDerivAt) (fun s _ => he s)
      ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ =>
        Complex.I * d * Complex.exp (Complex.I * d * s)).intervalIntegrable _ _)
    have e : Complex.exp (Complex.I * d * ((-Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * d * Real.pi) := by
      symm
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨d, by push_cast; ring⟩
    rw [e, ← sub_mul] at h'
    unfold moment jump
    rw [← h', ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have cancel : ∑ d ∈ Finset.Icc (-(N : ℤ)) N,
      (Complex.I * jump d) * (Real.sin (d * t) : ℂ) = 0 := by
    have sym (d : ℤ) : jump (-d) = jump d := by
      unfold jump
      congr 1
      symm
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨d, by push_cast; ring⟩
    rw [sum_symm]
    simp only [sym, Int.cast_zero, zero_mul, Real.sin_zero, Complex.ofReal_zero,
      mul_zero, Int.cast_neg, neg_mul, Real.sin_neg, Complex.ofReal_neg, mul_neg,
      add_neg_cancel, Finset.sum_const_zero, add_zero]
  rw [← add_zero (∑ d ∈ Finset.Icc (-(N : ℤ)) N,
    (-Complex.I * moment (deriv f) d) * (Real.sin (d * t) : ℂ)), ← cancel, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun d _ => ?_
  have hd : HasDerivAt (fun s : ℝ => Real.cos (d * s)) (-Real.sin (d * t) * (d * 1)) t :=
    HasDerivAt.comp (h₂ := Real.cos) t (Real.hasDerivAt_cos (d * t))
      ((hasDerivAt_id' t).const_mul (d : ℝ))
  convert (hd.ofReal_comp.sub_const 1).const_mul (moment f d) using 1
  push_cast
  have eq := byParts d
  rw [eq_sub_iff_add_eq] at eq
  rw [← eq]
  ring_nf
  simp [Complex.I_sq]

omit h in
lemma nonperiodic_bound {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    ∃ B : ℝ, ∀ (N : ℕ) (z : ℂ), z ≠ 0 → 0 ≤ z.re →
      ‖Real.pi * (pair f (rawSum N z) - (∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d) *
        besselIC 0 z)‖ ≤ B * Real.exp z.re * ‖z‖ ^ (-(2 / 3) : ℝ) + B / √‖z‖ := by
  have sm := summable_sq_moment (hf.continuous_deriv le_rfl)
  let A := ∑' d : ℤ, ‖moment (deriv f) d‖ ^ 2
  refine ⟨5 * (Real.pi * A) + 150, fun N z hz hr => ?_⟩
  let F := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have est := sin_sum_bound F fun d => -Complex.I * moment (deriv f) d
  have hb : ∫ t in (0 : ℝ)..Real.pi, ‖∑ d ∈ F,
      (-Complex.I * moment (deriv f) d) * (Real.sin (d * t) : ℂ)‖ ^ 2 ≤ Real.pi * A := by
    refine est.trans ?_
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left (sm.sum_le_tsum F fun _ _ => by positivity) Real.pi_pos.le
  have b := vanishing_bound (symmetric_deriv hf N) (by fun_prop) (by simp) hb hz hr
  refine le_trans (le_of_eq ?_) (b.trans_eq (by ring))
  congr 1
  rw [pair_rawSum hf.continuous, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (f := fun (d : ℤ) (t : ℝ) =>
    moment f d * ((Real.cos (d * t) : ℂ) - 1) * ker z t) fun d _ =>
    ((by fun_prop : Continuous fun t : ℝ => moment f d * ((Real.cos (d * t) : ℂ) - 1)).mul
      (ker_continuous z)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show (Real.pi : ℂ) * (moment f d * besselIC d z - moment f d * besselIC 0 z) =
    moment f d * (Real.pi * besselIC d z - Real.pi * besselIC 0 z) by ring, pi_bessel, pi_bessel,
    ← intervalIntegral.integral_sub (ker_cos_int _ _ _ _) (ker_cos_int _ _ _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, Complex.ofReal_one]
  ring

lemma nonperiodic_remainder {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun p : ℕ × ι => pair f (normSum p.1 (w p.2)) -
      ∑ d ∈ Finset.Icc (-(p.1 : ℤ)) p.1, moment f d) (atTop ×ˢ l) (𝓝 0) := by
  obtain ⟨B, hB⟩ := nonperiodic_bound hf
  have t : Tendsto (fun p : ℕ × ι => (w p.2).re) (atTop ×ˢ l) atTop := h.comp tendsto_snd
  have z : Tendsto (fun p : ℕ × ι => (Real.pi : ℂ) * (pair f (rawSum p.1 (w p.2)) -
      (∑ d ∈ Finset.Icc (-(p.1 : ℤ)) p.1, moment f d) * besselIC 0 (w p.2)) /
      besselIC 0 (w p.2)) (atTop ×ˢ l) (𝓝 0) := by
    refine negligible_integral t (A := B) (B := B) ?_
    filter_upwards [t.eventually_gt_atTop 0] with p hp
    exact hB _ _ (fun hw => by simp [hw] at hp) hp.le
  have q := z.div_const (Real.pi : ℂ)
  rw [zero_div] at q
  refine q.congr' ?_
  filter_upwards [tendsto_snd.eventually (ratio_large h 0 0).1] with p hp
  rw [div_right_comm, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    sub_div, mul_div_cancel_right₀ _ hp, pair_normSum_eq_div]

omit h in
/-- Symmetric partial sums converge at the origin even if the periodic extension jumps at π.
Compare first to the positive real kernel, uniformly in the cutoff. -/
lemma symmetric_moment_limit {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun N : ℕ => ∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d) atTop
      (𝓝 (2 * Real.pi * f 0)) := by
  have t : Tendsto (fun r : ℝ => (r : ℂ).re) atTop atTop := tendsto_id
  obtain ⟨g, hg, gl⟩ := nonperiodic_pairing t hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs, u, hu, hsu⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (nonperiodic_remainder t hf) (ε / 2) (half_pos hε))
  obtain ⟨r, hr, hgr, hl⟩ := (hu.and (hg.and (Metric.tendsto_nhds.mp gl (ε / 4) (by positivity)))).exists
  filter_upwards [hs, Metric.tendsto_nhds.mp hgr (ε / 4) (by positivity)] with N hN h1
  have h2 := hsu hN hr
  dsimp only at h2
  rw [dist_zero_right, ← dist_eq_norm, dist_comm] at h2
  exact (dist_triangle _ (pair f (normSum N r)) _).trans_lt
    ((add_lt_add h2 ((dist_triangle _ (g r) _).trans_lt (add_lt_add h1 hl))).trans_eq (by ring))

/-- For Re w → ∞, the nonperiodic C¹ pairing also converges jointly and with volume taken first. -/
theorem nonperiodic_joint {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun p : ℕ × ι => pair f (normSum p.1 (w p.2))) (atTop ×ˢ l) (𝓝 (2 * Real.pi * f 0)) ∧
    IteratedLimit (fun (N : ℕ) i => pair f (normSum N (w i))) atTop l (2 * Real.pi * f 0) := by
  have hm := symmetric_moment_limit hf
  constructor
  · have z := (nonperiodic_remainder h hf).add (hm.comp (tendsto_fst (f := atTop) (g := l)))
    rw [zero_add] at z
    exact z.congr fun p => sub_add_cancel _ _
  · refine ⟨_, Eventually.of_forall fun N => ?_, hm⟩
    have q : Tendsto (fun i => ∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d * mode d (w i)) l
        (𝓝 (∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d * 1)) :=
      tendsto_finsetSum _ fun d _ => (ratio_large h d 0).2.const_mul _
    simp only [mul_one] at q
    exact q.congr fun i => (pair_normSum hf.continuous N (w i)).symm

end Windows

section IndicatorVolume

open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification

/-- Bessel's inequality gives Fourier decay for a bounded, possibly discontinuous window. -/
lemma moment_decay {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Ioc (-Real.pi) Real.pi))) :
    Tendsto (moment g) cofinite (𝓝 0) := by
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have h := (hasSum_sq_fourierCoeffOn hab hg).summable
  have hc : ∀ n : ℤ, moment g (-n) = (2 * Real.pi : ℂ) * fourierCoeffOn hab g n := by
    intro n
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [fourierCoeffOn_eq_integral, Complex.real_smul, ← mul_assoc]
    have e : (2 * Real.pi : ℂ) * ((1 / (Real.pi - -Real.pi) : ℝ) : ℂ) = 1 := by
      push_cast; field_simp; ring
    rw [e, one_mul]
    unfold moment
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [smul_eq_mul]
    rw [fourier_coe_apply, mul_comm]
    congr 2
    push_cast
    field_simp
    ring
  have h2 : Summable fun n : ℤ => ‖moment g (-n)‖ ^ 2 := by
    refine (h.mul_left (‖(2 * Real.pi : ℂ)‖ ^ 2)).congr fun n => ?_
    rw [hc, norm_mul (2 * Real.pi : ℂ) (fourierCoeffOn hab g n), mul_pow]
  have hs : Summable fun n : ℤ => ‖moment g n‖ ^ 2 := (Equiv.neg ℤ).summable_iff.mp h2
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.tendsto_cofinite_zero.sqrt

lemma phase_tail {a : ℝ} (ha : 0 < a) (hp : a ≤ Real.pi) :
    Tendsto (fun N => ∫ t in a..Real.pi, phaseWindowSum t N) atTop (𝓝 0) := by
  let g (t : ℝ) := (phaseExp t - 1)⁻¹
  let G := (Ioc a Real.pi).indicator g
  have hz (t : ℝ) (ht : t ∈ Icc a Real.pi) : phaseExp t - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro he
    obtain ⟨m, hm⟩ := (phaseExp_eq_one_iff _).mp he
    rcases le_or_gt m 0 with h | h
    · have h' : (m : ℝ) ≤ 0 := by exact_mod_cast h
      linarith [ht.1, mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le h']
    · have h' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      linarith [ht.2, le_mul_of_one_le_right Real.two_pi_pos.le h', Real.pi_pos]
  have cp : Continuous phaseExp := Complex.continuous_exp.comp
    (Complex.continuous_ofReal.const_mul Complex.I)
  have cg : ContinuousOn g (Icc a Real.pi) := (cp.sub continuous_const).continuousOn.inv₀ hz
  have hG : MemLp G 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cg
    have mg : Measurable g := (cp.measurable.sub measurable_const).inv
    refine MemLp.of_bound (mg.indicator measurableSet_Ioc).aestronglyMeasurable (max C 0) ?_
    refine Eventually.of_forall fun t => ?_
    unfold G
    by_cases ht : t ∈ Ioc a Real.pi
    · rw [indicator_of_mem ht]
      exact (hC t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
    · rw [indicator_of_notMem ht, norm_zero]
      exact le_max_right _ _
  let F (d : ℤ) (t : ℝ) := Complex.exp (Complex.I * d * t)
  have m (d : ℤ) : moment G d = ∫ t in a..Real.pi, g t * F d t := by
    have sub : Ioc a Real.pi ⊆ Ioc (-Real.pi) Real.pi :=
      Ioc_subset_Ioc (by linarith [Real.pi_pos]) le_rfl
    unfold moment
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), intervalIntegral.integral_of_le hp]
    have eq : (fun t => G t * F d t) = (Ioc a Real.pi).indicator (fun t => g t * F d t) :=
      funext fun _ => (Set.indicator_mul_left _ g (F d)).symm
    change (∫ t in Ioc (-Real.pi) Real.pi, G t * F d t) = _
    rw [eq, setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right sub]
  have t1 : Tendsto (fun N : ℕ => (N : ℤ) + 1) atTop cofinite :=
    (Function.Injective.tendsto_cofinite (by intro i j h; dsimp only at h; omega :
      Function.Injective fun N : ℕ => (N : ℤ) + 1)).mono_left atTop_le_cofinite
  have t2 : Tendsto (fun N : ℕ => -(N : ℤ)) atTop cofinite :=
    (Function.Injective.tendsto_cofinite (by intro i j h; dsimp only at h; omega :
      Function.Injective fun N : ℕ => -(N : ℤ))).mono_left atTop_le_cofinite
  have d := ((moment_decay hG).comp t1).sub ((moment_decay hG).comp t2)
  rw [sub_zero] at d
  refine d.congr fun N => ?_
  have hi (k : ℤ) : IntervalIntegrable (fun t => g t * F k t) volume a Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp]
    exact cg.mul ((by unfold F; fun_prop : Continuous (F k)).continuousOn)
  simp only [Function.comp_apply, m]
  rw [← intervalIntegral.integral_sub (hi _) (hi _)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hp] at ht
  unfold g F
  rw [← mul_sub, ← phaseExp_zpow, ← phaseExp_zpow]
  apply mul_left_cancel₀ (hz t ht)
  rw [← mul_assoc, mul_inv_cancel₀ (hz t ht), one_mul,
    phaseWindowSum_mul_sub_one, mul_sub, mul_one, ← zpow_natCast,
    ← zpow_add₀ (phaseExp_ne_zero t)]
  push_cast
  ring_nf

lemma phase_cont (N : ℕ) : Continuous (fun t => phaseWindowSum t N) := by
  have hc (d : ℤ) : Continuous (fun t : ℝ => Complex.exp (Complex.I * d * t)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.const_mul (Complex.I * d))
  exact continuous_finsetSum (sectorWindow N) fun d _ => hc d

lemma phase_even (t : ℝ) (N : ℕ) : phaseWindowSum (-t) N = phaseWindowSum t N := by
  unfold phaseWindowSum sectorWindow
  rw [sum_symm, sum_symm]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.ofReal_neg, Int.cast_neg, mul_neg,
    neg_mul, neg_neg, neg_zero, add_comm]

lemma phase_positive {a : ℝ} (ha : 0 < a) (hp : a ≤ Real.pi) :
    Tendsto (fun N => ∫ t in (0 : ℝ)..a, phaseWindowSum t N) atTop (𝓝 ↑Real.pi) := by
  have h := (symmetric_moment_limit (f := fun _ => 1) contDiff_const).div_const (2 : ℂ)
  rw [mul_one, mul_div_cancel_left₀ _ (by norm_num)] at h
  have q := h.sub (phase_tail ha hp)
  rw [sub_zero] at q
  refine q.congr fun N => ?_
  have hi (x y : ℝ) : IntervalIntegrable (fun t => phaseWindowSum t N) volume x y :=
    (phase_cont N).intervalIntegrable x y
  have r := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) fun t => phaseWindowSum t N
  simp only [neg_zero, phase_even] at r
  rw [← pair_window (f := fun _ => 1) continuous_const]
  unfold pair
  simp only [one_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) 0) (hi 0 Real.pi), ← r,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a Real.pi)]
  ring

lemma phase_primitive {u : ℝ} (hu : u ∈ Icc (-Real.pi) Real.pi) :
    Tendsto (fun N => ∫ t in (0 : ℝ)..u, phaseWindowSum t N) atTop (𝓝 (windowPrimitive u)) := by
  rcases lt_trichotomy u 0 with hn | rfl | hp
  · rw [windowPrimitive, ite_eq_left hn]
    refine (phase_positive (neg_pos.mpr hn) (neg_le.mpr hu.1)).neg.congr fun N => ?_
    have r := intervalIntegral.integral_comp_neg (a := 0) (b := -u) fun t => phaseWindowSum t N
    simp only [neg_zero, neg_neg, phase_even] at r
    rw [r, ← intervalIntegral.integral_symm]
  · simp [windowPrimitive]
  · rw [windowPrimitive, ite_eq_right hp.not_gt, ite_eq_right hp.ne']
    exact phase_positive hp hu.2

/-- Taking the volume limit at fixed cutoff first gives the same interval weights. -/
theorem indicator_volume_first {ι : Type*} {l : Filter ι} {w : ι → ℂ}
    (h : Tendsto (fun i => (w i).re) l atTop)
    {a b : ℝ} (ha : -Real.pi ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IteratedLimit (fun (N : ℕ) i => ∫ t in a..b, normSum N (w i) t) atTop l
      (windowPrimitive b - windowPrimitive a) := by
  refine ⟨fun N => ∫ t in a..b, phaseWindowSum t N, Eventually.of_forall fun N => ?_, ?_⟩
  · let F (d : ℤ) (t : ℝ) := Complex.exp (Complex.I * d * t)
    have hc (d : ℤ) : Continuous (F d) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.const_mul (Complex.I * d))
    have q : Tendsto (fun i => ∑ d ∈ sectorWindow N, (∫ t in a..b, F d t) * mode d (w i)) l
        (𝓝 (∑ d ∈ sectorWindow N, (∫ t in a..b, F d t) * 1)) :=
      tendsto_finsetSum _ fun d _ => (ratio_large h d 0).2.const_mul _
    simp only [mul_one] at q
    have e : (∫ t in a..b, phaseWindowSum t N) = ∑ d ∈ sectorWindow N, ∫ t in a..b, F d t :=
      intervalIntegral.integral_finsetSum fun d _ => (hc d).intervalIntegrable _ _
    dsimp only
    rw [e]
    refine q.congr fun i => ?_
    unfold normSum rawSum
    rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (f := fun d t =>
      F d t * besselIC d (w i)) fun d _ => ((hc d).mul_const _).intervalIntegrable _ _,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [intervalIntegral.integral_mul_const, mode, mul_div_assoc]
  · refine ((phase_primitive (u := b) ⟨ha.trans hab, hb⟩).sub
      (phase_primitive (u := a) ⟨ha, hab.trans hb⟩)).congr fun N => ?_
    have hi (x y : ℝ) : IntervalIntegrable (fun t => phaseWindowSum t N) volume x y :=
      (phase_cont N).intervalIntegrable x y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b), add_sub_cancel_left]

end IndicatorVolume

/-! ### The jump of a window as a difference of decaying sine moments -/

section Jump

def jumpWeight (c t : ℝ) : ℝ := Real.sin t / (4 * (c + Real.cos t))

def jumpCoeff (c u v : ℝ) (d : ℤ) : ℝ :=
  ∫ t in u..v, jumpWeight c t * Real.sin (d * t)

lemma continuous_jump {c u v : ℝ} (hz : ∀ t ∈ uIcc u v, c + Real.cos t ≠ 0) :
    ContinuousOn (jumpWeight c) (uIcc u v) :=
  Real.continuous_sin.continuousOn.div (by fun_prop)
    (fun t ht => mul_ne_zero (by norm_num) (hz t ht))

lemma jump_decay {c u v : ℝ} (hz : ∀ t ∈ uIcc u v, c + Real.cos t ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℤ, |(d : ℝ) * jumpCoeff c u v d| ≤ B := by
  let g := jumpWeight c
  let g' (t : ℝ) := (Real.cos t * (4 * (c + Real.cos t)) -
      Real.sin t * (4 * -Real.sin t)) / (4 * (c + Real.cos t)) ^ 2
  have hd (t : ℝ) (ht : t ∈ uIcc u v) : HasDerivAt g (g' t) t :=
    (Real.hasDerivAt_sin t).div (((Real.hasDerivAt_cos t).const_add c).const_mul 4)
      (mul_ne_zero (by norm_num) (hz t ht))
  have hg : ContinuousOn g' (uIcc u v) := by
    have top : Continuous (fun t : ℝ => Real.cos t * (4 * (c + Real.cos t)) -
        Real.sin t * (4 * -Real.sin t)) := by fun_prop
    have bot : Continuous (fun t : ℝ => (4 * (c + Real.cos t)) ^ 2) := by fun_prop
    exact top.continuousOn.div bot.continuousOn fun t ht =>
      pow_ne_zero _ (mul_ne_zero (by norm_num) (hz t ht))
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg
  refine ⟨|g v| + |g u| + |M| * |v - u|, by positivity, fun d => ?_⟩
  have derivCos (t : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (d * t))
      (-(d : ℝ) * Real.sin (d * t)) t := by
    have hc : HasDerivAt (fun s : ℝ => (d : ℝ) * s) d t := by
      simpa using (hasDerivAt_id t).const_mul (d : ℝ)
    convert hc.cos using 1
    ring
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd
    (fun t _ => derivCos t) hg.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) _ _)
  have e : -(d : ℝ) * jumpCoeff c u v d =
      g v * Real.cos (d * v) - g u * Real.cos (d * u) - ∫ t in u..v, g' t * Real.cos (d * t) := by
    rw [← parts, jumpCoeff, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold g
    ring
  have cs (a t : ℝ) : ‖a * Real.cos (d * t)‖ ≤ ‖a‖ := by
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  rw [← abs_neg, ← neg_mul, e, ← Real.norm_eq_abs, ← Real.norm_eq_abs (g v), ← Real.norm_eq_abs (g u)]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (cs _ _) (cs _ _))) ?_)
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  exact (cs _ _).trans ((hM t (uIoc_subset_uIcc ht)).trans (le_abs_self M))

lemma jump_diff {c u v : ℝ} (hz : ∀ t ∈ uIcc u v, c + Real.cos t ≠ 0) (d : ℤ) :
    jumpCoeff c u v (d + 1) - jumpCoeff c u v (d - 1) =
      ∫ t in u..v, (2 * jumpWeight c t * Real.sin t) * Real.cos (d * t) := by
  have hi (j : ℤ) : IntervalIntegrable (fun t : ℝ => jumpWeight c t * Real.sin (j * t))
      volume u v := ((continuous_jump hz).mul (by fun_prop)).intervalIntegrable
  rw [jumpCoeff, jumpCoeff, ← intervalIntegral.integral_sub (hi _) (hi _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  push_cast
  rw [add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]
  ring

lemma jump_coeff_eq {a : ℝ} (hl : ∀ t ∈ uIcc 0 a, 1 + Real.cos t ≠ 0)
    (hr : ∀ t ∈ uIcc a Real.pi, -1 + Real.cos t ≠ 0) (d : ℤ) :
    (∫ t in (0 : ℝ)..a, Real.cos (d * t)) =
      (∫ t in (0 : ℝ)..Real.pi, (1 + Real.cos t) / 2 * Real.cos (d * t)) +
      ((jumpCoeff 1 0 a (d+1) + jumpCoeff (-1) a Real.pi (d+1)) -
       (jumpCoeff 1 0 a (d-1) + jumpCoeff (-1) a Real.pi (d-1))) := by
  have hs : Continuous (fun t : ℝ => (1 + Real.cos t) / 2 * Real.cos (d * t)) := by fun_prop
  have hi {c u v : ℝ} (hz : ∀ t ∈ uIcc u v, c + Real.cos t ≠ 0) :
      IntervalIntegrable (fun t => (2 * jumpWeight c t * Real.sin t) * Real.cos (d * t))
        volume u v :=
    (((continuousOn_const.mul (continuous_jump hz)).mul Real.continuous_sin.continuousOn).mul
      (by fun_prop)).intervalIntegrable
  rw [add_sub_add_comm, jump_diff hl, jump_diff hr, ← intervalIntegral.integral_add_adjacent_intervals
    (hs.intervalIntegrable 0 a) (hs.intervalIntegrable a Real.pi), add_add_add_comm,
    ← intervalIntegral.integral_add (hs.intervalIntegrable 0 a) (hi hl),
    ← intervalIntegral.integral_add (hs.intervalIntegrable a Real.pi) (hi hr)]
  have right : (∫ t in a..Real.pi, ((1 + Real.cos t) / 2 * Real.cos (d * t) +
      (2 * jumpWeight (-1) t * Real.sin t) * Real.cos (d * t))) = 0 := by
    trans ∫ _ in a..Real.pi, (0 : ℝ)
    · refine intervalIntegral.integral_congr fun t ht => ?_
      have h := hr t ht
      unfold jumpWeight
      field_simp
      linear_combination 4 * Real.cos (d*t) * Real.sin_sq_add_cos_sq t
    · simp
  rw [right, add_zero]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have h := hl t ht
  unfold jumpWeight
  field_simp
  linear_combination -4 * Real.cos (d*t) * Real.sin_sq_add_cos_sq t

lemma jump_reference (d : ℤ) :
    (∫ t in (0 : ℝ)..Real.pi, (1 + Real.cos t) / 2 * Real.cos (d * t)) =
      (if d = 0 then Real.pi / 2 else 0) +
      (if d = -1 then Real.pi / 4 else 0) +
      (if d = 1 then Real.pi / 4 else 0) := by
  have mass (k : ℤ) : (∫ t in (0 : ℝ)..Real.pi, Real.cos (k * t)) =
      if k = 0 then Real.pi else 0 := by
    by_cases h : k = 0
    · simp [h]
    · rw [ite_eq_right h, intervalIntegral.integral_comp_mul_left _ (Int.cast_ne_zero.mpr h),
        integral_cos, Real.sin_int_mul_pi]
      simp
  have hc (k : ℤ) (m : ℝ) : Continuous (fun t : ℝ => Real.cos (k * t) / m) := by fun_prop
  have h (t : ℝ) : (1 + Real.cos t) / 2 * Real.cos (d * t) =
      Real.cos (d * t) / 2 + Real.cos (((d + 1 : ℤ) : ℝ) * t) / 4 +
      Real.cos (((d - 1 : ℤ) : ℝ) * t) / 4 := by
    push_cast
    rw [add_mul (d : ℝ), sub_mul (d : ℝ), one_mul, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (((hc d 2).fun_add (hc (d + 1) 4)).intervalIntegrable _ _)
      ((hc (d - 1) 4).intervalIntegrable _ _),
    intervalIntegral.integral_add ((hc d 2).intervalIntegrable _ _) ((hc (d + 1) 4).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_div, mass, show d + 1 = 0 ↔ d = -1 by omega,
    sub_eq_zero, ite_div, zero_div]

lemma jump_cosine_sum (N : ℕ) (w : ℂ) (t : ℝ) :
    normSum N w t = ∑ d ∈ Finset.Icc (-(N : ℤ)) N, (Real.cos (d * t) : ℂ) * mode d w := by
  have e (k : ℤ) : Complex.exp (Complex.I * k * t) * mode k w +
      Complex.exp (Complex.I * (-k : ℤ) * t) * mode (-k) w =
      (Real.cos (k * t) : ℂ) * mode k w + (Real.cos (((-k : ℤ) : ℝ) * t) : ℂ) * mode (-k) w := by
    have d : mode (-k) w = mode k w := by rw [mode, mode, besselIC_neg_order]
    have h₁ : Complex.I * k * t = ((k * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h₂ : Complex.I * (-k : ℤ) * t = ((-((k : ℝ) * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [d, h₁, h₂, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
    simp only [Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have eq : normSum N w t =
      ∑ d ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (Complex.I * d * t) * mode d w := by
    unfold normSum rawSum mode
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => mul_div_assoc _ _ _
  rw [eq, sum_symm, sum_symm]
  simp only [e, Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero, Real.cos_zero, Complex.ofReal_one]

lemma jump_sum (N : ℕ) (w : ℂ) (a : ℝ) :
    (∫ t in (0 : ℝ)..a, normSum N w t) =
      ∑ d ∈ Finset.Icc (-(N : ℤ)) N, ((∫ t in (0 : ℝ)..a, Real.cos (d * t) : ℝ) : ℂ) * mode d w := by
  simp_rw [jump_cosine_sum]
  have hc (d : ℤ) : Continuous (fun t : ℝ => (Real.cos (d * t) : ℂ) * mode d w) :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_id.const_mul (d : ℝ)))).mul_const _
  rw [intervalIntegral.integral_finsetSum fun d _ => (hc d).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]

/-- A fixed interior endpoint produces an exact first difference. The constant in the
coefficient bound depends on the endpoint only, independently of cutoff and argument. -/
theorem window_jump {a : ℝ} (ha : 0 < a) (hp : a < Real.pi) :
    ∃ (b : ℤ → ℂ) (C : ℝ), 0 ≤ C ∧ (∀ d : ℤ, ‖(d : ℂ) * b d‖ ≤ C) ∧
      ∀ (N : ℕ) (w : ℂ), 1 ≤ N →
      (∫ t in (0 : ℝ)..a, normSum N w t) = (Real.pi : ℂ) / 2 * (mode 0 w + mode 1 w) +
        ∑ d ∈ Finset.Icc (-(N : ℤ)) N, (b (d+1) - b (d-1)) * mode d w := by
  have hl (t : ℝ) (ht : t ∈ uIcc 0 a) : 1 + Real.cos t ≠ 0 := by
    rw [uIcc_of_le ha.le] at ht
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi ht.1 le_rfl (ht.2.trans_lt hp)
    rw [Real.cos_pi] at hc
    linarith
  have hr (t : ℝ) (ht : t ∈ uIcc a Real.pi) : -1 + Real.cos t ≠ 0 := by
    rw [uIcc_of_le hp.le] at ht
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2 (ha.trans_le ht.1)
    rw [Real.cos_zero] at hc
    linarith
  obtain ⟨B, hB, hL⟩ := jump_decay hl
  obtain ⟨D, hD, hR⟩ := jump_decay hr
  let b (d : ℤ) := ((jumpCoeff 1 0 a d + jumpCoeff (-1) a Real.pi d : ℝ) : ℂ)
  refine ⟨b, B + D, add_nonneg hB hD, fun d => ?_, fun N w hN => ?_⟩
  · have eq : (d : ℂ) * b d =
        (((d : ℝ) * (jumpCoeff 1 0 a d + jumpCoeff (-1) a Real.pi d) : ℝ) : ℂ) := by
      unfold b
      push_cast
      rfl
    rw [eq, Complex.norm_real, Real.norm_eq_abs, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hL d) (hR d))
  · rw [jump_sum]
    have eq (d : ℤ) : ((∫ t in (0 : ℝ)..a, Real.cos (d * t) : ℝ) : ℂ) =
        (if d = 0 then (Real.pi : ℂ) / 2 else 0) +
        (if d = -1 then (Real.pi : ℂ) / 4 else 0) +
        (if d = 1 then (Real.pi : ℂ) / 4 else 0) +
        (b (d+1) - b (d-1)) := by
      rw [jump_coeff_eq hl hr, jump_reference]
      unfold b
      split_ifs <;> push_cast <;> rfl
    simp only [eq, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq']
    have mem (d : ℤ) (hd : -1 ≤ d) (hd' : d ≤ 1) :
        d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := Finset.mem_Icc.mpr (by omega)
    rw [ite_eq_left (mem 0 (by norm_num) (by norm_num)), ite_eq_left (mem (-1) le_rfl (by norm_num)),
      ite_eq_left (mem 1 (by norm_num) le_rfl),
      show mode (-1) w = mode 1 w by rw [mode, mode, besselIC_neg_order]]
    ring

end Jump

/-! ### A cutoff-independent estimate for absolute mode sums -/

section
attribute [local irreducible] besselIC

def envelopeMass (a : ℝ) : ℝ :=
  ∫ t in (-Real.pi)..Real.pi, Real.exp (-(a * (2 * (1 - Real.cos t))))

lemma envelopeMass_zero : Tendsto envelopeMass atTop (𝓝 0) := by
  have ht : Tendsto envelopeMass atTop (𝓝 (∫ _t in (-Real.pi)..Real.pi, (0 : ℝ))) := by
    unfold envelopeMass
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 1) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
      exact Eventually.of_forall fun t _ => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg ha (mul_nonneg two_pos.le (sub_nonneg.mpr (Real.cos_le_one _))))
    · filter_upwards [volume.ae_ne (0 : ℝ)] with t ht ht'
      have hpi := Real.pi_pos
      rw [uIoc_of_le (by linarith : -Real.pi ≤ Real.pi)] at ht'
      have hcos : Real.cos t < 1 := (Real.cos_le_one t).lt_of_ne fun e => ht
        ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [ht'.1] : -(2 * Real.pi) < t)
          (by linarith [ht'.2])).mp e)
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const (mul_pos two_pos (sub_pos.mpr hcos)))
  simpa using ht

lemma scaled_sum_square (w : ℂ) (F : Finset ℤ) :
    ∑ d ∈ F, ‖scaled d w‖ ^ 2 ≤ ‖w‖ * envelopeMass w.re := by
  have h : Tendsto (fun N : ℕ => ∫ t in (-Real.pi)..Real.pi,
      ‖rawSum N w t‖ ^ 2 * Real.exp (-(2 * w.re))) atTop (𝓝 (envelopeMass w.re)) := by
    unfold envelopeMass
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (∑' d : ℤ, ‖besselIC d w‖) ^ 2 * Real.exp (-(2 * w.re))) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun N => Continuous.aestronglyMeasurable ?_
      unfold rawSum
      fun_prop
    · exact Eventually.of_forall fun N => Eventually.of_forall fun t _ => by
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        exact norm_rawSum_le N w t
    · refine Eventually.of_forall fun t _ => ?_
      have ht := ((rawSum_tendsto w t).norm.pow 2).mul_const (Real.exp (-(2 * w.re)))
      have eq : ‖Complex.exp (w * Real.cos t)‖ ^ 2 * Real.exp (-(2 * w.re)) =
          Real.exp (-(w.re * (2 * (1 - Real.cos t)))) := by
        change ‖T001_130.ker w t‖ ^ 2 * _ = _
        rw [norm_ker, sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [eq] at ht
      exact ht
  have s : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun a b h => Finset.Icc_subset_Icc (by omega) (by omega)) fun d => ⟨d.natAbs, by
        simp only [Finset.mem_Icc]; omega⟩
  refine ge_of_tendsto (h.const_mul ‖w‖) ?_
  filter_upwards [s.eventually_ge_atTop F] with N hN
  refine (Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [intervalIntegral.integral_mul_const]
  have e : (∫ t in (-Real.pi)..Real.pi, ‖rawSum N w t‖ ^ 2) =
      2 * Real.pi * ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖besselIC d w‖ ^ 2 := by
    rw [← norm_sq_int _ (fun d => besselIC d w)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold rawSum
    simp only [mul_comm (besselIC _ w)]
  rw [e, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => le_of_eq ?_
  rw [norm_scaled, mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (norm_nonneg _), sq (Real.exp _), ← Real.exp_add,
    show -w.re + -w.re = -(2 * w.re) by ring]
  ring

lemma scaled_weight (d : ℤ) {w : ℂ} (hw : w ≠ 0) :
    (d : ℝ) ^ 2 / ‖w‖ ^ 2 * ‖scaled d w‖ ^ 2 ≤
      ‖scaled (d-1) w‖ ^ 2 + ‖scaled (d+1) w‖ ^ 2 := by
  have e : 2 * d * w⁻¹ * scaled d w = scaled (d-1) w - scaled (d+1) w := by
    rw [scaled_step d hw, sub_sub_cancel]
  have p := norm_sub_le (scaled (d-1) w) (scaled (d+1) w)
  rw [← e, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_intCast,
    norm_inv] at p
  have q := pow_le_pow_left₀ (by positivity) p 2
  rw [mul_pow, mul_pow, inv_pow, mul_pow, sq_abs] at q
  rw [div_eq_mul_inv]
  nlinarith [sq_nonneg (‖scaled (d-1) w‖ - ‖scaled (d+1) w‖),
    sq_nonneg ‖scaled (d-1) w‖, sq_nonneg ‖scaled (d+1) w‖]

lemma absolute_scaled_bound {w : ℂ} (hw : w ≠ 0) (F : Finset ℤ)
    (ht : (∑ d ∈ F, (1 + (d : ℝ)^2 / ‖w‖^2)⁻¹) ≤ 10 * ‖w‖) :
    ((∑ d ∈ F, ‖scaled d w‖) / ‖w‖)^2 ≤ 30 * envelopeMass w.re := by
  let v : ℤ → ℝ := fun d => 1 + (d : ℝ)^2 / ‖w‖^2
  have hv (d : ℤ) : 0 < v d := by unfold v; positivity
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F (r := fun d => ‖scaled d w‖)
    (f := fun d => (v d)⁻¹) (g := fun d => v d * ‖scaled d w‖^2)
    (fun d _ => (inv_pos.mpr (hv d)).le) (fun d _ => mul_nonneg (hv d).le (sq_nonneg _))
    (fun d _ => (inv_mul_cancel_left₀ (hv d).ne' _).symm.le)
  have he : (∑ d ∈ F, v d * ‖scaled d w‖^2) ≤ 3 * (‖w‖ * envelopeMass w.re) := by
    have hm := scaled_sum_square w (F.image fun d => d - 1)
    have hp := scaled_sum_square w (F.image fun d => d + 1)
    rw [Finset.sum_image (fun a _ b _ h => by omega)] at hm hp
    calc _ ≤ ∑ d ∈ F, (‖scaled d w‖^2 +
            (‖scaled (d-1) w‖ ^ 2 + ‖scaled (d+1) w‖ ^ 2)) := by
          refine Finset.sum_le_sum fun d _ => ?_
          unfold v
          rw [add_mul, one_mul]
          exact add_le_add le_rfl (scaled_weight d hw)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        linarith [scaled_sum_square w F]
  rw [div_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hw) 2)]
  refine h.trans ((mul_le_mul ht he (Finset.sum_nonneg fun d _ =>
    mul_nonneg (hv d).le (sq_nonneg _)) (by positivity)).trans (le_of_eq ?_))
  ring

/-- The sum of absolute mode weights is sublinear in |w| uniformly in the cutoff,
for Re w → ∞, even when the argument approaches the imaginary axis in angle. -/
lemma mode_mass {ι : Type*} {l : Filter ι} {w : ι → ℂ}
    (h : Tendsto (fun i => (w i).re) l atTop) (n : ι → ℕ)
    (hw : ∀ (x : ℝ), 1 ≤ x → ∀ N : ℕ, (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (1 + (d : ℝ)^2 / x^2)⁻¹) ≤ 10*x) :
    Tendsto (fun i => (∑ d ∈ Finset.Icc (-(n i : ℤ)) (n i : ℤ), ‖mode d (w i)‖) / ‖w i‖)
      l (𝓝 0) := by
  have hn : Tendsto (fun i => ‖w i‖) l atTop :=
    tendsto_atTop_mono (fun i => (le_abs_self _).trans (Complex.abs_re_le_norm (w i))) h
  have t : Tendsto (fun i => (∑ d ∈ Finset.Icc (-(n i : ℤ)) (n i : ℤ),
      ‖scaled d (w i)‖) / ‖w i‖) l (𝓝 0) := by
    have r := ((envelopeMass_zero.comp h).const_mul 30).sqrt
    rw [mul_zero, Real.sqrt_zero] at r
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ r
    filter_upwards [hn.eventually_ge_atTop 1] with i hi
    have wi := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hi)
    exact Real.le_sqrt_of_sq_le (absolute_scaled_bound wi _ (hw _ hi _))
  have s : Tendsto (fun i => ‖scaled 0 (w i)‖) l (𝓝 1) := by
    simpa using (scaled_large h 0).norm
  have u := t.div s one_ne_zero
  rw [zero_div] at u
  refine u.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  rw [Pi.div_apply, div_right_comm, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mode, ratio_scaled (norm_pos_iff.mp hi), norm_div]

end

/-! ### Uniform control of partial sums for an interval with a jump -/

lemma weight_sum (x : ℝ) (hx : 1 ≤ x) (N : ℕ) :
    (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + (d : ℝ)^2 / x^2)⁻¹) ≤ 10*x := by
  have xp : 0 < x := by linarith
  suffices h : (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + (d : ℝ)^2 / x^2)⁻¹) ≤
      1 + 4*x - 4*x^2 / (x + N) by linarith [div_nonneg (sq_nonneg (2*x)) (by positivity : 0 ≤ x + N),
        show 0 ≤ 4*x^2 / (x + N) by positivity]
  induction N with
  | zero =>
    simp only [Nat.cast_zero, Int.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
      zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, inv_one]
    field_simp
    linarith
  | succ N ih =>
    have s : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [s, Finset.sum_insert, Finset.sum_insert, Int.cast_neg, neg_sq]
    · push_cast
      have h : 2 * (1 + ((N : ℝ) + 1)^2 / x^2)⁻¹ ≤
          4 * x^2 / (x + N) - 4 * x^2 / (x + (N + 1)) := by
        field_simp
        nlinarith [sq_nonneg (x - (N+1))]
      linarith
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

lemma boundary_sum (b a : ℤ → ℂ) (N : ℕ) :
    ∑ d ∈ Finset.Icc (-(N : ℤ)) N, (b (d+1) - b (d-1)) * a d =
    (∑ d ∈ Finset.Icc (-(N : ℤ)) N, b d * (a (d-1) - a (d+1))) +
      (b (N+1) * a N + b N * a (N+1)) -
      (b (-(N : ℤ)) * a (-(N : ℤ)-1) + b (-(N : ℤ)-1) * a (-(N : ℤ))) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    have s : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : -((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) N := by simp only [Finset.mem_Icc]; omega
    have hp : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [s]
    simp only [Finset.sum_insert hp, Finset.sum_insert hn, ih]
    simp only [Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right, show -((N : ℤ)+1) = -(N : ℤ)-1 by ring, sub_add_cancel]
    ring

lemma jump_bound {b : ℤ → ℂ} {C : ℝ} (h : ∀ d : ℤ, ‖(d : ℂ) * b d‖ ≤ C)
    (N : ℕ) (w : ℂ) (hw : w ≠ 0) :
    ‖∑ d ∈ Finset.Icc (-(N : ℤ)) N, b d * (mode (d-1) w - mode (d+1) w)‖ ≤
      2 * C * ((∑ d ∈ Finset.Icc (-(N : ℤ)) N, ‖mode d w‖) / ‖w‖) := by
  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  have e : b d * (mode (d-1) w - mode (d+1) w) =
      2 * ((d : ℂ) * b d) * mode d w / w := by
    rw [eq_div_iff hw]
    unfold mode
    rw [← sub_div, ← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc]
    congr 1
    linear_combination b d * besselIC_recurrence d w
  rw [e, norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
  gcongr
  exact h d
/-! ### The boundary mode of a moving Fourier cutoff -/

/-- Propagating the recurrence from the first two modes is useful below the scale √‖z‖. -/
lemma edge_growth {z : ℂ} (hz : z ≠ 0) (h0 : besselIC 0 z ≠ 0)
    (h1 : ‖mode 1 z‖ ≤ 2) (n : ℕ) :
    ‖mode (n : ℤ) z‖ ≤ 2 * Real.exp ((n : ℝ)^2 / ‖z‖) := by
  have hp := norm_pos_iff.mpr hz
  induction n using Nat.twoStepInduction with
  | zero => norm_num [mode, div_self h0]
  | one =>
    rw [Nat.cast_one]
    exact h1.trans (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr (by positivity)))
  | more n hprev hnext =>
    have e := scaled_step ((n+1 : ℕ) : ℤ) hz
    rw [show ((n+1 : ℕ) : ℤ) + 1 = ((n+2 : ℕ) : ℤ) by omega,
      show ((n+1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega] at e
    have hm : mode ((n+2 : ℕ) : ℤ) z = mode (n : ℤ) z -
        2 * ((n+1 : ℕ) : ℂ) * z⁻¹ * mode ((n+1 : ℕ) : ℤ) z := by
      unfold mode
      rw [ratio_scaled hz, ratio_scaled hz, ratio_scaled hz, e, sub_div, mul_div_assoc]
      push_cast
      rfl
    have hn : ‖mode (n : ℤ) z‖ ≤ 2 * Real.exp (((n+1 : ℕ) : ℝ)^2 / ‖z‖) := by
      refine hprev.trans ?_
      gcongr
      omega
    rw [hm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, norm_inv,
      ← div_eq_mul_inv]
    calc
      _ ≤ 2 * Real.exp (((n+1 : ℕ) : ℝ)^2 / ‖z‖) +
          2 * ((n+1 : ℕ) : ℝ) / ‖z‖ * (2 * Real.exp (((n+1 : ℕ) : ℝ)^2 / ‖z‖)) := by gcongr
      _ = 2 * Real.exp (((n+1 : ℕ) : ℝ)^2 / ‖z‖) *
          (2 * ((n+1 : ℕ) : ℝ) / ‖z‖ + 1) := by ring
      _ ≤ 2 * Real.exp (((n+1 : ℕ) : ℝ)^2 / ‖z‖) *
          Real.exp (2 * ((n+1 : ℕ) : ℝ) / ‖z‖) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_add, ← add_div]
        gcongr
        push_cast
        nlinarith

lemma edge_modeBound {ι : Type*} {l : Filter ι} {w : ι → ℂ}
    (h : Tendsto (fun i => (w i).re) l atTop) :
    Tendsto (fun i => modeBound (w i) / √‖w i‖) l (𝓝 0) := by
  have hr := (scaled_large (w := fun i => ((w i).re : ℂ)) (by simpa only [Complex.ofReal_re] using h)
    0).norm
  have hw := (scaled_large h 0).norm
  have t := (hr.div hw (by simp)).div_atTop (Real.tendsto_sqrt_atTop.comp h)
  refine t.congr' ?_
  filter_upwards [h.eventually_gt_atTop 0, hw.eventually_ne (by simp : ‖(1 : ℂ)‖ ≠ 0)]
    with i hi hne
  have hp : 0 < ‖w i‖ := hi.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm (w i)))
  have hc : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [Function.comp_apply, Pi.div_apply, Nat.cast_zero] at hne ⊢
  rw [norm_scaled] at hne
  rw [norm_scaled (w := w i), norm_scaled, Complex.norm_real, Real.norm_of_nonneg hi.le,
    Complex.ofReal_re, modeBound]
  have hI : ‖besselIC 0 (w i)‖ ≠ 0 := fun h => hne (by rw [h]; ring)
  have he := (Real.exp_pos (-(w i).re)).ne'
  have hs := (Real.sqrt_pos.mpr hi).ne'
  have ht := (Real.sqrt_pos.mpr hp).ne'
  field_simp

/-- As Re w and the cutoff both tend to infinity, the normalized boundary coefficient divided by its index
vanishes, with no restriction on the relative growth of cutoff and argument. -/
lemma edge_vanish {ι : Type*} {l : Filter ι} {w : ι → ℂ} {n : ι → ℕ}
    (h : Tendsto (fun i => (w i).re) l atTop) (hn : Tendsto n l atTop) :
    Tendsto (fun i => ‖mode (n i : ℤ) (w i)‖ / (n i : ℝ)) l (𝓝 0) := by
  have t : Tendsto (fun i => 2 * Real.exp 1 / (n i : ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have u := t.add (edge_modeBound h)
  rw [add_zero] at u
  obtain ⟨hne,hr⟩ := ratio_large h 1 0
  have ht : ∀ᶠ i in l, ‖mode 1 (w i)‖ ≤ 2 :=
    hr.norm.eventually_le_const (by norm_num : ‖(1 : ℂ)‖ < 2)
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ u
  filter_upwards [h.eventually_gt_atTop 0, hne, ht] with i hi h0 h1
  have hp : 0 < ‖w i‖ := hi.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm (w i)))
  rcases le_total ((n i : ℝ)^2) ‖w i‖ with hsmall | hlarge
  · have hb : 0 ≤ modeBound (w i) := by unfold modeBound; positivity
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have h2 := edge_growth (norm_pos_iff.mp hp) h0 h1 (n i)
    refine div_le_div_of_nonneg_right (h2.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((div_le_one hp).mpr hsmall))
      (by norm_num)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have he : √‖w i‖ ≤ (n i : ℝ) := (Real.sqrt_le_left (by positivity)).mpr hlarge
    have hm := norm_mode_le (n i : ℤ) (w i)
    have hb := (norm_nonneg _).trans hm
    gcongr

lemma edge_product {ι : Type*} {l : Filter ι} {w : ι → ℂ} {n m : ι → ℕ}
    (h : Tendsto (fun i => (w i).re) l atTop) (hn : Tendsto n l atTop)
    (hm : ∀ᶠ i in l, 0 < m i ∧ n i ≤ 2 * m i)
    {b : ℤ → ℂ} {C : ℝ} (_hc : 0 ≤ C) (hb : ∀ d : ℤ, ‖(d : ℂ) * b d‖ ≤ C) :
    Tendsto (fun i => b (m i) * mode (n i) (w i)) l (𝓝 0) := by
  have t := (edge_vanish h hn).const_mul (2*C)
  rw [mul_zero] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards [hm, hn.eventually_gt_atTop 0] with i hi hp
  have hb' := hb (m i)
  rw [norm_mul, Int.cast_natCast, Complex.norm_natCast] at hb'
  have pm : 0 < (m i : ℝ) := by exact_mod_cast hi.1
  have pn : 0 < (n i : ℝ) := by exact_mod_cast hp
  have e : (n i : ℝ) ≤ 2 * (m i : ℝ) := by exact_mod_cast hi.2
  rw [norm_mul, ← mul_div_assoc, le_div_iff₀ pn, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [mul_le_mul_of_nonneg_left e (norm_nonneg (b (m i)))]) (norm_nonneg _)

lemma jump_tendsto {ι : Type*} {l : Filter ι} {w : ι → ℂ} {n : ι → ℕ}
    (h : Tendsto (fun i => (w i).re) l atTop) (hn : Tendsto n l atTop)
    (mass : Tendsto (fun i => (∑ d ∈ Finset.Icc (-(n i : ℤ)) (n i : ℤ), ‖mode d (w i)‖) /
      ‖w i‖) l (𝓝 0))
    {b : ℤ → ℂ} {C : ℝ} (hc : 0 ≤ C) (hb : ∀ d : ℤ, ‖(d : ℂ) * b d‖ ≤ C) :
    Tendsto (fun i => ∑ d ∈ Finset.Icc (-(n i : ℤ)) (n i : ℤ),
      (b (d+1) - b (d-1)) * mode d (w i)) l (𝓝 0) := by
  have t := mass.const_mul (2*C)
  rw [mul_zero] at t
  have mid : Tendsto (fun i => ∑ d ∈ Finset.Icc (-(n i : ℤ)) (n i : ℤ),
      b d * (mode (d-1) (w i) - mode (d+1) (w i))) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ t
    filter_upwards [h.eventually_gt_atTop 0] with i hi
    exact jump_bound hb _ _ (by intro he; simp [he] at hi)
  have bd (c : ℤ → ℂ) (hbc : ∀ d : ℤ, ‖(d : ℂ) * c d‖ ≤ C) :
      Tendsto (fun i => c (n i + 1) * mode (n i) (w i) +
        c (n i) * mode (n i + 1) (w i)) l (𝓝 0) := by
    have ns : Tendsto (fun i => n i + 1) l atTop := tendsto_atTop_mono (fun _ => Nat.le_succ _) hn
    have x := edge_product (m := fun i => n i + 1) h hn (Eventually.of_forall fun _ => by omega) hc hbc
    have y := edge_product (m := n) h ns (by filter_upwards [hn.eventually_gt_atTop 0] with i hi; omega) hc hbc
    simpa using x.add y
  have bn := bd (fun d => b (-d)) fun d => by simpa [norm_mul] using hb (-d)
  have r := (mid.add (bd b hb)).sub bn
  rw [add_zero, sub_zero] at r
  refine r.congr fun i => ?_
  rw [boundary_sum b (fun d => mode d (w i))]
  simp only [show -(n i : ℤ) - 1 = -((n i : ℤ)+1) by ring, mode, besselIC_neg_order]
  ring

lemma norm_even (N : ℕ) (w : ℂ) (t : ℝ) : normSum N w (-t) = normSum N w t := by
  simp only [jump_cosine_sum, mul_neg, Real.cos_neg]

lemma norm_int (N : ℕ) (w : ℂ) (a b : ℝ) :
    IntervalIntegrable (normSum N w) volume a b := by
  have hc : Continuous (normSum N w) := by
    change Continuous (fun t => normSum N w t)
    simp_rw [jump_cosine_sum]
    exact continuous_finsetSum _ fun d _ => (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_id.const_mul (d : ℝ)))).mul_const _
  exact hc.intervalIntegrable _ _

section Moving
variable {ι : Type*} {l : Filter ι} {w : ι → ℂ} (h : Tendsto (fun i => (w i).re) l atTop)
include h

lemma positive_joint {a : ℝ} (ha : 0 < a) (hp : a ≤ Real.pi) :
    Tendsto (fun p : ℕ × ι => ∫ t in (0 : ℝ)..a, normSum p.1 (w p.2) t)
      (atTop ×ˢ l) (𝓝 (Real.pi : ℂ)) := by
  rcases hp.eq_or_lt with rfl | hp
  · have t := (pairing_joint h (f := fun _ => 1) contDiff_const (fun _ => rfl)).div_const (2 : ℂ)
    rw [mul_one, mul_div_cancel_left₀ _ (by norm_num)] at t
    refine t.congr fun p => ?_
    have r := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) (normSum p.1 (w p.2))
    simp only [neg_zero, norm_even] at r
    unfold pair
    simp only [one_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals (norm_int _ _ (-Real.pi) 0)
      (norm_int _ _ 0 Real.pi), ← r]
    ring
  obtain ⟨b, C, hc, hb, e⟩ := window_jump ha hp
  have hr : Tendsto (fun p : ℕ × ι => (w p.2).re) (atTop ×ˢ l) atTop := h.comp tendsto_snd
  have q := jump_tendsto hr tendsto_fst (mode_mass hr Prod.fst weight_sum) hc hb
  have t := ((((ratio_large hr 0 0).2).add (ratio_large hr 1 0).2).const_mul
    ((Real.pi : ℂ) / 2)).add q
  rw [show (Real.pi : ℂ) / 2 * (1+1) + 0 = Real.pi by ring] at t
  refine t.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (1 : ℕ))] with p hp
  exact (e p.1 (w p.2) hp).symm

lemma primitive_joint {u : ℝ} (hu : u ∈ Icc (-Real.pi) Real.pi) :
    Tendsto (fun p : ℕ × ι => ∫ t in (0 : ℝ)..u, normSum p.1 (w p.2) t) (atTop ×ˢ l)
      (𝓝 (windowPrimitive u)) := by
  rcases lt_trichotomy u 0 with hn | rfl | hp
  · rw [windowPrimitive, ite_eq_left hn]
    refine (positive_joint h (neg_pos.mpr hn) (neg_le.mpr hu.1)).neg.congr fun p => ?_
    have r := intervalIntegral.integral_comp_neg (a := 0) (b := -u) (normSum p.1 (w p.2))
    simp only [neg_zero, neg_neg, norm_even] at r
    rw [r, ← intervalIntegral.integral_symm]
  · simp [windowPrimitive]; exact tendsto_const_nhds
  · rw [windowPrimitive, ite_eq_right hp.not_gt, ite_eq_right hp.ne']
    exact positive_joint h hp hu.2

/-- Fixed interval, joint approach with Re w → ∞. An interval containing 0 in its interior contributes
2π, an endpoint at 0 contributes π, and a degenerate window contributes zero. -/
theorem indicator_joint {a b : ℝ} (ha : -Real.pi ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    Tendsto (fun p : ℕ × ι => ∫ t in a..b, normSum p.1 (w p.2) t) (atTop ×ˢ l)
      (𝓝 (windowPrimitive b - windowPrimitive a)) := by
  refine ((primitive_joint h (u := b) ⟨ha.trans hab, hb⟩).sub
    (primitive_joint h (u := a) ⟨ha, hab.trans hb⟩)).congr fun p => ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (norm_int _ _ 0 a)
    (norm_int _ _ a b), add_sub_cancel_left]

end Moving

open scoped ComplexConjugate

/-! ### Reversing the tilt -/

lemma reflected_bessel (x e : ℝ) (d : ℤ) :
    besselIC d (tilted x (-e)) = (-1 : ℂ) ^ d * conj (besselIC d (tilted x e)) := by
  have ht : tilted x (-e) = -conj (tilted x e) := by
    rw [tilted_eq, tilted_eq, Real.sin_neg, Real.cos_neg]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [ht, besselIC_neg_arg_zpow, besselIC_eq_besselISer, besselIC_eq_besselISer,
    besselISer, besselISer, Complex.conj_tsum]
  simp [map_ofNat]

/-- Left and right paths have identical punctures. Reversing the tilt conjugates the ratio
and changes its sign precisely for opposite parities. The identity also holds at division by zero. -/
theorem reflected_ratio (x e : ℝ) (n m : ℤ) :
    (besselIC m (tilted x (-e)) ≠ 0 ↔ besselIC m (tilted x e) ≠ 0) ∧
    besselIC n (tilted x (-e)) / besselIC m (tilted x (-e)) =
      (-1 : ℂ) ^ (n - m) * conj (besselIC n (tilted x e) / besselIC m (tilted x e)) := by
  have h : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [reflected_bessel, reflected_bessel, map_div₀, zpow_sub₀ h, mul_div_mul_comm]
  exact ⟨by simp [zpow_ne_zero m h], rfl⟩

/-- Transfer any right-path limit, including on a filter restricted to nonzero denominators. -/
theorem reflected_limit {l : Filter ℝ} {e : ℝ → ℝ} {n m : ℤ} {L : ℂ} :
    Tendsto (fun x => besselIC n (tilted x (-e x)) / besselIC m (tilted x (-e x)))
      l (𝓝 ((-1 : ℂ) ^ (n - m) * conj L)) ↔
    Tendsto (fun x => besselIC n (tilted x (e x)) / besselIC m (tilted x (e x))) l (𝓝 L) := by
  simp_rw [(reflected_ratio _ _ _ _).2]
  constructor
  · intro h
    have hc : Continuous (fun z : ℂ => conj (z / (-1 : ℂ) ^ (n - m))) := by fun_prop
    have hh := (hc.tendsto _).comp h
    have hn : (-1 : ℂ) ^ (n - m) ≠ 0 := zpow_ne_zero _ (by norm_num)
    simpa [Function.comp_def, mul_div_cancel_left₀ _ hn] using hh
  · intro h
    exact ((Complex.continuous_conj.tendsto _).comp h).const_mul _

/-! ### Fixed cutoff and variable argument

In a bounded vertical strip the second exponential cannot be discarded. For a root of the
geometric sum it supplies the entire leading denominator, since the reflected sum is nonzero.
-/

lemma neg_pow_abs (d : ℤ) : (-1 : ℂ) ^ d.natAbs = (-1 : ℂ) ^ d := by
  rcases Int.natAbs_eq d with h | h
  · conv_rhs => rw [h, zpow_natCast]
  · conv_rhs => rw [h, zpow_neg, zpow_natCast]
    rcases neg_one_pow_eq_or ℂ d.natAbs with h2 | h2 <;> rw [h2] <;> norm_num

lemma scaled_shift (N : ℕ) (q : ℂ) (σ : ℤ) :
    Tendsto (fun w => Real.pi * shiftSum N q σ w * Complex.exp (-w) / root w -
      (dirichletSum N q + (-1 : ℂ)^σ * dirichletSum N (-q) * second w)) quadrant (𝓝 0) := by
  have h : ∀ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Tendsto (fun w =>
      q ^ d * (scaled (d + σ).natAbs w - (1 + (-1) ^ (d + σ).natAbs * second w)))
        quadrant (𝓝 0) := by
    intro d _
    simpa using (scaled_tendsto (d + σ).natAbs).const_mul (q ^ d)
  have hs := tendsto_finsetSum _ h
  rw [Finset.sum_const_zero] at hs
  refine hs.congr fun w => ?_
  unfold shiftSum dirichletSum scaled
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← besselIC_natAbs, neg_pow_abs, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show (-q) ^ d = (-1 : ℂ)^d * q^d by rw [← mul_zpow, neg_one_mul]]
  ring

lemma reflected_sum_ne {N : ℕ} {q : ℂ} (hq : q ≠ 0) (hD : dirichletSum N q = 0) :
    dirichletSum N (-q) ≠ 0 := by
  intro h
  have hp := ((dirichletSum_eq_zero_iff N hq).mp hD).1
  have hn := ((dirichletSum_eq_zero_iff N (neg_ne_zero.mpr hq)).mp h).1
  rw [Odd.neg_pow (show Odd (2 * N + 1) from ⟨N, rfl⟩), hp] at hn
  norm_num at hn

section FixedCutoff

variable {ι : Type*} {l : Filter ι} {w : ι → ℂ}

/-- For a fixed exceptional twist and bounded real part in the first quadrant the multiplier
is the parity sign. This includes arbitrarily small positive tilts with bounded x sin ε. -/
theorem shift_strip_root (hw : Tendsto w l quadrant) {S : ℝ} (hb : ∀ᶠ i in l, (w i).re ≤ S)
    {N : ℕ} {q : ℂ} (hq : q ≠ 0) (hD : dirichletSum N q = 0) (σ : ℤ) :
    (∀ᶠ i in l, shiftSum N q 0 (w i) ≠ 0) ∧
    Tendsto (fun i => shiftSum N q σ (w i) / shiftSum N q 0 (w i)) l (𝓝 ((-1 : ℂ)^σ)) := by
  have b : ∀ᶠ i in l, ‖(second (w i))⁻¹‖ ≤ Real.exp (2 * S) := by
    filter_upwards [hb] with i hi
    rw [norm_inv, norm_second, ← Real.exp_neg, neg_neg, Real.exp_le_exp]
    gcongr
  have h (s : ℤ) : Tendsto (fun i =>
      shiftSum N q s (w i) * (Real.pi * Complex.exp (-w i) / root (w i) / second (w i)))
      l (𝓝 ((-1 : ℂ)^s * dirichletSum N (-q))) := by
    have t := ((scaled_shift N q s).comp hw).zero_mul_isBoundedUnder_le
      (isBoundedUnder_of_eventually_le b)
    have ht := t.add_const ((-1 : ℂ)^s * dirichletSum N (-q))
    rw [zero_add] at ht
    refine ht.congr fun i => ?_
    have hn : second (w i) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
    simp only [Function.comp_apply, hD, zero_add]
    rw [sub_mul, mul_inv_cancel_right₀ hn, sub_add_cancel]
    ring
  have hd := h 0
  rw [zpow_zero, one_mul] at hd
  have hn := reflected_sum_ne hq hD
  have he := hd.eventually_ne hn
  refine ⟨?_, ?_⟩
  · filter_upwards [he] with i hi using left_ne_zero_of_mul hi
  · have t := (h σ).div hd hn
    rw [mul_div_cancel_right₀ _ hn] at t
    refine t.congr' ?_
    filter_upwards [he] with i hi
    simp only [Pi.div_apply]
    rw [mul_div_mul_right _ _ (right_ne_zero_of_mul hi)]

/-! To resolve cancellation beyond a bounded strip, transport the first-order remainder
horizontally from the imaginary axis. The leading derivative terms cancel exactly. -/

lemma root_deriv {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt root (-root z / (2 * z)) z := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht : (Real.pi : ℂ) / (2 * z) ∈ Complex.slitPlane := by
    refine Or.inr ?_
    rw [Complex.div_im]
    rw [Complex.ofReal_im, zero_mul, zero_div, zero_sub, Complex.ofReal_re, neg_ne_zero]
    apply div_ne_zero
    · rw [two_mul, Complex.add_im]
      positivity
    · exact (Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero hn)).ne'
  have hc := ((hasDerivAt_const z (Real.pi : ℂ)).div
    ((hasDerivAt_id' z).const_mul 2) (mul_ne_zero two_ne_zero hn)).cpow_const
      (c := (1 / 2 : ℂ)) ht
  convert hc using 1 <;> try rfl
  simp only [root, Pi.div_apply]
  rw [Complex.cpow_sub _ _ (div_ne_zero hp (mul_ne_zero two_ne_zero hn)), Complex.cpow_one]
  field_simp
  ring

def transported (z : ℂ) : ℂ :=
  (Real.pi : ℂ) * Complex.exp z *
    (besselIC 0 z - besselIC 1 z - besselIC 1 z / (2 * z)) / root z

lemma transported_deriv {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt transported (3 / 4 * Complex.exp (2*z) * scaled 1 z / z^2) z := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have h0 : HasDerivAt (besselIC 0) (besselIC 1 z) z := by
    have h := besselIC_hasDerivAt 0 z
    rw [zero_sub, besselIC_neg_order, zero_add] at h
    convert h using 1
    ring
  have h1 : HasDerivAt (besselIC 1) (besselIC 0 z - besselIC 1 z / z) z := by
    have h := besselIC_hasDerivAt 1 z
    rw [sub_self] at h
    convert h using 1
    have e := besselIC_recurrence 1 z
    rw [sub_self, Int.cast_one] at e
    field_simp
    linear_combination e
  have hr := root_ne hn
  have t := (((Complex.hasDerivAt_exp z).const_mul (Real.pi : ℂ)).mul
    ((h0.sub h1).sub (h1.div ((hasDerivAt_id' z).const_mul 2) (mul_ne_zero two_ne_zero hn)))).div
      (root_deriv hz) hr
  convert t using 1 <;> try rfl
  simp only [scaled, Pi.div_apply, Pi.sub_apply, Pi.mul_apply]
  rw [two_mul z, Complex.exp_add, Complex.exp_neg]
  have he := Complex.exp_ne_zero z
  field_simp
  ring

lemma transported_bound : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.re → C ≤ z.im →
    ‖transported z - transported (z.im * Complex.I)‖ ≤
      (3 / 4 * Real.exp (2*z.re) * 3 / z.im^2) * z.re := by
  have h := quadrant_bounded 1
  rw [quadrant, eventually_inf_principal, ← comap_norm_atTop, eventually_comap] at h
  obtain ⟨R, hR⟩ := eventually_atTop.mp h
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun z a b => ?_⟩
  have hz : 0 < z.im := lt_of_lt_of_le one_pos ((le_max_right _ _).trans b)
  have conv : Convex ℝ {u : ℂ | 0 ≤ u.re ∧ u.re ≤ z.re ∧ z.im ≤ u.im} :=
    (convex_halfSpace_re_ge 0).inter ((convex_halfSpace_re_le z.re).inter
      (convex_halfSpace_im_ge z.im))
  have ee : ‖z - z.im * Complex.I‖ = z.re := by
    rw [show z - z.im * Complex.I = (z.re : ℂ) from sub_eq_iff_eq_add.mpr
      (Complex.re_add_im z).symm, Complex.norm_real, Real.norm_of_nonneg a]
  nth_rw 2 [← ee]
  refine conv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun (u : ℂ) (hu : 0 ≤ u.re ∧ u.re ≤ z.re ∧ z.im ≤ u.im) =>
      (transported_deriv (z := u) (hz.trans_le hu.2.2)).hasDerivWithinAt)
    (fun u hu => ?_) (by simp [a]) ⟨a, le_rfl, le_rfl⟩
  have hu' : z.im ≤ ‖u‖ := hu.2.2.trans ((le_abs_self _).trans (Complex.abs_im_le_norm u))
  have hb : ‖scaled 1 u‖ ≤ 3 := hR ‖u‖ (((le_max_left _ _).trans b).trans hu') u rfl
    ⟨hu.1, hz.le.trans hu.2.2⟩
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_exp]
  rw [two_mul u, Complex.add_re, ← two_mul]
  have := hu.2.1
  gcongr

lemma transported_identity (z : ℂ) :
    transported z = Complex.exp (2*z) * (scaled 0 z - scaled 1 z - scaled 1 z / (2*z)) := by
  unfold transported scaled
  rw [two_mul z, Complex.exp_add, Complex.exp_neg]
  have he := Complex.exp_ne_zero z
  simp only [div_eq_mul_inv]
  ring_nf
  field_simp

lemma transported_axis :
    Tendsto (fun c : ℝ => transported (c * Complex.I)) atTop (𝓝 (2 * Complex.I)) := by
  have ht : Tendsto (fun c : ℝ => (c : ℂ) * Complex.I) atTop quadrant := by
    simpa [tilted, mul_comm] using
      (tilted_tendsto (ε := fun _ => 0) (fun _ => le_rfl) fun _ => by positivity)
  have he : ∀ᶠ c : ℝ in atTop, ‖Complex.exp (2 * (c * Complex.I))‖ ≤ 1 := by
    filter_upwards with c
    rw [Complex.norm_exp, two_mul]
    simp
  have t := (minus_tendsto.comp ht).zero_mul_isBoundedUnder_le
    (g := fun c : ℝ => Complex.exp (2 * (c * Complex.I))) (isBoundedUnder_of_eventually_le he)
  have b := (inv_tendsto_quadrant.comp ht).zero_mul_isBoundedUnder_le
    (g := fun c : ℝ => scaled 1 (c * Complex.I)) (isBoundedUnder_of_eventually_le
      (ht.eventually (quadrant_bounded 1)))
  have lim := (t.sub ((b.zero_mul_isBoundedUnder_le
    (g := fun c : ℝ => Complex.exp (2 * (c * Complex.I))) (isBoundedUnder_of_eventually_le he)).div_const
      2)).add_const (2 * Complex.I)
  rw [zero_div, sub_zero, zero_add] at lim
  refine lim.congr fun c => ?_
  simp only [Function.comp_apply, transported_identity, scaled_zero, scaled_one, second,
    Complex.exp_neg]
  have en := Complex.exp_ne_zero (2 * (c * Complex.I))
  simp only [div_eq_mul_inv, mul_inv_rev]
  linear_combination -2 * Complex.I * (inv_mul_cancel₀ en)

lemma transport_error (ha : ∀ᶠ i in l, 0 ≤ (w i).re) (hb : Tendsto (fun i => (w i).im) l atTop)
    (hs : Tendsto (fun i => (w i).re / (w i).im) l (𝓝 0)) :
    Tendsto (fun i => w i * Complex.exp (-(2 * w i)) *
      (transported (w i) - transported ((w i).im * Complex.I))) l (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := transported_bound
  have lim := hs.const_mul (9/2)
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [ha, hb.eventually_ge_atTop C, hs.eventually_le_const one_pos] with i hi hj hk
  have hpos := hC.trans_le hj
  have hw : ‖w i‖ ≤ 2 * (w i).im := by
    have := Complex.norm_le_abs_re_add_abs_im (w i)
    rw [abs_of_nonneg hi, abs_of_pos hpos] at this
    linarith [(div_le_iff₀ hpos).mp hk]
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, show (2 * w i).re = 2 * (w i).re by
    rw [two_mul, Complex.add_re, two_mul], Real.exp_neg]
  calc
    _ ≤ 2 * (w i).im * (Real.exp (2 * (w i).re))⁻¹ *
        (3 / 4 * Real.exp (2 * (w i).re) * 3 / (w i).im ^ 2 * (w i).re) := by
      gcongr
      exact h (w i) hi hj
    _ = _ := by field_simp; ring

/-- Simultaneous scaling of the recurrence and the second exponential. The normalization K
may be w, or the reciprocal of the second exponential, or any intermediate rescaling. -/
lemma order_correction (hw : Tendsto w l quadrant) (hb : Tendsto (fun i => (w i).im) l atTop)
    (hs : Tendsto (fun i => (w i).re / (w i).im) l (𝓝 0)) {K : ι → ℂ} {A B : ℂ}
    (hA : Tendsto (fun i => K i / w i) l (𝓝 A))
    (hB : Tendsto (fun i => K i * second (w i)) l (𝓝 B)) (d : ℤ) :
    Tendsto (fun i => K i * (scaled d (w i) - scaled 0 (w i))) l
      (𝓝 (((-1 : ℂ)^d - 1) * B - A * (d : ℂ)^2 / 2)) := by
  have ha : ∀ᶠ i in l, 0 ≤ (w i).re := (hw.eventually ev_quadrant).mono fun _ h => h.2
  have hinv := inv_tendsto_quadrant.comp hw
  have ht (n : ℕ) :
      Tendsto (fun i => K i / w i * scaled n (w i)) l (𝓝 A) := by
    have t := ((hA.mul ((scaled_tendsto n).comp hw)).add
      ((hB.mul hinv).const_mul ((-1 : ℂ)^n))).add hA
    rw [mul_zero, mul_zero, mul_zero, add_zero, zero_add] at t
    refine t.congr fun i => ?_
    simp only [Function.comp_apply, div_eq_mul_inv]
    ring
  have h1 : Tendsto (fun i => K i * (scaled 1 (w i) - scaled 0 (w i))) l
      (𝓝 (-2 * B - A / 2)) := by
    have t := (((hA.mul (transport_error ha hb hs)).const_mul Complex.I).add
      (hB.mul (transported_axis.comp hb))).mul_const Complex.I
    have g := t.sub ((ht 1).div_const 2)
    rw [show (Complex.I * (A * 0) + B * (2 * Complex.I)) * Complex.I - A / 2 =
        -2 * B - A / 2 by linear_combination 2 * B * Complex.I_sq] at g
    refine g.congr' ?_
    filter_upwards [hw.eventually ev_quadrant] with i hi
    simp only [Function.comp_apply, second, Complex.exp_neg]
    rw [transported_identity (w i)]
    have hn := hi.1
    have he := Complex.exp_ne_zero (2 * w i)
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have hn (n : ℕ) : Tendsto (fun i => K i * (scaled n (w i) - scaled 0 (w i))) l
      (𝓝 (((-1 : ℂ)^n - 1) * B - A * (n : ℂ)^2 / 2)) := by
    induction n using Nat.twoStepInduction with
    | zero => simpa using tendsto_const_nhds
    | one =>
      convert h1 using 2
      push_cast
      ring
    | more n ih _ =>
      have t := ih.sub ((ht (n+1)).const_mul (2 * ((n : ℂ) + 1)))
      have eq : ((-1 : ℂ)^n - 1) * B - A * (n : ℂ)^2 / 2 - 2 * (n + 1) * A =
          ((-1 : ℂ)^(n+2) - 1) * B - A * ((n+2 : ℕ) : ℂ)^2 / 2 := by
        rw [pow_add]
        push_cast
        ring
      rw [eq] at t
      refine t.congr' ?_
      filter_upwards [hw.eventually ev_quadrant] with i hi
      have e := scaled_step ((n+1 : ℕ) : ℤ) hi.1
      rw [show ((n+1 : ℕ) : ℤ) + 1 = ((n+2 : ℕ) : ℤ) by omega,
        show ((n+1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega] at e
      rw [e]
      push_cast
      ring
  have t := hn d.natAbs
  rw [neg_pow_abs, show (d.natAbs : ℂ)^2 = (d : ℂ)^2 by
    rcases Int.natAbs_eq d with h | h
    · conv_rhs => rw [h, Int.cast_natCast]
    · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, neg_sq]] at t
  exact t.congr fun i => by unfold scaled; rw [← besselIC_natAbs d]

/-- The two contributions left after geometric cancellation. -/
def rootTerm (N : ℕ) (q : ℂ) (A B : ℂ) (σ : ℤ) : ℂ :=
  (-1 : ℂ)^σ * dirichletSum N (-q) * B -
    (momentSum 2 N q + 2 * σ * momentSum 1 N q) * A / 2

lemma root_scaled (hw : Tendsto w l quadrant) (hb : Tendsto (fun i => (w i).im) l atTop)
    (hs : Tendsto (fun i => (w i).re / (w i).im) l (𝓝 0)) {K : ι → ℂ} {A B : ℂ}
    (hA : Tendsto (fun i => K i / w i) l (𝓝 A))
    (hB : Tendsto (fun i => K i * second (w i)) l (𝓝 B))
    {N : ℕ} {q : ℂ} (hD : dirichletSum N q = 0) (σ : ℤ) :
    Tendsto (fun i => shiftSum N q σ (w i) * (K i * Real.pi * Complex.exp (-w i) / root (w i)))
      l (𝓝 (rootTerm N q A B σ)) := by
  have t := tendsto_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun d _ =>
    (order_correction hw hb hs hA hB (d + σ)).const_mul (q^d)
  have e : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      q^d * (((-1 : ℂ)^(d+σ) - 1) * B - A * ((d+σ : ℤ) : ℂ)^2 / 2) =
      rootTerm N q A B σ - (B + A * (σ : ℂ)^2 / 2) * dirichletSum N q := by
    unfold rootTerm momentSum dirichletSum
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show (-q) ^ d = (-1 : ℂ)^d * q^d by rw [← mul_zpow, neg_one_mul]]
    push_cast
    ring
  rw [e, hD, mul_zero, sub_zero] at t
  refine t.congr fun i => ?_
  have h : shiftSum N q σ (w i) * (K i * Real.pi * Complex.exp (-w i) / root (w i)) =
      shiftSum N q σ (w i) * (K i * Real.pi * Complex.exp (-w i) / root (w i)) -
        dirichletSum N q * (K i * scaled 0 (w i)) := by rw [hD, zero_mul, sub_zero]
  rw [h]
  unfold shiftSum dirichletSum scaled
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- At fixed cutoff near the positive imaginary axis, the limits of K/w and K i exp(−2w)
determine the ratio, including phase dependence in the transition region. The denominator coefficient must
be nonzero. -/
theorem root_ratio (hw : Tendsto w l quadrant) (hb : Tendsto (fun i => (w i).im) l atTop)
    (hs : Tendsto (fun i => (w i).re / (w i).im) l (𝓝 0)) {K : ι → ℂ} {A B : ℂ}
    (hA : Tendsto (fun i => K i / w i) l (𝓝 A))
    (hB : Tendsto (fun i => K i * second (w i)) l (𝓝 B))
    {N : ℕ} {q : ℂ} (hD : dirichletSum N q = 0) (hn : rootTerm N q A B 0 ≠ 0) (σ : ℤ) :
    (∀ᶠ i in l, shiftSum N q 0 (w i) ≠ 0) ∧
    Tendsto (fun i => shiftSum N q σ (w i) / shiftSum N q 0 (w i)) l
      (𝓝 (rootTerm N q A B σ / rootTerm N q A B 0)) := by
  have h := root_scaled hw hb hs hA hB hD
  have he := (h 0).eventually_ne hn
  refine ⟨?_, ((h σ).div (h 0) hn).congr' ?_⟩
  · filter_upwards [he] with i hi using left_ne_zero_of_mul hi
  · filter_upwards [he] with i hi
    simp only [Pi.div_apply]
    rw [mul_div_mul_right _ _ (right_ne_zero_of_mul hi)]

/-- If the term from the second exponential outweighs the first-order moment, all
odd shifted ratios tend to −1 at a geometric root, even for growing positive real part. -/
theorem shift_weak_root (hw : Tendsto w l quadrant) (hb : Tendsto (fun i => (w i).im) l atTop)
    (hs : Tendsto (fun i => (w i).re / (w i).im) l (𝓝 0))
    (hd : Tendsto (fun i => ‖w i‖ * Real.exp (-(2 * (w i).re))) l atTop)
    {N : ℕ} {q : ℂ} (hq : q ≠ 0) (hD : dirichletSum N q = 0) (σ : ℤ) :
    (∀ᶠ i in l, shiftSum N q 0 (w i) ≠ 0) ∧
    Tendsto (fun i => shiftSum N q σ (w i) / shiftSum N q 0 (w i)) l (𝓝 ((-1 : ℂ)^σ)) := by
  have ha : Tendsto (fun i => (second (w i))⁻¹ / w i) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ((tendsto_inv_atTop_zero.comp hd).congr
      fun i => ?_)
    rw [norm_div, norm_inv, norm_second, div_eq_mul_inv]
    simp only [Function.comp_apply, mul_inv_rev]
  have hB : Tendsto (fun i => (second (w i))⁻¹ * second (w i)) l (𝓝 1) :=
    tendsto_const_nhds.congr fun i => (inv_mul_cancel₀ (show second (w i) ≠ 0 from
      mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))).symm
  have hn := reflected_sum_ne hq hD
  have h0 : rootTerm N q 0 1 0 ≠ 0 := by simpa [rootTerm] using hn
  have h := root_ratio hw hb hs (K := fun i => (second (w i))⁻¹) ha hB hD h0 σ
  simpa [rootTerm, mul_div_cancel_right₀ _ hn] using h

/-- At regular twists divergence of the real part alone suffices. -/
theorem shift_regular (hr : Tendsto (fun i => (w i).re) l atTop)
    {N : ℕ} {q : ℂ} (hD : dirichletSum N q ≠ 0) (σ : ℤ) :
    (∀ᶠ i in l, shiftSum N q 0 (w i) ≠ 0) ∧
    Tendsto (fun i => shiftSum N q σ (w i) / shiftSum N q 0 (w i)) l (𝓝 1) := by
  have h (s : ℤ) : Tendsto (fun i => shiftSum N q s (w i) / besselIC 0 (w i)) l
      (𝓝 (dirichletSum N q)) := by
    have t := tendsto_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun d _ =>
      (ratio_large hr (d+s) 0).2.const_mul (q^d)
    simp only [mul_one] at t
    refine t.congr fun i => ?_
    unfold shiftSum
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => (mul_div_assoc _ _ _).symm
  have t := (h σ).div (h 0) hD
  rw [div_self hD] at t
  refine ⟨?_, t.congr' ?_⟩
  · filter_upwards [(h 0).eventually_ne hD] with i hi e
    exact hi (by rw [e, zero_div])
  · filter_upwards [(ratio_large hr 0 0).1] with i hi
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hi]

/-- At a geometric root the rate condition removes the reflected term even after
magnifying by w, so that the fixed-ray moment ratio of T001-102 is recovered. -/
theorem shift_strong (hw : Tendsto w l quadrant) (hb : Tendsto (fun i => (w i).im) l atTop)
    (hs : Tendsto (fun i => (w i).re / (w i).im) l (𝓝 0))
    (hr : Tendsto (fun i => (w i).re) l atTop)
    (hd : Tendsto (fun i => ‖w i‖ * Real.exp (-(2 * (w i).re))) l (𝓝 0))
    (N : ℕ) {q : ℂ} (hq : q ≠ 0) (σ : ℤ) :
    (∀ᶠ i in l, shiftSum N q 0 (w i) ≠ 0) ∧
    Tendsto (fun i => shiftSum N q σ (w i) / shiftSum N q 0 (w i)) l
      (𝓝 (if dirichletSum N q = 0 then 1 + 2 * σ * ((1 - q) / (1 + q)) else 1)) := by
  split_ifs with hD
  · have ha : Tendsto (fun i => w i / w i) l (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hw.eventually ev_quadrant] with i hi using (div_self hi.1).symm
    have hB : Tendsto (fun i => w i * second (w i)) l (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (hd.congr fun i => ?_)
      rw [norm_mul, norm_second]
    obtain ⟨-, h2, h3⟩ := moments_of_root hq hD
    have hn : rootTerm N q 1 0 0 ≠ 0 := by
      simp [rootTerm, h2]
    have h := root_ratio hw hb hs (K := w) ha hB hD hn σ
    have e : rootTerm N q 1 0 σ / rootTerm N q 1 0 0 =
        1 + 2 * σ * ((1 - q) / (1 + q)) := by
      rw [← h3]
      simp only [rootTerm, mul_zero, zero_sub, mul_one, Int.cast_zero, zero_mul, add_zero]
      field_simp
    rwa [e] at h
  · exact shift_regular hr hD σ

/-- Phase-sensitive leading limit whenever the indicated coefficient does not cancel.
The phase is multiplied by the reflected geometric sum before taking the limit. -/
theorem shift_phase (hw : Tendsto w l quadrant) {N : ℕ} {q V : ℂ}
    (hv : Tendsto (fun i => dirichletSum N (-q) * second (w i)) l (𝓝 V))
    (hn : dirichletSum N q + V ≠ 0) (σ : ℤ) :
    (∀ᶠ i in l, shiftSum N q 0 (w i) ≠ 0) ∧
    Tendsto (fun i => shiftSum N q σ (w i) / shiftSum N q 0 (w i)) l
      (𝓝 ((dirichletSum N q + (-1 : ℂ)^σ * V) / (dirichletSum N q + V))) := by
  have t (s : ℤ) : Tendsto (fun i => shiftSum N q s (w i) *
      (Real.pi * Complex.exp (-w i) / root (w i))) l (𝓝 (dirichletSum N q + (-1 : ℂ)^s * V)) := by
    have e := ((scaled_shift N q s).comp hw).add
      ((hv.const_mul ((-1 : ℂ)^s)).const_add (dirichletSum N q))
    rw [zero_add] at e
    refine e.congr fun i => ?_
    simp only [Function.comp_apply]
    ring
  have hd := t 0
  rw [zpow_zero, one_mul] at hd
  have he := hd.eventually_ne hn
  refine ⟨?_, ((t σ).div hd hn).congr' ?_⟩
  · filter_upwards [he] with i hi using left_ne_zero_of_mul hi
  · filter_upwards [he] with i hi
    simp only [Pi.div_apply]
    rw [mul_div_mul_right _ _ (right_ne_zero_of_mul hi)]

/-- At a reflected root, every shift ratio tends to one as |w| → ∞ in the first quadrant. -/
theorem shift_mirrored_root (hw : Tendsto w l quadrant) {N : ℕ} {q : ℂ} (hq : q ≠ 0)
    (hQ : dirichletSum N (-q) = 0) (σ : ℤ) :
    (∀ᶠ i in l, shiftSum N q 0 (w i) ≠ 0) ∧
    Tendsto (fun i => shiftSum N q σ (w i) / shiftSum N q 0 (w i)) l (𝓝 1) := by
  have hD : dirichletSum N q ≠ 0 := fun h => reflected_sum_ne hq h hQ
  have t : Tendsto (fun i => dirichletSum N (-q) * second (w i)) l (𝓝 0) := by
    simp only [hQ, zero_mul]
    exact tendsto_const_nhds
  simpa [div_self hD] using shift_phase hw t (q := q) (by rwa [add_zero]) σ

lemma phase_needed [l.NeBot] (hw : Tendsto w l quadrant) {N : ℕ} {q : ℂ}
    (hD : dirichletSum N q ≠ 0) (hQ : dirichletSum N (-q) ≠ 0)
    {σ : ℤ} (hσ : Odd σ) (hne : ∀ᶠ i in l, shiftSum N q 0 (w i) ≠ 0)
    {L : ℂ} (hL : Tendsto (fun i => shiftSum N q σ (w i) / shiftSum N q 0 (w i)) l (𝓝 L)) :
    ∃ V, Tendsto (fun i => second (w i)) l (𝓝 V) := by
  have hd := (scaled_shift N q 0).comp hw
  have hn := (scaled_shift N q σ).comp hw
  rw [zpow_zero, one_mul] at hd
  rw [← neg_pow_abs, (Int.natAbs_odd.mpr hσ).neg_one_pow] at hn
  have bd : ∀ᶠ i in l, ‖dirichletSum N q + dirichletSum N (-q) * second (w i)‖ ≤
      ‖dirichletSum N q‖ + ‖dirichletSum N (-q)‖ := by
    filter_upwards [hw.eventually ev_quadrant] with i hi
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_second_le hi.2)
  have hz := hL.sub_const L
  rw [sub_self] at hz
  have hrel : Tendsto (fun i => (1 + L) * dirichletSum N (-q) * second (w i)) l
      (𝓝 ((1 - L) * dirichletSum N q)) := by
    have t := ((((hL.mul hd).sub hn).add (hz.zero_mul_isBoundedUnder_le
      (isBoundedUnder_of_eventually_le bd))).neg).add_const ((1 - L) * dirichletSum N q)
    rw [mul_zero, sub_zero, add_zero, neg_zero, zero_add] at t
    refine t.congr' ?_
    filter_upwards [hne] with i hi
    simp only [Function.comp_apply]
    field_simp
    ring
  have h1 : 1 + L ≠ 0 := by
    intro h
    rw [h, zero_mul] at hrel
    simp only [zero_mul] at hrel
    have h2 := tendsto_nhds_unique hrel tendsto_const_nhds
    rw [eq_neg_of_add_eq_zero_right h, sub_neg_eq_add, one_add_one_eq_two] at h2
    exact mul_ne_zero two_ne_zero hD h2
  exact ⟨_, (hrel.div_const ((1 + L) * dirichletSum N (-q))).congr fun i =>
    mul_div_cancel_left₀ _ (mul_ne_zero h1 hQ)⟩

/-- For odd shifts on the whole half-line, if neither geometric sum vanishes,
finite convergence with an eventually defined quotient is equivalent to x ε(x) → ∞. -/
theorem shift_regular_iff {e : ℝ → ℝ} (h0 : ∀ x, 0 ≤ e x) (h1 : ∀ x, e x ≤ Real.pi / 2)
    {N : ℕ} {q : ℂ} (hD : dirichletSum N q ≠ 0) (hQ : dirichletSum N (-q) ≠ 0)
    {σ : ℤ} (hσ : Odd σ) :
    ((∀ᶠ x in atTop, shiftSum N q 0 (tilted x (e x)) ≠ 0) ∧
      ∃ L : ℂ, Tendsto (fun x => shiftSum N q σ (tilted x (e x)) /
        shiftSum N q 0 (tilted x (e x))) atTop (𝓝 L)) ↔
    Tendsto (fun x => x * e x) atTop atTop := by
  constructor
  · rintro ⟨hne,L,hL⟩
    have hw := tilted_tendsto h0 h1
    obtain ⟨V,hV⟩ := phase_needed hw hD hQ hσ hne hL
    have hv (k : ℕ) : Tendsto (fun x => scaled k (tilted x (e x))) atTop
        (𝓝 (1 + (-1 : ℂ)^k * V)) := by
      have t := (path_scaled h0 h1 k).add ((hV.const_mul ((-1 : ℂ)^k)).const_add 1)
      rw [zero_add] at t
      exact t.congr fun x => sub_add_cancel _ _
    have a := hv 0
    have b := hv 1
    simp only [Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, one_mul, neg_one_mul] at a b
    by_cases h : 1 + V = 0
    · have h' : 1 + -V ≠ 0 := by rw [eq_neg_of_add_eq_zero_right h]; norm_num
      apply (odd_ratio_iff h0 h1 (n := 0) (m := 1) (by decide)).mp
      refine ⟨_, (a.div b h').congr' ?_⟩
      filter_upwards [hw.eventually ev_quadrant] with x hx using (ratio_scaled hx.1 0 1).symm
    · apply (odd_ratio_iff h0 h1 (n := 1) (m := 0) (by decide)).mp
      refine ⟨_, (b.div a h).congr' ?_⟩
      filter_upwards [hw.eventually ev_quadrant] with x hx using (ratio_scaled hx.1 1 0).symm
  · intro h
    have hr : Tendsto (fun x => (tilted x (e x)).re) atTop atTop := by
      simpa only [tilted_re] using (tilt_iff h0 h1).mp h
    have t := shift_regular hr hD σ
    exact ⟨t.1, 1, t.2⟩

end FixedCutoff

lemma reflected_shift (N : ℕ) (q : ℂ) (σ : ℤ) (x e : ℝ) :
    shiftSum N q σ (tilted x (-e)) =
      (-1 : ℂ)^σ * conj (shiftSum N (-conj q) σ (tilted x e)) := by
  unfold shiftSum
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [reflected_bessel, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    map_mul, map_zpow₀, map_neg, starRingEnd_self_apply,
    show (-q) ^ d = (-1 : ℂ)^d * q^d by rw [← mul_zpow, neg_one_mul]]
  ring

/-- Under reversal the fixed-cutoff ratio has a conjugated, sign-reversed twist.
The denominator vanishes at the same points as for this transformed right-hand problem. -/
theorem reflected_shift_ratio (N : ℕ) (q : ℂ) (σ : ℤ) (x e : ℝ) :
    (shiftSum N q 0 (tilted x (-e)) ≠ 0 ↔
      shiftSum N (-conj q) 0 (tilted x e) ≠ 0) ∧
    shiftSum N q σ (tilted x (-e)) / shiftSum N q 0 (tilted x (-e)) =
      (-1 : ℂ)^σ * conj (shiftSum N (-conj q) σ (tilted x e) /
        shiftSum N (-conj q) 0 (tilted x e)) := by
  rw [reflected_shift, reflected_shift, zpow_zero, one_mul, map_div₀, mul_div_assoc]
  simp

/-- When Re w → −∞ the periodic C¹ test is evaluated at π. This holds for
the two iterated limits and for the joint limit, without any rate for the cutoff. -/
theorem pairing_negative {ι : Type*} {l : Filter ι} {w : ι → ℂ}
    (h : Tendsto (fun i => (w i).re) l atBot) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    Tendsto (fun p : ℕ × ι => pair f (normSum p.1 (w p.2))) (atTop ×ˢ l)
      (𝓝 (2 * Real.pi * f Real.pi)) ∧
    IteratedLimit (fun (N : ℕ) i => pair f (normSum N (w i))) atTop l (2 * Real.pi * f Real.pi) ∧
    IteratedLimit (fun i (N : ℕ) => pair f (normSum N (w i))) l atTop (2 * Real.pi * f Real.pi) := by
  let g := fun t => f (t - Real.pi)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_id.sub contDiff_const)
  have pg : Function.Periodic g (2 * Real.pi) := hp.sub_const _
  have g0 : g 0 = f Real.pi := by
    change f (0 - Real.pi) = _
    rw [← hp (0 - Real.pi), show 0 - Real.pi + 2 * Real.pi = Real.pi by ring]
  have e (i : ι) (N : ℕ) : pair f (normSum N (w i)) = pair g (normSum N (-w i)) := by
    rw [show normSum N (w i) = fun t => normSum N (-w i) (t + Real.pi) by
          funext t; rw [← normSum_neg, neg_neg]]
    exact pair_shift hp _ _ _
  have hh : Tendsto (fun i => (-w i).re) l atTop := by
    simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp h
  simp only [e, ← g0]
  exact ⟨pairing_joint hh hg pg, pairing_iterated hh hg pg⟩

lemma grazing {ε : ℝ → ℝ} (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun x => (tilted x (ε x)).im) atTop atTop ∧
    Tendsto (fun x => (tilted x (ε x)).re / (tilted x (ε x)).im) atTop (𝓝 0) := by
  simp only [tilted_im, tilted_re]
  have hc := (Real.continuous_cos.tendsto 0).comp he
  have hs := (Real.continuous_sin.tendsto 0).comp he
  refine ⟨tendsto_id.atTop_mul_pos (by simp) hc, ?_⟩
  have t := hs.div hc (by simp)
  rw [Real.sin_zero, zero_div] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (mul_div_mul_left _ _ hx.ne').symm

/-- A zero of the denominator coefficient at a geometric root rules out a finite limit
for either first shift on any nontrivial filter with nonzero denominator eventually.
Here the scale is K = w and B is the limiting value of w i exp(−2w). -/
theorem transition_singular {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → ℂ}
    (hw : Tendsto w l quadrant) (hb : Tendsto (fun i => (w i).im) l atTop)
    (hs : Tendsto (fun i => (w i).re / (w i).im) l (𝓝 0)) {B : ℂ}
    (hB : Tendsto (fun i => w i * second (w i)) l (𝓝 B))
    {N : ℕ} {q : ℂ} (hq : q ≠ 0) (hD : dirichletSum N q = 0)
    (hz : rootTerm N q 1 B 0 = 0) (hne : ∀ᶠ i in l, shiftSum N q 0 (w i) ≠ 0)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ¬ ∃ L, Tendsto (fun i => shiftSum N q σ (w i) / shiftSum N q 0 (w i)) l (𝓝 L) := by
  rintro ⟨L, hl⟩
  have ha : Tendsto (fun i => w i / w i) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw.eventually ev_quadrant] with i hi using (div_self hi.1).symm
  have t := root_scaled hw hb hs ha hB hD
  have tm := hl.mul (t 0)
  rw [hz, mul_zero] at tm
  have hu : rootTerm N q 1 B σ = 0 := by
    refine tendsto_nhds_unique (t σ) (tm.congr' ?_)
    filter_upwards [hne] with i hi
    rw [← mul_assoc, div_mul_cancel₀ _ hi]
  obtain ⟨hp, hn, hr⟩ := moments_of_root hq hD
  rw [add_comm] at hp
  have hr' := (div_eq_div_iff hn hp).mp hr
  norm_num [rootTerm] at hz
  rcases hσ with rfl | rfl
  · norm_num [rootTerm] at hu
    apply hn
    linear_combination -(1 + q) / 2 * hz - (1 + q) / 2 * hu - hr' / 2
  · norm_num [rootTerm] at hu
    apply mul_ne_zero hq hn
    linear_combination -(1 + q) / 2 * hz - (1 + q) / 2 * hu + hr' / 2

section Correlator
variable {R : Type*} [Ring R] [Algebra ℂ R] [TopologicalSpace R]
  [ContinuousAdd R] [ContinuousSMul ℂ R]

/-- Given limits for all shifts, use the two first shifts to recover the correlator at fixed cutoff.
Assume nonzero mass and eventual nonvanishing of the unshifted sum. -/
theorem corr_of_shifts {ι : Type*} {l : Filter ι} {w V : ι → ℂ}
    (g5 : R) (N : ℕ) (h S y : ℂ) {m : ℝ} (_hm : m ≠ 0) (α θ : ℝ)
    (hV : ∀ i, 2 * (y * V i) = w i) (c : ℤ → ℂ)
    (r : ∀ σ : ℤ, (∀ᶠ i in l, shiftSum N (twist α θ) 0 (w i) ≠ 0) ∧
      Tendsto (fun i => shiftSum N (twist α θ) σ (w i) / shiftSum N (twist α θ) 0 (w i))
        l (𝓝 (c σ))) :
    (∀ᶠ i in l, truncZ N y (V i) α θ ≠ 0) ∧
    Tendsto (fun i => normCorr g5 N h S y (V i) m α θ) l
      (𝓝 (chi g5 (S + h / m * y * (Complex.exp (Complex.I * α) * c 1))
        (S + h / m * y * (Complex.exp (-(Complex.I * α)) * c (-1))))) := by
  obtain ⟨hne, hp⟩ := r 1
  have hm := (r (-1)).2
  have hZ : ∀ᶠ i in l, truncZ N y (V i) α θ ≠ 0 := by
    filter_upwards [hne] with i hi
    rw [truncZ_eq, hV]
    exact hi
  refine ⟨hZ, ?_⟩
  have hp' := ((hp.const_mul (Complex.exp (Complex.I * α))).const_mul (h / m * y)).const_add S
  have hm' := ((hm.const_mul (Complex.exp (-(Complex.I * α)))).const_mul (h / m * y)).const_add S
  refine ((hp'.smul_const (projL g5)).add (hm'.smul_const (projR g5))).congr' ?_
  filter_upwards [hZ] with i hi
  rw [normCorr_eq g5 N h S y (V i) m α θ hi, hV]
  rfl

/-- At the transition scale, both the phase and the first order correction
enter the limit. The hypothesis on the coefficient rules out a second cancellation. -/
theorem corr_transition {ι : Type*} {l : Filter ι} {w V : ι → ℂ}
    (g5 : R) (N : ℕ) (h S y : ℂ) {m : ℝ} (hm : m ≠ 0) (α θ : ℝ)
    (hV : ∀ i, 2 * (y * V i) = w i) (hw : Tendsto w l quadrant)
    (hb : Tendsto (fun i => (w i).im) l atTop)
    (hs : Tendsto (fun i => (w i).re / (w i).im) l (𝓝 0)) {B : ℂ}
    (hB : Tendsto (fun i => w i * second (w i)) l (𝓝 B))
    (hD : dirichletSum N (twist α θ) = 0) (hn : rootTerm N (twist α θ) 1 B 0 ≠ 0) :
    let c := fun σ => rootTerm N (twist α θ) 1 B σ / rootTerm N (twist α θ) 1 B 0
    (∀ᶠ i in l, truncZ N y (V i) α θ ≠ 0) ∧
    Tendsto (fun i => normCorr g5 N h S y (V i) m α θ) l
      (𝓝 (chi g5 (S + h / m * y * (Complex.exp (Complex.I * α) * c 1))
        (S + h / m * y * (Complex.exp (-(Complex.I * α)) * c (-1))))) := by
  intro c
  have ha : Tendsto (fun i => w i / w i) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw.eventually ev_quadrant] with i hi using (div_self hi.1).symm
  exact corr_of_shifts g5 N h S y hm α θ hV c (root_ratio hw hb hs ha hB hD hn)

variable {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x) (h1 : ∀ x, ε x ≤ Real.pi / 2)
  (g5 : R) (N : ℕ) (h S y : ℂ) {m : ℝ} (hm : m ≠ 0) (α θ : ℝ)
  {V : ℝ → ℂ} (hV : ∀ x, 2 * (y * V x) = tilted x (ε x))
include h0 h1 hm hV

/-- At a regular cutoff, xε → ∞ suffices. -/
theorem corr_regular (hr : Tendsto (fun x => x * ε x) atTop atTop)
    (hD : dirichletSum N (twist α θ) ≠ 0) :
    (∀ᶠ x in atTop, truncZ N y (V x) α θ ≠ 0) ∧
    Tendsto (fun x => normCorr g5 N h S y (V x) m α θ) atTop
      (𝓝 (regularLimit g5 h S y m α)) := by
  have ht : Tendsto (fun x => (tilted x (ε x)).re) atTop atTop := by
    simp only [tilted_re]
    exact (tilt_iff h0 h1).mp hr
  simpa only [regularLimit_eq, mul_one] using
    corr_of_shifts g5 N h S y hm α θ hV (fun _ => 1) (shift_regular ht hD)

/-- Even at a zero of the leading geometric sum the fixed-ray answer is recovered
when the second exponential is negligible compared with the first correction. -/
theorem corr_strong (he : Tendsto ε atTop (𝓝 0)) (hr : Tendsto (fun x => x * ε x) atTop atTop)
    (hd : Tendsto (fun x => x * Real.exp (-(2 * (x * Real.sin (ε x))))) atTop (𝓝 0)) :
    (∀ᶠ x in atTop, truncZ N y (V x) α θ ≠ 0) ∧
    Tendsto (fun x => normCorr g5 N h S y (V x) m α θ) atTop
      (𝓝 (volumeLimit g5 h S y m α θ N)) := by
  have ht : Tendsto (fun x => (tilted x (ε x)).re) atTop atTop := by
    simp only [tilted_re]
    exact (tilt_iff h0 h1).mp hr
  have hd' : Tendsto (fun x => ‖tilted x (ε x)‖ * Real.exp (-(2 * (tilted x (ε x)).re)))
      atTop (𝓝 0) := by
    refine hd.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [norm_tilted hx, tilted_re]
  have r := shift_strong (tilted_tendsto h0 h1) (grazing he).1 (grazing he).2 ht hd' N
    (twist_ne_zero α θ)
  have hc := corr_of_shifts g5 N h S y hm α θ hV (fun σ => if dirichletSum N (twist α θ) = 0
    then 1 + 2 * σ * ((1 - twist α θ) / (1 + twist α θ)) else 1) r
  unfold volumeLimit
  split_ifs with hD
  · rw [exceptionalLimit_eq]
    simp only [ite_eq_left hD] at hc
    convert hc using 5 <;> push_cast <;> ring
  · simpa only [regularLimit_eq, ite_eq_right hD, mul_one] using hc

/-- When the reflected exponential dominates the first correction at a root,
both shifts have limit −1. The sign of the h term is reversed. -/
theorem corr_weak_root (he : Tendsto ε atTop (𝓝 0))
    (hd : Tendsto (fun x => x * Real.exp (-(2 * (x * Real.sin (ε x))))) atTop atTop)
    (hD : dirichletSum N (twist α θ) = 0) :
    (∀ᶠ x in atTop, truncZ N y (V x) α θ ≠ 0) ∧
    Tendsto (fun x => normCorr g5 N h S y (V x) m α θ) atTop
      (𝓝 (regularLimit g5 (-h) S y m α)) := by
  have hd' : Tendsto (fun x => ‖tilted x (ε x)‖ * Real.exp (-(2 * (tilted x (ε x)).re)))
      atTop atTop := by
    refine hd.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [norm_tilted hx, tilted_re]
  have r := shift_weak_root (tilted_tendsto h0 h1) (grazing he).1 (grazing he).2 hd'
    (twist_ne_zero α θ) hD
  simpa [regularLimit_eq, neg_div] using
    corr_of_shifts g5 N h S y hm α θ hV (fun σ => (-1 : ℂ)^σ) r

end Correlator

/-! ### Source links for the extensions -/

def diagonal_punctured_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.diagonal_punctured"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def punctured_limit_one_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.punctured_limit_one"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def punctured_odd_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.punctured_odd_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def punctured_even_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.punctured_even_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def punctured_zeros_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.punctured_zeros"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def slow_on_lattice_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.slow_on_lattice"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def zeros_insufficient_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.zeros_insufficient"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def reflected_ratio_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.reflected_ratio"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def reflected_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.reflected_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def shift_strip_root_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.shift_strip_root"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def root_ratio_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.root_ratio"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def shift_weak_root_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.shift_weak_root"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def shift_regular_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.shift_regular"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def shift_strong_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.shift_strong"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def shift_phase_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.shift_phase"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def shift_mirrored_root_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.shift_mirrored_root"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def shift_regular_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.shift_regular_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def reflected_shift_ratio_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.reflected_shift_ratio"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def transition_singular_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.transition_singular"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def corr_of_shifts_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.corr_of_shifts"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def corr_transition_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.corr_transition"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def corr_regular_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.corr_regular"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def corr_strong_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.corr_strong"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def corr_weak_root_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.corr_weak_root"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def positive_ne_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.positive_ne"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1532
    lineEnd := 1535
    latexLabel := some "eq:In_asymp"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def positive_punctured_eq_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.positive_punctured_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1532
    lineEnd := 1535
    latexLabel := some "eq:In_asymp"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def order_correction_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.order_correction"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1532
    lineEnd := 1535
    latexLabel := some "eq:In_asymp"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def root_scaled_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.root_scaled"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1532
    lineEnd := 1535
    latexLabel := some "eq:In_asymp"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def individual_bound_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.individual_bound"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def individual_joint_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.individual_joint_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def individual_cutoff_first_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.individual_cutoff_first_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def individual_volume_first_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.individual_volume_first_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def twoZeros_properties_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.twoZeros_properties"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def twoZeros_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.twoZeros_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def pi_periodic_traces_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.pi_periodic_traces"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def matched_strip_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.matched_strip"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def nonperiodic_pairing_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.nonperiodic_pairing"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def indicator_pairing_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.indicator_pairing"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def nonperiodic_joint_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.nonperiodic_joint"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def indicator_volume_first_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.indicator_volume_first"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def window_jump_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.window_jump"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def indicator_joint_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.indicator_joint"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def pairing_negative_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_138.pairing_negative"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_138
end
