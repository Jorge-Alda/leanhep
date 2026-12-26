import LeanHEP.Topics.StrongCP.Extensions.T001_156

/-!
# Sharp slope domination and a one-sided Taylor sum

Independent review of T001-156. Ai:2020ptm, CPlimits.tex L1817–1831
(EQ-10) and L1841–1854 (EQ-11).

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_156

open Set GenFun SmallVolume SmallVolumeConverse Extensions.T001_156

/-- Only the central coefficient evolves, with value exp(t). -/
noncomputable def central (j : ℤ) (t : ℝ) : ℂ :=
  if j = 0 then (Real.exp t : ℂ) else 0

/-- Masses of summable envelopes for the absolute slopes of the central family. -/
def envelopeMasses (R : ℝ) : Set ℝ :=
  {m | ∃ u : ℤ → ℝ, Summable u ∧
    (∀ j h, 0 < h → h ≤ R → ‖central j h - central j 0‖ ≤ u j * h) ∧
    ∑' j, u j = m}

/-- The bound in T001-156 is attained on every interval of positive radius
for a generator of mass one. The central coefficient at the endpoint also
gives a lower bound for every admissible envelope. -/
theorem least_envelope_mass {R : ℝ} (hR : 0 < R) :
    IsLeast (envelopeMasses R) ((Real.exp R - 1) / R) := by
  let a := fun j : ℤ => if j = 0 then (1 : ℂ) else 0
  have law : SubvolumeConvolution central := by
    have he : central = fun j t => (expBessel 1 0 j t : ℂ) := by
      funext j t
      by_cases hj : j = 0 <;> simp [central, expBessel, besselI_at_zero, hj]
    rw [he]
    exact complexify (expBessel_convolution 1 0)
  have slices : Slices central := fun t _ =>
    summable_of_ne_finset_zero (s := {0}) (fun j hj => by simpa [central] using hj)
  have unit : UnitStart central := fun j => by simp [central]
  have init : Initial central a := by
    intro j
    change HasDerivWithinAt (fun t => if j = 0 then (Real.exp t : ℂ) else 0) (a j) (Ici 0) 0
    by_cases hj : j = 0
    · simpa [central, hj, a] using (Real.hasDerivAt_exp 0).ofReal_comp.hasDerivWithinAt
    · simpa [central, hj, a] using
        (hasDerivWithinAt_const (𝕜 := ℝ) (s := Ici 0) (x := 0) (c := (0 : ℂ)))
  have ha : Summable fun j => ‖a j‖ :=
    summable_of_ne_finset_zero (s := {0}) (fun j hj => by simpa [a] using hj)
  have mass : ∑' j, ‖a j‖ = 1 := by
    rw [tsum_eq_single (0 : ℤ) (fun j hj => by simp [a, hj])]
    simp [a]
  obtain ⟨u, hu, hb, hsum⟩ := domination law slices unit init ha hR
  rw [mass, one_mul] at hsum
  have lower : ∀ m ∈ envelopeMasses R, (Real.exp R - 1) / R ≤ m := by
    rintro m ⟨v, hv, bound, rfl⟩
    have hpos (j : ℤ) : 0 ≤ v j :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (bound j R hR le_rfl)) hR
    apply le_trans _ (hv.le_tsum 0 fun j _ => hpos j)
    apply (div_le_iff₀ hR).mpr
    calc
      Real.exp R - 1 = ‖central 0 R - central 0 0‖ := by
        change _ = ‖(Real.exp R : ℂ) - (Real.exp 0 : ℂ)‖
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.exp_zero,
          abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hR.le))]
      _ ≤ v 0 * R := bound 0 R hR le_rfl
  exact ⟨⟨u, hu, hb, le_antisymm hsum (lower _ ⟨u, hu, hb, rfl⟩)⟩, lower⟩

lemma cray_zero_rate (k : ℤ) : cray 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | ofNat n =>
    cases n <;> simp [cray]
    omega
  | negSucc n => simp [cray]

lemma forward_ray (A : ℂ) (t : ℝ) (d : ℤ) :
    twoMode A 0 t d = cray (t * A) d := by
  simp [twoMode, cray_zero_rate, mul_ite, sub_eq_zero]

/-- At time two the normalized signed family with rates (i, 0) has
Taylor sums 2i and zero in modes +1 and −1 respectively. -/
theorem asymmetric_taylor :
    ∃ (w f : ℤ → ℝ → ℂ), SubvolumeConvolution w ∧ Slices w ∧ ComplexAnsatz w f ∧
      f 0 0 = 1 ∧ (∀ j, DifferentiableWithinAt ℝ (f j) (Ici 0) 0) ∧
      f 1 0 = Complex.I ∧ f (-1) 0 = 0 ∧
      HasSum (fun n : ℕ => iteratedDerivWithin n (w 1) (Ici 0) 0 *
        (2 : ℂ)^n / (n.factorial : ℂ)) (2 * Complex.I) ∧
      HasSum (fun n : ℕ => iteratedDerivWithin n (w (-1)) (Ici 0) 0 *
        (2 : ℂ)^n / (n.factorial : ℂ)) 0 := by
  obtain ⟨w, f, hc, hs, hA, h0, hf, hp, hm⟩ := signed_rates Complex.I 0
  refine ⟨w, f, hc, hs, hA, h0, hf, hp, hm, ?_, ?_⟩
  · obtain ⟨_, h, val⟩ := signed_reconstruction hc hs hA h0 hf 1 (t := 2) (by norm_num)
    rw [val, hp, hm, forward_ray] at h
    simpa [cray] using h
  · obtain ⟨_, h, val⟩ := signed_reconstruction hc hs hA h0 hf (-1) (t := 2) (by norm_num)
    rw [val, hp, hm, forward_ray] at h
    simpa [cray] using h

end LeanHEP.Topics.StrongCP.Audits.R001_156
