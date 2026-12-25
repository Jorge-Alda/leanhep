import LeanHEP.Topics.StrongCP.Extensions.T001_149

/-!
# Taylor reconstruction at rate −2

Review of T001-149. Ai:2020ptm, CPlimits.tex L1817–1838 and L1841–1854
(EQ-10 and EQ-11). Signed by @arossia94, gpt-6.2-astra, ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_149

open Set AnalyticInsertion GenFun SmallVolumeConverse Extensions.T001_149

/-- At rate −2 the Bessel family satisfies the reconstruction hypotheses.
The third right derivative of mode −1 is −24. -/
theorem bessel_negative_rate :
    let g := fun (d : ℤ) (t : ℝ) => besselI d (2 * (-2) * t)
    iteratedDerivWithin 3 (fun t => (g (-1) t : ℂ)) (Ici 0) 0 = -24 ∧
      HasSum (fun n : ℕ => iteratedDerivWithin n (fun t => (g 0 t : ℂ)) (Ici 0) 0 *
        (2 : ℂ) ^ n / (n.factorial : ℂ)) (g 0 2 : ℂ) := by
  let g := fun (d : ℤ) (t : ℝ) => besselI d (2 * (-2) * t)
  have law : Recurrence g (-2) := fun d x _ => (canonical (-2) d x).hasDerivWithinAt
  have h0 (d : ℤ) : g d 0 = if d = 0 then 1 else 0 := by simp [g, besselI_at_zero]
  constructor
  · rw [ray_coefficients law h0 (-1) 3]
    norm_num
  · obtain ⟨hc, hs, f, ha, hf0, hf, hd⟩ :=
      (bessel_iff g).mp ⟨-2, fun _ _ _ => rfl⟩
    have h := (reconstruction (w := g) (f := f) hc hs ha hf0 hf hd 0
      (x := 2) (by norm_num)).2
    simpa only [Complex.ofReal_ofNat] using h

/-- A second family with the same rate and impulse has the same right derivatives
in every mode and order, yet its central value differs at volume two. -/
theorem equal_jets_distinct_values :
    let g := fun (d : ℤ) (t : ℝ) => besselI d (2 * (-2) * t)
    ∃ w : ℤ → ℝ → ℝ, Recurrence w (-2) ∧ (∀ j, w j 0 = if j = 0 then 1 else 0) ∧
      (∀ d n, iteratedDerivWithin n (fun t => (w d t : ℂ)) (Ici 0) 0 =
        iteratedDerivWithin n (fun t => (g d t : ℂ)) (Ici 0) 0) ∧ w 0 2 ≠ g 0 2 := by
  let g := fun (d : ℤ) (t : ℝ) => besselI d (2 * (-2) * t)
  have law : Recurrence g (-2) := fun d x _ => (canonical (-2) d x).hasDerivWithinAt
  have h0 (d : ℤ) : g d 0 = if d = 0 then 1 else 0 := by simp [g, besselI_at_zero]
  obtain ⟨w, hw, hw0, _, hfail⟩ := recurrence_alone (b := -2) (by norm_num)
  refine ⟨w, hw, hw0, fun d n => ?_, fun heq => hfail ?_⟩
  · exact (ray_coefficients hw hw0 d n).trans (ray_coefficients law h0 d n).symm
  · rw [heq]
    simpa using ray_taylor hw hw0 0 2

end LeanHEP.Topics.StrongCP.Audits.R001_149
