import LeanHEP.Topics.StrongCP.Extensions.T001_130

/-!
# Bessel ratios at the two critical powers of the tilt

For Ai:2020ptm#ASSUMP-04 (CPlimits.tex L1219–1224), consider the path
with argument `i x exp(-i ε)` and the common denominator of order zero.
We compare two orders at `ε = 1/x` and test the order-two ratio again at
`ε = 1/x²`. Division has its usual Lean value at a zero of the denominator.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_97
open LeanHEP.Topics.StrongCP.Extensions.T001_130

namespace LeanHEP.Topics.StrongCP.Audits.R001_130

/-- At the inverse-linear tilt the order-two ratio tends to one, whereas
the order-one ratio has no finite complex limit as x tends to infinity. -/
theorem inverse_linear :
    let w := fun x : ℝ => tilted x (x ^ (-1 : ℝ))
    Tendsto (fun x => besselIC 2 (w x) / besselIC 0 (w x)) atTop (𝓝 1) ∧
      ¬ ∃ L : ℂ, Tendsto (fun x => besselIC 1 (w x) / besselIC 0 (w x)) atTop (𝓝 L) := by
  dsimp only
  obtain ⟨ε, h0, h1, he⟩ := power_cut (c := 1) (a := 1) zero_lt_one zero_lt_one
  simp only [one_mul] at he
  have hEven := power_even (c := 1) (a := 1) zero_lt_one zero_lt_one
    (by decide : Even ((2 : ℤ) - 0)) (by decide)
  simp only [one_mul] at hEven
  obtain ⟨L, h⟩ := hEven.mpr (by norm_num)
  have heq : (fun x => besselIC 2 (tilted x (ε x)) / besselIC 0 (tilted x (ε x))) =ᶠ[atTop]
      (fun x : ℝ => besselIC 2 (tilted x (x ^ (-1 : ℝ))) /
        besselIC 0 (tilted x (x ^ (-1 : ℝ)))) :=
    he.mono fun x hx => by dsimp only; rw [hx]
  have hlim := ratio_limit_one h0 h1 ((tendsto_congr' heq).2 h)
  rw [hlim] at h
  refine ⟨h, ?_⟩
  have ho := power_odd (c := 1) (a := 1) zero_lt_one zero_lt_one
    (by decide : Odd ((1 : ℤ) - 0))
  simp only [one_mul] at ho
  exact fun hodd => (lt_irrefl _) (ho.mp hodd)

/-- The order-two ratio with denominator of order zero has no finite
complex limit at the inverse-square tilt. -/
theorem inverse_square :
    ¬ ∃ L : ℂ, Tendsto (fun x : ℝ => besselIC 2 (tilted x (x ^ (-2 : ℝ))) /
      besselIC 0 (tilted x (x ^ (-2 : ℝ)))) atTop (𝓝 L) := by
  have he := power_even (c := 1) (a := 2) zero_lt_one (by norm_num)
    (by decide : Even ((2 : ℤ) - 0)) (by decide)
  simp only [one_mul] at he
  exact fun h => (lt_irrefl _) (he.mp h)

end LeanHEP.Topics.StrongCP.Audits.R001_130
