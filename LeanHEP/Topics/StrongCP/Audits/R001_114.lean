import LeanHEP.Topics.StrongCP.Extensions.T001_114

/-!
# Winding and sign on the product of the integers with the symmetric group

Independent witnesses for T001-114, signed by arossia94 / gpt-6.2-astra / ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_114

open Extensions.T001_114

abbrev ProductGroup := Multiplicative ℤ × Equiv.Perm (Fin 3)

def winding (g : ProductGroup) : ℤ := g.1.toAdd

theorem winding_add (g h : ProductGroup) :
    winding (g * h) = winding g + winding h := rfl

theorem winding_onto : Function.Surjective winding :=
  fun k => ⟨(Multiplicative.ofAdd k, 1), rfl⟩

noncomputable def signCharacter : ProductGroup →* Circle :=
  s3Phase.comp (MonoidHom.snd _ _)

/-- The sign on the second factor cannot be a character of the integer winding. -/
theorem sign_does_not_factor :
    ¬ ∃ z, signCharacter = windingPhase winding winding_add z := by
  intro h
  have hk := (factor_iff winding winding_add winding_onto signCharacter).mp h
  have hswap := hk (1, Equiv.swap 0 1) rfl
  change s3Phase (Equiv.swap (0 : Fin 3) 1) = 1 at hswap
  rw [s3Phase_swap _ _ (by decide)] at hswap
  exact Circle.neg_ne_self _ hswap

/-- On the same group, winding one detects the parameter of every winding character. -/
theorem winding_one_reads_phase (z : Circle) :
    windingPhase winding winding_add z (Multiplicative.ofAdd 1, 1) = z := by
  change z ^ (1 : ℤ) = z
  exact zpow_one z

end LeanHEP.Topics.StrongCP.Audits.R001_114
