import LeanHEP.Topics.ContinuumQCD.Defs.Upstream

/-! # Axial divergence for a distinct pair of flavors

The pinned `Signals.PCAC.pairs` supplies the two axial identities for indices
`i ≠ j`. Their coefficients refer to two normalizations of the pseudoscalar.
The singlet axial divergence requires a separate identity.
-/

namespace LeanHEP.Topics.ContinuumQCD.AxialCoefficients

open YM.Massive

variable {s : Signals} {F : Fields} {A : MassFields} {i j : Copies}

/-- Under PCAC, for distinct flavors the divergence determines the coefficient
of the original pseudoscalar uniquely among complex scalars. Its value is the axial signal. -/
theorem pseudo_coeff_iff (h : s.PCAC F A) (hij : i ≠ j) (c : ℂ) :
    Signals.divergence F (A.axial F i j) = c • A.pseudo F i j ↔
      c = (s.axial i j : ℂ) := by
  have pair := h.pairs i j hij
  rw [pair.trueA, smul_left_inj pair.pseudo, eq_comm]

/-- For distinct flavors, PCAC supplies a nonzero pseudoscalar. Under
`Signals.Masses`, the axial signal and the fitted mass sum are positive,
so the rescaling that defines `renP` preserves nonvanishing. -/
theorem renP_ne_zero (h : s.PCAC F A) (m : s.Masses) (hij : i ≠ j) :
    s.renP F A i j ≠ 0 := by
  have hratio := div_pos (m.signAxial i j hij) (add_pos (m.positive i) (m.positive j))
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hratio.ne') (h.pairs i j hij).pseudo

/-- Under PCAC and `Signals.Masses`, for distinct flavors the unique complex
coefficient multiplying the rescaled pseudoscalar is the fitted mass sum. -/
theorem renP_coeff_iff (h : s.PCAC F A) (m : s.Masses) (hij : i ≠ j) (c : ℂ) :
    Signals.divergence F (A.axial F i j) = c • s.renP F A i j ↔
      c = ((s.bMass i + s.bMass j : ℝ) : ℂ) := by
  rw [(h.pairs i j hij).pcac, smul_left_inj (renP_ne_zero h m hij), eq_comm]

/-- Under PCAC, for distinct flavors the fitted mass sum multiplies the original
pseudoscalar in the divergence identity precisely when the axial signal equals that sum. -/
theorem mass_sum_on_pseudo_iff (h : s.PCAC F A) (hij : i ≠ j) :
    Signals.divergence F (A.axial F i j) =
      ((s.bMass i + s.bMass j : ℝ) : ℂ) • A.pseudo F i j ↔
      s.bMass i + s.bMass j = s.axial i j := by
  rw [pseudo_coeff_iff h hij, Complex.ofReal_inj]

/-- Pinned sources for the two normalizations and the positivity hypotheses. -/
def sources : LeanProvenance where
  localDecl := ``pseudo_coeff_iff
  sources :=
    let physics (decl : Lean.Name) : LeanSource :=
      { moduleName := `YM.Massive.Target.Physics, declaration := decl }
    [physics ``Signals.PCAC, physics ``Signals.PCAC.pairs,
     physics ``Signals.Pair, physics ``Signals.Pair.trueA, physics ``Signals.Pair.pseudo,
     physics ``Signals.Pair.pcac, physics ``Signals.divergence,
     physics ``MassFields.axial, physics ``MassFields.pseudo, physics ``Signals.axial,
     physics ``Signals.bMass, physics ``Signals.renP, physics ``Signals.Masses,
     physics ``Signals.Masses.positive, physics ``Signals.Masses.signAxial]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.AxialCoefficients
