import LeanHEP.Topics.StrongCP.Extensions.T001_95

/-!
# A nonzero momentum in the Euclidean free propagator

For the Fourier convention of Ai:2024cnp, Eq. `S0inst`, the derivative of the plane
wave contributes `-i p_μ`. We evaluate entry (0, 2) of the multiplier at
`p = (1, 0, 0, 0)`, `m = 1` and `α = 0` in the Euclidean basis of T001-95.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_108

open LeanHEP.Topics.StrongCP.Extensions.T001_95

/-- Derivative symbols of the plane wave at unit momentum along coordinate zero. -/
noncomputable def unitMomentumDerivative (μ : Fin 4) : ℂ :=
  if μ = 0 then -Complex.I else 0

/-- With denominator two, the full multiplier has entry (0, 2) equal to one half.
The chiral mass contribution alone has a zero in the same position. -/
theorem unitMomentum_entry :
    (massOpMinus unitMomentumDerivative 1 0) 0 2 / 2 = (1 / 2 : ℂ) ∧
    (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 2 / 2 = 0 := by
  norm_num [massOpMinus, diracSlash, Fin.sum_univ_four, unitMomentumDerivative, tens,
    gammaE, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, smul_eq_mul, Complex.I_sq]

/-- Source of the free multiplier evaluated in the witness. -/
def provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Audits.R001_108.unitMomentum_entry"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 424
    lineEnd := 427
    latexLabel := some "S0inst"
  }
  validityLimits := ["Ai:2024cnp#LIMIT-01"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Audits.R001_108
