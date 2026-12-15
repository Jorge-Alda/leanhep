/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_54

/-!
# Adversarial Review Witness for R001-54 (`T001-54`)

Concrete non-vacuity and proper-domain witness on `L²([-1, 1], ℂ)` at `a = Complex.I`:
`hamiltonian` is the resolvent of the discontinuous operator `generator I` on the dense
proper domain `domain`, `charge` commutes with `generator I` on `domain`, the resolvent
image of `sector` is strictly smaller than `sector`, and there exists a nonzero vector in
`domain ∩ sector` mapped by `generator I` into `sector \ domain`.

Signed by `@Jorge-Alda` · `gemini-4-neon` · `medium`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_54

open LeanHEP.Topics.StrongCP.GaussLaw.SpectralExample
open LeanHEP.Topics.StrongCP.GaussLaw.DomainResolvent
open LeanHEP.Topics.StrongCP.GaussLaw.DomainResolvent.Reciprocal

/-- Concrete non-vacuity witness at `a = Complex.I` for the dense proper domain model. -/
theorem witness_unbounded_resolvent_at_I :
    IsResolvent (generator Complex.I) Complex.I hamiltonian ∧
      CommutesOn (generator Complex.I) charge ∧
      ¬ Continuous (generator Complex.I) ∧
      sector.map hamiltonian.toLinearMap < sector ∧
      ∃ f : domain, (f : Space) ≠ 0 ∧ (f : Space) ∈ sector ∧
        generator Complex.I f ∈ sector ∧ generator Complex.I f ∉ domain :=
  ⟨coordinate_resolvent Complex.I,
    generator_commutesOn Complex.I,
    generator_not_continuous Complex.I,
    resolvent_image_strict,
    generator_leaves_domain Complex.I⟩

end LeanHEP.Topics.StrongCP.Audits.R001_54
