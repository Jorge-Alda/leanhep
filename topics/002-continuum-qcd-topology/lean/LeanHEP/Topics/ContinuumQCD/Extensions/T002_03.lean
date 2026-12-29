import LeanHEP.Topics.ContinuumQCD.Defs.Upstream

/-! # Three pairs of bare masses at finite regulator

At each link configuration the six determinant factors in the gauge weight
can be grouped into three squares if the bare masses agree within each pair.
The pairing is a hypothesis on the mass field of the finite regulator.
-/

namespace LeanHEP.Topics.ContinuumQCD.FlavorPairing

open YM YM.Lattice YM.Massive YM.QCD YM.QCD.Lat
open scoped BigOperators

variable {n : Side} (R : Regulator n 6)

/-- Real determinant factor evaluated at the bare mass of flavor `i`. -/
noncomputable def factor (U : Grid n) (i : Flavor 6) : ℝ :=
  (bareD R.t U (R.m i)).det.re

variable (e : Fin 3 × Fin 2 ≃ Flavor 6)
variable (paired : ∀ j : Fin 3, R.m (e (j, 0)) = R.m (e (j, 1)))

include paired in
/-- Reindexing the six flavors exhibits the product as the square of the
product of three representatives, including configurations with a zero factor. -/
theorem product_eq_sq (U : Grid n) :
    (∏ i, factor R U i) = (∏ j : Fin 3, factor R U (e (j, 0))) ^ 2 := by
  calc
    (∏ i, factor R U i) = ∏ p : Fin 3 × Fin 2, factor R U (e p) :=
      (e.prod_comp (factor R U)).symm
    _ = ∏ j : Fin 3, (factor R U (e (j, 0))) ^ 2 := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_two, pow_two]
      simp only [factor, paired j]
    _ = _ := Finset.prod_pow _ _ _

include paired in
/-- The Wilson weight is positive, so the gauge rate has the same zeros as
the product. Under pairing it is positive at all other configurations. -/
theorem gaugeRate_sign (U : Grid n) :
    0 ≤ R.gaugeRate U ∧
    (R.gaugeRate U = 0 ↔ ∃ j : Fin 3, factor R U (e (j, 0)) = 0) := by
  have hrate : R.gaugeRate U =
      Wilson.bare R.β U * (∏ j : Fin 3, factor R U (e (j, 0))) ^ 2 := by
    exact congrArg (Wilson.bare R.β U * ·) (product_eq_sq R e paired U)
  rw [hrate]
  exact ⟨mul_nonneg (Wilson.bare_pos R.β U).le (sq_nonneg _), by
    simp [mul_eq_zero, (Wilson.bare_pos R.β U).ne', Finset.prod_eq_zero_iff]⟩

include e paired in
/-- The real part of the finite partition function is nonnegative under pairing. -/
theorem partition_re_nonneg : 0 ≤ R.Z.re := by
  rw [R.partition, Complex.ofReal_re]
  exact MeasureTheory.integral_nonneg fun U => (gaugeRate_sign R e paired U).1

/-- Reality alone allows a negative product of six abstract factors. -/
theorem exists_negative_real_product : ∃ f : Fin 6 → ℝ, (∏ i, f i) < 0 := by
  use fun i => if i = 0 then -1 else 1
  simp

/-- Source coordinates for the finite regulator, its real determinant factors
and the positive Wilson weight. -/
def sources : LeanProvenance where
  localDecl := ``gaugeRate_sign
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``Regulator.partition },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``bareD },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``realD },
    { moduleName := `YM.Wilson.Law, declaration := ``Wilson.bare_pos }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.FlavorPairing
