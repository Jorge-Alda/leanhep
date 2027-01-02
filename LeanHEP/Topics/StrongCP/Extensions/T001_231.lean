/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_151

/-!
# Eliminating the auxiliary density in the real-mass basis

Benabou:2025viy (arXiv:2510.18951v1), main.tex L487–533, EQ-11 through EQ-13.
Signed by @philip-soerensen-physics, GPT-6.3-Astra, ultra.

Use three diagonal phases x in the real-mass basis of L523. On conjugate
logarithm lifts with traces iP and −iP, P = Σ xᵢ, the printed coupling is
−qP. All terms independent of q can be held fixed in K. The sign of the
static potential is opposite to that of the stationary Lagrangian.

We use the leading quadratic model as input (ASSUMP-06, ASSUMP-07,
LIMIT-05). We do not derive it from QCD or choose a global matrix logarithm.
In particular, minimizing over all real lifts is an explicit choice of
domain. The determinant cosine in EQ-11 is a separate interaction.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_231

open AuxiliaryPhase T001_151 T001_96
noncomputable section

/-- On the diagonal chart, the determinant and its conjugate together
give the negative of the cosine potential in the Lagrangian (L495–499). -/
theorem determinant_term (l f ξ : ℝ) (x : Fin 3 → ℝ) :
    let z := unitPhase (-ξ) * (vacuumMatrix x).det
    |l| * f^4 * (z + star z).re = -detPotential |l| f ξ (∑ i, x i) := by
  dsimp only
  rw [det_vacuumMatrix, ← unitPhase_add, Complex.add_re, Complex.star_def,
    Complex.conj_re, unitPhase_re, neg_add_eq_sub]
  unfold detPotential
  ring

/-- The factor i/2 in L519 fixes the sign on these logarithm lifts. -/
theorem log_term (P q : ℝ) :
    Complex.I / 2 * q * (Complex.I * P - (-Complex.I * P)) = -((q : ℂ) * P) :=
  printed_log P q

/-- Exact stationarity at fixed fields, with D = N_c/(a f²) and t = θ̄.
A nonzero D suffices for stationarity. -/
theorem stationary_iff {D : ℝ} (hD : D ≠ 0) (K t P q : ℝ) :
    HasDerivAt (fun r => K + sector D (-1) P t r) 0 q ↔
      q = (t + P) / (2 * D) := by
  have hd : HasDerivAt (fun r => K + sector D (-1) P t r)
      (2 * D * q + (-1) * P - t) q := by
    unfold sector
    have H := ((((hasDerivAt_id' q).pow 2).const_mul D).add
      (((hasDerivAt_id' q).const_mul (-1)).mul_const P)).sub
        ((hasDerivAt_id' q).const_mul t)
    convert H.const_add K using 1
    ring
  have he := stationary_q hD (-1) P t q
  rw [neg_one_mul, sub_neg_eq_add] at he
  rw [neg_one_mul] at hd
  exact ⟨fun h => he.mp (hd.unique h), fun h => (he.mpr h) ▸ hd⟩

/-- L519–528 at positive coefficients. The square gives the strict minimum
of L in q and its value, keeping the spectator terms in K. -/
theorem eliminate_density {f a N : ℝ} (hf : 0 < f) (ha : 0 < a) (hN : 0 < N)
    (K t P : ℝ) :
    let D := N / (a * f^2)
    let q₀ := a * f^2 / (2*N) * (t + P)
    let L := fun q => K + sector D (-1) P t q
    (∀ q, HasDerivAt L 0 q ↔ q = q₀) ∧
    L q₀ = K - a * f^2 / (4*N) * (t + P)^2 ∧
    ∀ q, q ≠ q₀ → L q₀ < L q := by
  intro D q₀ L
  have hD : 0 < D := by unfold D; positivity
  have hq : (t + P) / (2 * D) = q₀ := by
    unfold D q₀
    field_simp
  have sq (q : ℝ) :
      L q = K - a * f^2 / (4*N) * (t + P)^2 + D * (q - q₀)^2 := by
    unfold L
    rw [complete_square _ _ _ _ _ hD.ne' (by norm_num), neg_one_mul, neg_one_mul,
      sub_neg_eq_add, sub_neg_eq_add, hq]
    unfold D
    field_simp
    ring
  have hv : L q₀ = K - a * f^2 / (4*N) * (t + P)^2 := by simp [sq]
  refine ⟨fun q => (stationary_iff hD.ne' K t P q).trans (by rw [hq]), hv, ?_⟩
  intro q h
  rw [hv, sq q]
  exact lt_add_of_pos_right _ (mul_pos hD (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))

/-- In the coordinate η₁ of L490 the kinetic coefficient is 1/4.
The second difference gives twice the quadratic coefficient for any offset R
(θ̄ plus the background trace) and any displacement y. -/
theorem printed_singlet {f N : ℝ} (hf : 0 < f) (hN : 0 < N) (a R y : ℝ) :
    let u := 1 / (Real.sqrt 3 * f)
    let W := fun s : ℝ => a * f^2 / (4*N) * (R + 3*u*s)^2
    kinetic f (fun _ : Fin 3 => u) = 1/4 ∧
    W y + W (-y) - 2*W 0 = 3*a/(2*N) * y^2 := by
  intro u W
  have hu : u^2 = 1 / (3*f^2) := by
    simp [u, mul_pow, Real.sq_sqrt]
  constructor
  · simp [kinetic, hu]
    field_simp
  · unfold W
    calc
      _ = a * f^2 / (4*N) * (18 * u^2 * y^2) := by ring
      _ = _ := by rw [hu]; field_simp; ring

/-- At alignment with equal masses, the canonical singlet has kinetic
coefficient 1/2 and the anomaly adds 3a/N to its squared mass (L533). -/
theorem canonical_shift {f N : ℝ} (hf : 0 < f) (hN : 0 < N) (a B m : ℝ) :
    let v := fun _ : Fin 3 => speed 3 f
    kinetic f v = 1/2 ∧
    second false (masses f B (fun _ => m)) (a*f^2/(2*N)) 0 0 v =
      2*B*m + 3*a/N := by
  exact ⟨kinetic_unit (by decide : 0 < 3) hf.ne',
    by simpa using physical_mass false (by decide : 0 < 3) hf hN a B m⟩

/-- We choose a lift θ̄ = θ + Σαᵢ for the mass phases α. In the real-mass
basis the minimum over all three field lifts is attained. At every minimum
the stationary density C(θ̄ + Σxᵢ) balances each mass force, C = a f²/(2N).
This statement uses the real-mass coordinates throughout. -/
theorem phase_minimum (A α : Fin 3 → ℝ) {C : ℝ} (hc : 0 < C) (θ : ℝ) :
    let t := θ + ∑ j, α j
    let W := fun x : Fin 3 → ℝ =>
      -(∑ j, A j * Real.cos (x j)) + C / 2 * (t + ∑ j, x j)^2
    (∃ x, W x = energy false A C (-t) ∧ ∀ y, W x ≤ W y) ∧
    ∀ x, (∀ y, W x ≤ W y) → ∀ i, C * (t + ∑ j, x j) = -A i * Real.sin (x i) := by
  intro t W
  have hW : W = V false A C (-t) := by
    funext x
    simp only [W, V, term, Bool.false_eq_true, ite_false]
    ring
  rw [hW]
  obtain ⟨x, e, hx⟩ := realize 0 false A C (-t) (.inr hc.le)
  refine ⟨⟨x, e.symm, hx⟩, ?_⟩
  intro y hy i
  have eq := stationary false A C (-t) y hy i
  simp only [force, Bool.false_eq_true, ite_false] at eq
  linarith

/-- With all lifts allowed, the minimized energy is periodic in the target
t = −θ̄. For positive mass coefficients its curvature at zero is positive.
A vanishing coefficient instead makes the energy constant. -/
theorem phase_response (A : Fin 3 → ℝ) {C : ℝ} (hc : 0 < C) :
    let E := energy false A C
    Function.Periodic E (2 * Real.pi) ∧
    ((∀ i, 0 < A i) → HasDerivAt (deriv E) (C / (1 + C * ∑ i, (A i)⁻¹)) 0 ∧
      0 < C / (1 + C * ∑ i, (A i)⁻¹)) ∧
    (∀ i, A i = 0 → ∀ t u, E t = E u) := by
  refine ⟨energy_period 0 false A C (.inr hc.le), ?_,
    fun i hi t u => zero_mass i false A C t (.inr hc.le) hi u⟩
  intro ha
  have hsum : 0 ≤ ∑ i, (A i)⁻¹ :=
    Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le
  exact ⟨(relaxed false 0 ha hc.le).2.2, by positivity⟩

def determinant_term_provenance : ProvenanceRecord where
  registryId := "Benabou:2025viy#EQ-11"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_231.determinant_term"
  kind := .equation
  source := {
    inspireKey := "Benabou:2025viy"
    arxivEprint := "2510.18951v1"
    file := "main.tex"
    lineStart := 495
    lineEnd := 499
    latexLabel := some "eq:U1A_effective_term"
  }
  assumptions := ["Benabou:2025viy#ASSUMP-04"]
  validityLimits := []
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .ultra
  }

def stationary_iff_provenance : ProvenanceRecord where
  registryId := "Benabou:2025viy#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_231.stationary_iff"
  kind := .equation
  source := {
    inspireKey := "Benabou:2025viy"
    arxivEprint := "2510.18951v1"
    file := "main.tex"
    lineStart := 514
    lineEnd := 523
  }
  assumptions := ["Benabou:2025viy#ASSUMP-06", "Benabou:2025viy#ASSUMP-07"]
  validityLimits := ["Benabou:2025viy#LIMIT-05"]
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .ultra
  }

def eliminate_density_provenance : ProvenanceRecord where
  registryId := "Benabou:2025viy#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_231.eliminate_density"
  kind := .equation
  source := {
    inspireKey := "Benabou:2025viy"
    arxivEprint := "2510.18951v1"
    file := "main.tex"
    lineStart := 523
    lineEnd := 530
    latexLabel := some "eq:correct_chiral_EFT"
  }
  assumptions := ["Benabou:2025viy#ASSUMP-06", "Benabou:2025viy#ASSUMP-07"]
  validityLimits := ["Benabou:2025viy#LIMIT-05"]
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .ultra
  }

end
end LeanHEP.Topics.StrongCP.Extensions.T001_231
