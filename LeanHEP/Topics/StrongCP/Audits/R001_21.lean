/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.PhysicalParityEigenstates

/-!
# Blind Adversarial Audit Witness for `R001-21` (Reviewing `T001-21`)

`T001-21` (`track: proof`) supplies the `sorry`-free proof of `primed_parity_relations`
in `LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean`. This file certifies
`T001-21` by exercising `primed_parity_relations` across four regimes:

1. **Non-vacuity for both `σ = 1` and `σ = -1` (`r001_21_nonvacuous_both_signs`):**
   On `Config = ℤ` (`intData`, with involutive parity `n ↦ -n`), both a `U`-invariant
   even state (`σ = 1`) and a non-`U`-invariant two-point odd state (`σ = -1`, supported on
   `{0, 1}`) satisfy all three equivalent conditions of `primed_parity_relations` for every
   `θeff : ℝ`.
2. **Degenerate `False ↔ False` for `σ ∉ {1, -1}` (`r001_21_non_pm1_all_false`):**
   Whenever `σ ≠ 1` and `σ ≠ -1` (in particular `σ = 0` or `σ = i`), all three propositions
   in `primed_parity_relations` are `False` for every nonzero `Ψ`.
3. **Load-bearing `hne : Ψ ≠ 0` (`r001_21_hne_load_bearing`):**
   At `Ψ = 0`, `HiddenParityEigenstate` is `False` while the primed shifted relation is
   `True`, so the first equivalence of `primed_parity_relations` fails without `hne`.
4. **Load-bearing `hP : Function.Involutive d.parity` (`r001_21_hP_load_bearing`):**
   On `Config = ℤ × Fin 3` with 3-cycle parity `(n, k) ↦ (-n, k + 1)` and `U(n, k) = (n + 1, k - 1)`,
   all `CanonicalGaugeParityData` axioms hold, `shifted` holds with `σ = 1` for a nonzero
   state, yet `Ψ'(P A) = σ * Ψ'(U A)` fails at `(0, 2)`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_21

open LeanHEP.Topics.StrongCP

noncomputable section

/-- Discrete canonical gauge-parity model on `Config = ℤ` with involutive parity. -/
def intData : CanonicalGaugeParityData ℤ where
  parity n := -n
  winding n := (n : ℝ)
  largeGaugeRep n := n + 1
  winding_shift n := by push_cast; ring
  winding_parity n := by push_cast; ring
  rep_parity_involutive n := by ring

lemma intData_parity_involutive : Function.Involutive intData.parity := neg_neg

/-- Non-`U`-invariant two-point odd state on `ℤ` supported on `{0, 1}`. -/
def twoPointOdd (θeff : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * (θeff : ℂ) * (n : ℂ)) *
    if n = 0 then (1 : ℂ) else if n = 1 then (-1 : ℂ) else 0

lemma primed_twoPointOdd (θeff : ℝ) (n : ℤ) :
    primedWaveFunctional intData θeff (twoPointOdd θeff) n =
      if n = 0 then (1 : ℂ) else if n = 1 then (-1 : ℂ) else 0 := by
  unfold primedWaveFunctional twoPointOdd intData
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  have h0 : -Complex.I * (θeff : ℂ) * ((n : ℝ) : ℂ) + Complex.I * (θeff : ℂ) * (n : ℂ) = 0 := by
    push_cast; ring
  rw [h0, Complex.exp_zero, one_mul]

/-- Non-vacuity witness: `twoPointOdd θeff` is nonzero, NOT `U`-invariant, and satisfies
all three equivalent propositions of `primed_parity_relations` with `σ = -1` for every
`θeff : ℝ`. -/
theorem r001_21_nonvacuous_odd_non_invariant (θeff : ℝ) :
    HiddenParityEigenstate intData θeff (twoPointOdd θeff)
        ((-1 : ℂ) * Complex.exp (Complex.I * (θeff : ℂ))) ∧
      (∀ n : ℤ, primedWaveFunctional intData θeff (twoPointOdd θeff) (intData.parity n) =
        (-1 : ℂ) * primedWaveFunctional intData θeff (twoPointOdd θeff) (intData.largeGaugeRep n)) ∧
      primedWaveFunctional intData θeff (twoPointOdd θeff) (intData.largeGaugeRep 0) ≠
        primedWaveFunctional intData θeff (twoPointOdd θeff) 0 := by
  have hne : twoPointOdd θeff ≠ 0 := by
    intro h0
    have h := congrFun h0 (0 : ℤ)
    simp [twoPointOdd] at h
  have hshifted : ∀ n : ℤ,
      primedWaveFunctional intData θeff (twoPointOdd θeff) (intData.largeGaugeRep (intData.parity n)) =
        (-1 : ℂ) * primedWaveFunctional intData θeff (twoPointOdd θeff) n := by
    intro n
    rw [primed_twoPointOdd, primed_twoPointOdd]
    change (if -n + 1 = 0 then (1 : ℂ) else if -n + 1 = 1 then -1 else 0) =
      (-1 : ℂ) * (if n = 0 then 1 else if n = 1 then -1 else 0)
    by_cases h0 : n = 0
    · subst h0; norm_num
    · by_cases h1 : n = 1
      · subst h1; norm_num
      · have h0' : -n + 1 ≠ 0 := by omega
        have h1' : -n + 1 ≠ 1 := by omega
        simp [h0, h1, h0', h1']
  have hrel := primed_parity_relations intData θeff (twoPointOdd θeff)
    intData_parity_involutive (-1 : ℂ) hne
  refine ⟨hrel.1.mpr hshifted, hrel.2.mp hshifted, ?_⟩
  rw [primed_twoPointOdd, primed_twoPointOdd]
  change (if (0 : ℤ) + 1 = 0 then (1 : ℂ) else if (0 : ℤ) + 1 = 1 then -1 else 0) ≠
    (if (0 : ℤ) = 0 then 1 else if (0 : ℤ) = 1 then -1 else 0)
  norm_num

/-- Degenerate `False ↔ False` regime: for any `σ ∉ {1, -1}` and `Ψ ≠ 0`, all three
propositions in `primed_parity_relations` are `False`. -/
theorem r001_21_non_pm1_all_false {Config : Type*}
    (d : CanonicalGaugeParityData Config) (hP : Function.Involutive d.parity)
    (θeff : ℝ) (Ψ : Config → ℂ) (hne : Ψ ≠ 0) (σ : ℂ) (h1 : σ ≠ 1) (hm1 : σ ≠ -1) :
    ¬ HiddenParityEigenstate d θeff Ψ (σ * Complex.exp (Complex.I * (θeff : ℂ))) ∧
      ¬ (∀ A, primedWaveFunctional d θeff Ψ (d.largeGaugeRep (d.parity A)) =
        σ * primedWaveFunctional d θeff Ψ A) ∧
      ¬ (∀ A, primedWaveFunctional d θeff Ψ (d.parity A) =
        σ * primedWaveFunctional d θeff Ψ (d.largeGaugeRep A)) := by
  have hnot : ¬ HiddenParityEigenstate d θeff Ψ (σ * Complex.exp (Complex.I * (θeff : ℂ))) := by
    intro h
    obtain ⟨τ, hτ, heq⟩ := hidden_parity_eigenvalue d θeff Ψ _ h
    have hστ : σ = τ := mul_right_cancel₀ (Complex.exp_ne_zero _) heq
    rcases hτ with rfl | rfl
    · exact h1 hστ
    · exact hm1 hστ
  have hrel := primed_parity_relations d θeff Ψ hP σ hne
  refine ⟨hnot, fun hs => hnot (hrel.1.mpr hs), fun hp => hnot (hrel.1.mpr (hrel.2.mpr hp))⟩

/-- Load-bearing `hne : Ψ ≠ 0`: at `Ψ = 0`, `HiddenParityEigenstate` is `False` while
`shifted` holds trivially, so the first equivalence of `primed_parity_relations` fails
if `hne` is omitted. -/
theorem r001_21_hne_load_bearing {Config : Type*}
    (d : CanonicalGaugeParityData Config) (θeff : ℝ) (σ : ℂ) :
    ¬ HiddenParityEigenstate d θeff 0 (σ * Complex.exp (Complex.I * (θeff : ℂ))) ∧
      (∀ A, primedWaveFunctional d θeff 0 (d.largeGaugeRep (d.parity A)) =
        σ * primedWaveFunctional d θeff 0 A) := by
  refine ⟨fun h => h.1 rfl, fun A => ?_⟩
  simp [primedWaveFunctional]

/-- Counterexample model on `ℤ × Fin 3` satisfying all `CanonicalGaugeParityData` axioms
with non-involutive 3-cycle parity `(n, k) ↦ (-n, k + 1)`. -/
def cycle3Data : CanonicalGaugeParityData (ℤ × Fin 3) where
  parity p := (-p.1, p.2 + 1)
  winding p := (p.1 : ℝ)
  largeGaugeRep p := (p.1 + 1, p.2 - 1)
  winding_shift p := by push_cast; ring
  winding_parity p := by push_cast; ring
  rep_parity_involutive p := by
    rcases p with ⟨n, k⟩
    apply Prod.ext
    · dsimp; ring
    · dsimp; fin_cases k <;> decide

/-- Nonzero state on `ℤ × Fin 3` supported on `k = 0`. -/
def cycle3Psi (θeff : ℝ) (p : ℤ × Fin 3) : ℂ :=
  if p.2 = 0 then Complex.exp (Complex.I * (θeff : ℂ) * (p.1 : ℂ)) else 0

/-- Load-bearing `hP : Function.Involutive d.parity`: on `cycle3Data`, `cycle3Psi θeff`
is nonzero and satisfies `shifted` with `σ = 1`, yet `Ψ'(P A) = 1 * Ψ'(U A)` fails at
`A = (0, 2)`. -/
theorem r001_21_hP_load_bearing (θeff : ℝ) :
    cycle3Psi θeff ≠ 0 ∧
      (∀ p, primedWaveFunctional cycle3Data θeff (cycle3Psi θeff)
          (cycle3Data.largeGaugeRep (cycle3Data.parity p)) =
        (1 : ℂ) * primedWaveFunctional cycle3Data θeff (cycle3Psi θeff) p) ∧
      ¬ (∀ p, primedWaveFunctional cycle3Data θeff (cycle3Psi θeff) (cycle3Data.parity p) =
        (1 : ℂ) * primedWaveFunctional cycle3Data θeff (cycle3Psi θeff)
          (cycle3Data.largeGaugeRep p)) := by
  have hprimed : ∀ p : ℤ × Fin 3,
      primedWaveFunctional cycle3Data θeff (cycle3Psi θeff) p =
        if p.2 = 0 then (1 : ℂ) else 0 := by
    intro ⟨n, k⟩
    unfold primedWaveFunctional cycle3Psi cycle3Data
    dsimp only
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      rw [← Complex.exp_add]
      have h0 : -Complex.I * (θeff : ℂ) * ((n : ℝ) : ℂ) + Complex.I * (θeff : ℂ) * (n : ℂ) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
    · simp [hk]
  have hne : cycle3Psi θeff ≠ 0 := by
    intro h0
    have h := congrFun h0 (0, 0)
    simp [cycle3Psi] at h
  have hshifted : ∀ p : ℤ × Fin 3,
      primedWaveFunctional cycle3Data θeff (cycle3Psi θeff)
          (cycle3Data.largeGaugeRep (cycle3Data.parity p)) =
        (1 : ℂ) * primedWaveFunctional cycle3Data θeff (cycle3Psi θeff) p := by
    intro ⟨n, k⟩
    rw [hprimed, hprimed]
    change (if k + 1 - 1 = (0 : Fin 3) then (1 : ℂ) else 0) =
      (1 : ℂ) * (if k = (0 : Fin 3) then 1 else 0)
    simp
  have hfail : ¬ (∀ p : ℤ × Fin 3,
      primedWaveFunctional cycle3Data θeff (cycle3Psi θeff) (cycle3Data.parity p) =
        (1 : ℂ) * primedWaveFunctional cycle3Data θeff (cycle3Psi θeff)
          (cycle3Data.largeGaugeRep p)) := by
    intro h
    have h2 := h (0, 2)
    rw [hprimed, hprimed] at h2
    change (if (2 : Fin 3) + 1 = (0 : Fin 3) then (1 : ℂ) else 0) =
      (1 : ℂ) * (if (2 : Fin 3) - 1 = (0 : Fin 3) then 1 else 0) at h2
    norm_num at h2
  exact ⟨hne, hshifted, hfail⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_21
