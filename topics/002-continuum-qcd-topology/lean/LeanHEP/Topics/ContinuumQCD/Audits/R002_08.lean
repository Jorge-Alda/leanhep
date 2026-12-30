/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_08

/-!
# R002-08: Certification witness for T002-08 (off-diagonal axial divergence coefficients)

Audits `LeanHEP.Topics.ContinuumQCD.AxialCoefficients` (`T002_08.lean`):
1. `witnessSignals_masses` and `witnessSignals_off_diagonal_dichotomy`: constructs a concrete
   `witnessSignals : YM.Massive.Signals` with `bMass = ![1, 2, 3, 4, 5, 6]` and a symmetric
   zero-row-sum off-diagonal perturbation `pert` satisfying all six fields of
   `YM.Massive.Signals.Masses`, with `witnessSignals.axial 0 1 = 4 ≠ 3 = witnessSignals.bMass 0 + witnessSignals.bMass 1`
   and `witnessSignals.axial 4 5 = 11 = witnessSignals.bMass 4 + witnessSignals.bMass 5`
   (plus diagonal entry `witnessSignals.axial 0 0 = 0`). Given any `(F : Fields, A : MassFields)`
   satisfying `witnessSignals.PCAC F A`, exercises `AxialCoefficients.pseudo_coeff_iff`,
   `AxialCoefficients.renP_ne_zero`, `AxialCoefficients.renP_coeff_iff`, and
   `AxialCoefficients.mass_sum_on_pseudo_iff` on the mismatched pair `(0, 1)` (where
   `renP ≠ 0`, `4` is the unique complex scalar on `pseudo`, `divergence ≠ 3 • pseudo`, and `3`
   is the unique complex scalar on `renP`), and exercises `AxialCoefficients.renP_ne_zero`,
   `AxialCoefficients.mass_sum_on_pseudo_iff`, and `AxialCoefficients.renP_coeff_iff` on the
   matched pair `(4, 5)` (where `renP ≠ 0`, `divergence = 11 • pseudo`, and `11` is the unique
   complex scalar on `renP`).
2. `zero_axial_renP_collapse`: constructs `zeroAxialSignals : YM.Massive.Signals` with
   `bMass ≡ 1` and `axial ≡ 0`, proving `zeroAxialSignals.renP F A i j = 0` for all `F, A, i, j`,
   so `0 = c • zeroAxialSignals.renP F A i j` holds for every `c : ℂ` (showing that without
   `Signals.Masses`, `renP` can vanish identically and `0 = c • renP` fails to uniquely
   determine `c : ℂ`; conditionally on any `(F, A)` realizing `zeroAxialSignals.PCAC F A` with
   `i ≠ j` — where `pair.trueA` gives `Signals.divergence F (A.axial F i j) = 0`, though
   `R002_08.lean` does not construct a `PCAC` witness — this breaks both
   `AxialCoefficients.renP_ne_zero` and the forward uniqueness direction of
   `AxialCoefficients.renP_coeff_iff`).
3. `zero_mass_sum_renP_collapse_and_pcac_obstruction`: constructs `zeroMassSumSignals : YM.Massive.Signals`
   with `bMass ≡ 0` and `axial ≡ 1`, proving via Lean's totalized real division `1 / 0 = 0` that
   `zeroMassSumSignals.renP F A i j = 0` for all `F, A, i, j`, and that `¬ zeroMassSumSignals.PCAC F A`
   for every `(F : Fields, A : MassFields)`.

- **Reviewed Task:** `T002-08`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_08

open YM.Massive
open LeanHEP.Topics.ContinuumQCD.AxialCoefficients
open scoped BigOperators

/-- Symmetric zero-row-sum off-diagonal perturbation on `Copies = Fin 6`: `+1` on
`(0, 1), (1, 0), (2, 3), (3, 2)`, `-1` on `(0, 2), (2, 0), (1, 3), (3, 1)`, and `0` elsewhere. -/
def pert (i j : Copies) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1
  else 0

/-- Concrete `YM.Massive.Signals` with `bMass i = i + 1` (`1, 2, 3, 4, 5, 6`),
`axial i j = (i + 1) + (j + 1) + pert i j` for `i ≠ j` (`0` for `i = j`), and
`polar i j = (i + 1) - (j + 1)`. -/
def witnessSignals : Signals where
  rg := fun i => (i.val + 1 : ℝ)
  bVector := fun i => (i.val + 1 : ℝ)
  axial := fun i j => if i = j then 0 else ((i.val + 1 : ℝ) + (j.val + 1 : ℝ)) + pert i j
  polar := fun i j => (i.val + 1 : ℝ) - (j.val + 1 : ℝ)
  margin := 1

/-- Degenerate `Signals` with positive `bMass ≡ 1` and vanishing `axial ≡ 0`. -/
def zeroAxialSignals : Signals where
  rg := fun _ => 1
  bVector := fun _ => 1
  axial := fun _ _ => 0
  polar := fun _ _ => 0
  margin := 1

/-- Degenerate `Signals` with vanishing `bMass ≡ 0` and nonzero `axial ≡ 1`. -/
def zeroMassSumSignals : Signals where
  rg := fun _ => 0
  bVector := fun _ => 0
  axial := fun _ _ => 1
  polar := fun _ _ => 0
  margin := 1

theorem pert_row_sum (i : Copies) :
    (∑ j : Copies, if i = j then (0 : ℝ) else pert i j) = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_six, pert]

theorem pert_col_sum (j : Copies) :
    (∑ i : Copies, if i = j then (0 : ℝ) else pert i j) = 0 := by
  fin_cases j <;> simp [Fin.sum_univ_six, pert]

/-- Exact quadratic decomposition of `Signals.loss witnessSignals.axial u` around
`witnessSignals.bMass`. -/
theorem witnessSignals_loss_expand (u : Copies → ℝ) :
    Signals.loss witnessSignals.axial u =
      Signals.loss witnessSignals.axial witnessSignals.bMass +
        ∑ i : Copies, ∑ j : Copies,
          if i = j then (0 : ℝ) else
            ((u i - witnessSignals.bMass i) + (u j - witnessSignals.bMass j)) ^ 2 := by
  set d : Copies → ℝ := fun i => u i - witnessSignals.bMass i
  have hcross1 :
      (∑ i : Copies, ∑ j : Copies, if i = j then (0 : ℝ) else pert i j * d i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hmul :
        (∑ j : Copies, if i = j then (0 : ℝ) else pert i j * d i) =
          (∑ j : Copies, if i = j then (0 : ℝ) else pert i j) * d i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hmul, pert_row_sum i, zero_mul]
  have hcross2 :
      (∑ i : Copies, ∑ j : Copies, if i = j then (0 : ℝ) else pert i j * d j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hmul :
        (∑ i : Copies, if i = j then (0 : ℝ) else pert i j * d j) =
          (∑ i : Copies, if i = j then (0 : ℝ) else pert i j) * d j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hmul, pert_col_sum j, zero_mul]
  have hterm : ∀ i j : Copies,
      (if i = j then (0 : ℝ) else (witnessSignals.axial i j - u i - u j) ^ 2) =
        (if i = j then (0 : ℝ) else
            (witnessSignals.axial i j - witnessSignals.bMass i - witnessSignals.bMass j) ^ 2) +
          (if i = j then (0 : ℝ) else (d i + d j) ^ 2) -
          2 * (if i = j then (0 : ℝ) else pert i j * d i) -
          2 * (if i = j then (0 : ℝ) else pert i j * d j) := by
    intro i j
    split_ifs with hij
    · ring
    · simp only [witnessSignals, Signals.bMass, hij, ↓reduceIte, d]
      ring
  unfold Signals.loss
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcross1, hcross2]
  ring

/-- Non-vacuity witness for `YM.Massive.Signals.Masses`: `witnessSignals` satisfies all
six fields (`fitted`, `unique`, `positive`, `distinct`, `signAxial`, `signPolar`). -/
theorem witnessSignals_masses : witnessSignals.Masses := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [witnessSignals_loss_expand u]
    have hnonneg :
        0 ≤ ∑ i : Copies, ∑ j : Copies,
          if i = j then (0 : ℝ) else
            ((u i - witnessSignals.bMass i) + (u j - witnessSignals.bMass j)) ^ 2 := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact le_refl 0
      · exact sq_nonneg _
    linarith
  · intro u hne
    rw [witnessSignals_loss_expand u]
    set d : Copies → ℝ := fun i => u i - witnessSignals.bMass i
    have hnonneg_ij : ∀ i j : Copies,
        0 ≤ (if i = j then (0 : ℝ) else (d i + d j) ^ 2) := by
      intro i j
      split_ifs
      · exact le_refl 0
      · exact sq_nonneg _
    have hnonneg_sum :
        0 ≤ ∑ i : Copies, ∑ j : Copies, if i = j then (0 : ℝ) else (d i + d j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnonneg_ij i j
    have hpos :
        0 < ∑ i : Copies, ∑ j : Copies, if i = j then (0 : ℝ) else (d i + d j) ^ 2 := by
      refine lt_of_le_of_ne hnonneg_sum (Ne.symm ?_)
      intro hzero
      have hrow : ∀ i : Copies,
          (∑ j : Copies, if i = j then (0 : ℝ) else (d i + d j) ^ 2) = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => hnonneg_ij a b).mp hzero i (Finset.mem_univ i)
      have hentry : ∀ i j : Copies, i ≠ j → d i + d j = 0 := by
        intro i j hij
        have hsq : (if i = j then (0 : ℝ) else (d i + d j) ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnonneg_ij i b).mp
            (hrow i) j (Finset.mem_univ j)
        rw [if_neg hij] at hsq
        exact sq_eq_zero_iff.mp hsq
      have h01 : d 0 + d 1 = 0 := hentry 0 1 (by decide)
      have h02 : d 0 + d 2 = 0 := hentry 0 2 (by decide)
      have h12 : d 1 + d 2 = 0 := hentry 1 2 (by decide)
      have hd0 : d 0 = 0 := by linarith
      have hu_eq : u = witnessSignals.bMass := by
        funext k
        have hdk : d k = 0 := by
          by_cases hk : k = 0
          · simpa [hk] using hd0
          · have hk0 : d k + d 0 = 0 := hentry k 0 hk
            linarith
        exact sub_eq_zero.mp hdk
      exact hne hu_eq
    linarith
  · intro i
    dsimp only [witnessSignals, Signals.bMass]
    positivity
  · intro i j hij
    dsimp only [witnessSignals, Signals.bMass] at hij
    apply Fin.ext
    exact_mod_cast add_right_cancel hij
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [witnessSignals, pert] <;> norm_num
  · intro i j hij
    dsimp only [witnessSignals, Signals.bMass]
    have hne : (i.val + 1 : ℝ) - (j.val + 1 : ℝ) ≠ 0 := by
      intro h0
      have heq : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 := sub_eq_zero.mp h0
      exact hij (Fin.ext (by exact_mod_cast add_right_cancel heq))
    exact mul_self_pos.mpr hne

/-- Concrete off-diagonal dichotomy and diagonal check for `witnessSignals`:
1. `witnessSignals.Masses` holds, `witnessSignals.axial 0 1 = 4`,
   `witnessSignals.bMass 0 + witnessSignals.bMass 1 = 3`, `witnessSignals.axial 4 5 = 11`,
   `witnessSignals.bMass 4 + witnessSignals.bMass 5 = 11`, and `witnessSignals.axial 0 0 = 0`.
2. For any `F : Fields` and `A : MassFields` satisfying `witnessSignals.PCAC F A`:
   - at `(0, 1)`, `renP ≠ 0`, the unique complex scalar on `A.pseudo` is `4` (so `3 • A.pseudo` fails),
     while the unique complex scalar on `renP` is `3`;
   - at `(4, 5)`, `renP ≠ 0`, `divergence = 11 • A.pseudo`, and `11` is the unique complex scalar on `renP`. -/
theorem witnessSignals_off_diagonal_dichotomy :
    witnessSignals.Masses ∧
    witnessSignals.axial 0 1 = 4 ∧
    witnessSignals.bMass 0 + witnessSignals.bMass 1 = 3 ∧
    witnessSignals.axial 4 5 = 11 ∧
    witnessSignals.bMass 4 + witnessSignals.bMass 5 = 11 ∧
    witnessSignals.axial 0 0 = 0 ∧
    (∀ (F : Fields) (A : MassFields), witnessSignals.PCAC F A →
      witnessSignals.renP F A 0 1 ≠ 0 ∧
      (∀ c : ℂ, Signals.divergence F (A.axial F 0 1) = c • A.pseudo F 0 1 ↔ c = (4 : ℂ)) ∧
      Signals.divergence F (A.axial F 0 1) ≠ (3 : ℂ) • A.pseudo F 0 1 ∧
      (∀ c : ℂ, Signals.divergence F (A.axial F 0 1) = c • witnessSignals.renP F A 0 1 ↔ c = (3 : ℂ)) ∧
      witnessSignals.renP F A 4 5 ≠ 0 ∧
      Signals.divergence F (A.axial F 4 5) = (11 : ℂ) • A.pseudo F 4 5 ∧
      (∀ c : ℂ, Signals.divergence F (A.axial F 4 5) = c • witnessSignals.renP F A 4 5 ↔ c = (11 : ℂ))) := by
  have hm := witnessSignals_masses
  have h01_ax : witnessSignals.axial 0 1 = 4 := by
    simp [witnessSignals, pert]
    norm_num
  have h01_sum : witnessSignals.bMass 0 + witnessSignals.bMass 1 = 3 := by
    simp [witnessSignals, Signals.bMass]
    norm_num
  have h45_ax : witnessSignals.axial 4 5 = 11 := by
    simp [witnessSignals, pert]
    norm_num
  have h45_sum : witnessSignals.bMass 4 + witnessSignals.bMass 5 = 11 := by
    simp [witnessSignals, Signals.bMass]
    norm_num
  have h00_ax : witnessSignals.axial 0 0 = 0 := by
    simp [witnessSignals]
  refine ⟨hm, h01_ax, h01_sum, h45_ax, h45_sum, h00_ax, ?_⟩
  intro F A hpcac
  have h01 : (0 : Copies) ≠ 1 := by decide
  have h45 : (4 : Copies) ≠ 5 := by decide
  refine ⟨renP_ne_zero hpcac hm h01, ?_, ?_, ?_, renP_ne_zero hpcac hm h45, ?_, ?_⟩
  · intro c
    simpa [h01_ax] using pseudo_coeff_iff hpcac h01 c
  · intro heq
    have h1 : witnessSignals.bMass 0 + witnessSignals.bMass 1 = witnessSignals.axial 0 1 :=
      (mass_sum_on_pseudo_iff hpcac h01).mp (by simpa [h01_sum] using heq)
    linarith
  · intro c
    simpa [h01_sum] using renP_coeff_iff hpcac hm h01 c
  · exact (mass_sum_on_pseudo_iff hpcac h45).mpr (by linarith) |> fun h => by
      simpa [h45_sum] using h
  · intro c
    simpa [h45_sum] using renP_coeff_iff hpcac hm h45 c

/-- Zero-numerator boundary check (dropping `Signals.Masses`): for `zeroAxialSignals`,
`renP` vanishes identically for every `F, A, i, j`, so any equation `0 = c • renP` fails
to uniquely determine `c : ℂ` (holding for both `c = 0` and `c = 2`). -/
theorem zero_axial_renP_collapse (F : Fields) (A : MassFields) (i j : Copies) :
    zeroAxialSignals.renP F A i j = 0 ∧
    (∀ c : ℂ, (0 : F.W) = c • zeroAxialSignals.renP F A i j) ∧
    ((0 : F.W) = (0 : ℂ) • zeroAxialSignals.renP F A i j ∧
      (0 : F.W) = (2 : ℂ) • zeroAxialSignals.renP F A i j ∧
      (0 : ℂ) ≠ (2 : ℂ)) := by
  have h0 : zeroAxialSignals.renP F A i j = 0 := by
    simp [Signals.renP, zeroAxialSignals, Signals.bMass]
  refine ⟨h0, fun c => by simp [h0], by simp [h0], by simp [h0], by norm_num⟩

/-- Zero-denominator total-division hazard check (`a / 0 = 0` in Lean `ℝ`): for
`zeroMassSumSignals` (`bMass ≡ 0`, `axial ≡ 1`), `renP` vanishes identically via `1 / 0 = 0`,
and `zeroMassSumSignals.PCAC F A` is impossible for every `(F, A)` (because `pair.trueA`
gives `divergence = A.pseudo ≠ 0` while `pair.pcac` gives `divergence = 0 • 0 = 0`). -/
theorem zero_mass_sum_renP_collapse_and_pcac_obstruction (F : Fields) (A : MassFields) :
    (∀ i j : Copies, zeroMassSumSignals.renP F A i j = 0) ∧
    ¬ zeroMassSumSignals.PCAC F A := by
  have h0 : ∀ i j : Copies, zeroMassSumSignals.renP F A i j = 0 := by
    intro i j
    simp [Signals.renP, zeroMassSumSignals, Signals.bMass]
  refine ⟨h0, ?_⟩
  intro hpcac
  have h01 : (0 : Copies) ≠ 1 := by decide
  have pair := hpcac.pairs 0 1 h01
  have hdiv_pseudo : Signals.divergence F (A.axial F 0 1) = A.pseudo F 0 1 := by
    simpa [zeroMassSumSignals] using pair.trueA
  have hdiv_zero : Signals.divergence F (A.axial F 0 1) = 0 := by
    simpa [zeroMassSumSignals, Signals.bMass, h0 0 1] using pair.pcac
  exact pair.pseudo (hdiv_pseudo.symm.trans hdiv_zero)

def reviewSources : LeanProvenance where
  localDecl := ``witnessSignals_off_diagonal_dichotomy
  sources := [
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Copies },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.MassFields },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.MassFields.axial },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.MassFields.pseudo },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Signals },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Signals.loss },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Signals.bMass },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Signals.Masses },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Signals.divergence },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Signals.renP },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Signals.Pair },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Signals.PCAC }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_08
