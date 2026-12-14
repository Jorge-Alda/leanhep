/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Audits.R001_10
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrating the finite-time correlator (T001-32)
Signed by @philip-soerensen-physics · GPT-6.3-Astra · max

Ai:2025quf, `clearingcomment.tex:L150–164` (EQ-01 and EQ-02).
The stated contact and smooth densities are inputs. The former is integrated against
a Dirac measure, so a closed window counts an atom at either endpoint exactly once.
-/

namespace LeanHEP.Topics.StrongCP.RotorWindow

open MeasureTheory

/-- Integrate the two terms separately, retaining the entire endpoint displacement. -/
noncomputable def integral (m β Δφ τ' a b : ℝ) : ℝ :=
  (∫ _ in Set.Icc a b, rotorContactSusceptibility m ∂Measure.dirac τ') +
  (∫ _ in Set.Icc a b, rotorSmoothTerm m β Δφ)

/-- For the physical parameters m, β > 0 this applies to every subinterval of
[-β/2,β/2] and every insertion time in the full interval. The measure identity
itself only needs ordered endpoints. -/
theorem integral_eq (m β Δφ τ' a b : ℝ) (hab : a ≤ b) :
    integral m β Δφ τ' a b =
      (if τ' ∈ Set.Icc a b then rotorContactSusceptibility m else 0) +
        (b - a) * rotorSmoothTerm m β Δφ := by
  rw [integral, setIntegral_dirac, setIntegral_const, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]

/-- At finite β the full window includes the atom at zero and the contact
coefficient cancels the constant part of the background. -/
theorem full_window (m β Δφ : ℝ) (hm : 0 < m) (hβ : 0 < β) :
    integral m β Δφ 0 (-β / 2) (β / 2) = Δφ ^ 2 / (4 * Real.pi ^ 2 * β) := by
  have hz : (0 : ℝ) ∈ Set.Icc (-β / 2) (β / 2) := ⟨by linarith, by linarith⟩
  rw [integral_eq _ _ _ _ _ _ (by linarith), ite_eq_left hz, show β / 2 - -β / 2 = β by ring]
  exact (Audits.R001_10.r001_10_general_endpoint_offset m hm.ne' Δφ).1 β hβ.ne'

/-- The rightmost quarter is a positive-length subinterval with no atom at zero. -/
theorem right_quarter (m β Δφ : ℝ) (hβ : 0 < β) :
    -β / 2 ≤ β / 4 ∧ β / 4 < β / 2 ∧
    integral m β Δφ 0 (β / 4) (β / 2) = β / 4 * rotorSmoothTerm m β Δφ := by
  refine ⟨by linarith, by linarith, ?_⟩
  have hz : (0 : ℝ) ∉ Set.Icc (β / 4) (β / 2) := fun h => (by linarith [h.1])
  rw [integral_eq _ _ _ _ _ _ (by linarith), ite_eq_right hz, zero_add]
  ring

def provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.RotorWindow.integral_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 157
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def full_window_provenance : ProvenanceRecord :=
  { provenance with
    registryId := "Ai:2025quf#EQ-02"
    leanDecl := "LeanHEP.Topics.StrongCP.RotorWindow.full_window"
    source := { provenance.source with lineStart := 161, lineEnd := 164 } }

end LeanHEP.Topics.StrongCP.RotorWindow
