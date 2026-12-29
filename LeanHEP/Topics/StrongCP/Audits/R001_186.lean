import LeanHEP.Topics.StrongCP.Extensions.T001_186

/-!
# R001-186. Reflection of the effective shift

Fix the character parameter k = 1/3. Rephasing by exp(−2ia/3) changes
the full-turn multiplier. The twisted interval spectra at b = 2/3 and
b = 0 nevertheless coincide because the effective shifts are opposites.
-/

open LeanHEP.Topics.StrongCP.Extensions.T001_186
open LeanHEP.Topics.StrongCP.Extensions.T001_186.TranslationPhase

namespace LeanHEP.Topics.StrongCP.Audits.R001_186

/-- The full spectrum alone cannot distinguish the two multipliers. -/
theorem reflected_twist :
    phase (1/3 - 2/3) (2 * Real.pi) ≠ phase (1/3) (2 * Real.pi) ∧
    {z | ¬ Spectator.InResolvent (IntervalRealization.Graph (1/3) (2/3)) z} =
    {z | ¬ Spectator.InResolvent (IntervalRealization.Graph (1/3) 0) z} := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (rephase_same_multiplier_iff (1/3) (2/3)).mp h
    have hpos : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hlt : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  · rw [IntervalRealization.spectrum, IntervalRealization.spectrum, equal_ladders_iff]
    exact Or.inr ⟨0, by norm_num⟩

/-- At b = 2/3 and with a free transition phase, 1/18 is an eigenvalue
for integer turns with k = 1/3. For zero endpoint difference it belongs to
the spectrum but is not an eigenvalue. -/
theorem same_energy :
    Spectator.IsEigenvalue
      (Spectator.Amplify (IntervalRealization.Graph (1/3) (2/3))) (1/18) ∧
    ¬ Spectator.InResolvent (Spectator.Amplify (LineRealization.Graph (2/3))) (1/18) ∧
    ¬ Spectator.IsEigenvalue (Spectator.Amplify (LineRealization.Graph (2/3))) (1/18) := by
  refine ⟨?_, ?_, zero_pair_no_eigenvalue _ _⟩
  · change (1/18 : ℂ) ∈ {z | Spectator.IsEigenvalue
      (Spectator.Amplify (IntervalRealization.Graph (1/3) (2/3))) z}
    rw [winding_pair_pointSpectrum]
    exact ⟨0, by norm_num [DiagonalEnergy.quadraticValue]⟩
  · change (1/18 : ℂ) ∈ {z | ¬ Spectator.InResolvent
      (Spectator.Amplify (LineRealization.Graph (2/3))) z}
    rw [zero_pair_spectrum]
    exact ⟨1/18, by norm_num, by norm_num⟩

end LeanHEP.Topics.StrongCP.Audits.R001_186
