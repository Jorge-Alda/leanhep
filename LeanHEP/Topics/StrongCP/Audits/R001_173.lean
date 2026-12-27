import LeanHEP.Topics.StrongCP.Extensions.T001_173

/-!
# Two checks of the first variation and the ordered square

The negative half-Pauli generators give a nonzero cubic variation on a
constant periodic field. A separate line example detects the effect of
holding the phase derivative fixed inside the ordered square.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_173

open LeanHEP.Topics.StrongCP.Extensions
open T001_152 T001_173 MeasureTheory
open Complex (I)
open scoped Matrix.Norms.Operator Real

noncomputable section

def generator : Fin 3 → Mat :=
  ![pauli (-1/2) 0 0, pauli 0 (-1/2) 0, pauli 0 0 (-1/2)]

def eps (a b c : Fin 3) : ℝ :=
  (if b = a + 1 ∧ c = a + 2 then 1 else 0) -
  (if c = a + 1 ∧ b = a + 2 then 1 else 0)

lemma eps_swap (a b c : Fin 3) : eps a b c = -eps a c b := by
  simp only [eps, neg_sub]

lemma generator_metric (a b : Fin 3) :
    traceCLM 2 (generator a * generator b) = if a = b then 1/2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [generator, traceCLM_apply, Matrix.trace_fin_two, pauli,
      Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  norm_num [Complex.I_sq]

lemma generator_bracket (b c : Fin 3) :
    generator b * generator c - generator c * generator b =
      (I * ((-1 : ℝ) : ℂ)) • colorLift generator (fun a => eps a b c) := by
  ext i j
  fin_cases b <;> fin_cases c <;> fin_cases i <;> fin_cases j <;>
    norm_num [generator, colorLift, eps, Fin.sum_univ_three, pauli,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq]

def axes : ColorField 3 := fun i _ a => if i = a then 1 else 0

lemma axes_pairing (x : Space) :
    componentPair (componentValues axes x)
      (componentMagnetic (-1) eps (componentValues axes x) (componentCurl axes x)) = -3 := by
  have hpd (i j : Fin 3) : pd i (axes j) x = 0 :=
    pd_const i (fun a : Fin 3 => if j = a then (1 : ℝ) else 0) x
  norm_num [componentPair, componentMagnetic, colorDot, componentValues, componentCurl,
    curl, hpd, axes, colorCross, colorProduct, eps, Fin.sum_univ_three]

/-- Varying the constant field along itself tests the negative cubic sign. -/
theorem axes_variation :
    HasDerivAt (fun t : ℝ => componentFunctional (-1) eps
      (fun i x => axes i x + t • axes i x)) (-3 / (8 * π ^ 2)) 0 := by
  have smooth (i) : ContDiff ℝ 1 (axes i) := contDiff_const
  have periodic (i) : Periodic3 (axes i) := fun _ _ => rfl
  have h := componentFunctional_hasDerivAt (traceCLM 2) (traceCLM_comm 2)
    generator generator_metric (-1) eps eps_swap generator_bracket smooth smooth
    (Or.inl ⟨periodic, periodic⟩)
  simpa only [axes_pairing, setIntegral_const, T001_159.volume_real_unit_cube, one_smul] using h

def phaseArg (t : ℝ) : ℂ := (t : ℂ) ^ 2 + t

/-- With g = 2 and c = 3 the shift from t² + t adds 12 to the slope and 6
to the intercept. The original coefficient has slope r and zero intercept. -/
theorem shifted_square (r : ℝ) :
    lineHamiltonian 2 (fun t => ((r : ℂ) + 12) * t + 6) (fun _ => 0)
      (multiplyPhase 3 phaseArg (fun _ => 1)) 0 = (r : ℂ) * I := by
  have ht (t : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
    Complex.ofRealCLM.hasDerivAt
  have hw (t : ℝ) : HasDerivAt phaseArg (2 * (t : ℂ) + 1) t := by
    have h := ((ht t).pow 2).add (ht t)
    norm_num at h
    exact h
  have hp : lineMomentum 2 (fun t => (r : ℂ) * t) (fun _ => 1) =
      fun t : ℝ => -(r : ℂ) * t := by
    funext t
    simp [lineMomentum]
  have hd : HasDerivAt (lineMomentum 2 (fun t => (r : ℂ) * t) (fun _ => 1))
      (-(r : ℂ)) 0 := by
    rw [hp]
    simpa using (ht 0).const_mul (-(r : ℂ))
  have hs : (fun t : ℝ => (r : ℂ) * t + ((2 : ℝ) : ℂ) * ((3 : ℝ) : ℂ) * deriv phaseArg t) =
      fun t : ℝ => ((r : ℂ) + 12) * t + 6 := by
    funext t
    rw [(hw t).deriv]
    push_cast
    ring
  rw [← hs, lineHamiltonian_rephase 2 3 (fun t => (r : ℂ) * t) (fun _ => 0) phaseArg
    (fun _ => 1) (fun t => (hw t).differentiableAt) (differentiable_const _) 0 hd.differentiableAt]
  unfold multiplyPhase lineHamiltonian
  simp only [lineMomentum] at hd ⊢
  rw [hd.deriv]
  simp [phaseArg]
  ring

/-- For b(t) = t, evaluating the shift only at zero gives t + 6 instead
of 13t + 6. With zero potential the Hamiltonians differ at zero. -/
theorem varying_vs_fixed :
    let ψ := multiplyPhase 3 phaseArg (fun _ => 1)
    lineHamiltonian 2 (fun t => 13 * (t : ℂ) + 6) (fun _ => 0) ψ 0 = I ∧
    lineHamiltonian 2 (fun t => (t : ℂ) + 6) (fun _ => 0) ψ 0 = -11 * I := by
  constructor
  · have h := shifted_square 1
    norm_num at h
    exact h
  · have h := shifted_square (-11)
    norm_num at h
    simpa only [neg_mul] using h

end

end LeanHEP.Topics.StrongCP.Audits.R001_173
