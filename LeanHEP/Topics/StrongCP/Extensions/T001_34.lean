/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# U(1)_A spurion covariance of the determinant phase `ξ` (`T001-34`)

`Ai:2025quf` (`clearingcomment.tex`) writes the anomalous determinant terms
of the chiral Lagrangian as
`|λ| e^{-iξ} f_π⁴ det U + |λ| e^{iξ} f_π⁴ det U†` (`#EQ-04`, L180-L182). It
lists two spurion-allowed assignments of `ξ` in three bases: `{0, -θ̄}` with
`θ` rotated into `M` (`#EQ-05`, L184-L189), `{θ, -ᾱ}` in a general basis
(`#EQ-09`, L232-L241), and `{θ̄, 0}` with `M` real (`#EQ-10`, L243-L248).
Here `θ̄ = θ + ᾱ`, and the spurious axial rotation by `β` with `N_f`
flavours acts as `θ ↦ θ + 2N_fβ`, `M ↦ e^{-2iβ} M` (`#ASSUMP-03`,
L228-L230), so `ᾱ ↦ ᾱ - 2N_fβ`.

For `N_f ≠ 0`, with `ξ` a real function of the real pair `(θ, ᾱ)`:

1. **Classification.** `ξ` is covariant (`ξ ↦ ξ + 2N_fβ`) iff
   `ξ(θ, ᾱ) = -ᾱ + h(θ + ᾱ)` for some function `h`, equivalently
   `ξ(θ, ᾱ) = θ + g(θ̄)` (`spurionCovariant_iff`,
   `spurionCovariant_iff_theta_form`). Invariant functions are exactly the functions
   of `θ̄` (`spurionInvariant_iff`), and two covariant assignments differ
   by an invariant (`SpurionCovariant.sub_invariant`). So spurion
   covariance leaves an arbitrary function of `θ̄` undetermined and does
   not fix `ξ`. Both printed options `θ` and `-ᾱ` are covariant
   (`theta_covariant`, `negAlpha_covariant`), and they are different
   functions (`theta_ne_negAlpha`). Among affine assignments
   `a θ + b ᾱ + k`, covariance holds iff `a - b = 1`
   (`affine_covariant_iff`). This is the two-parameter family
   `θ - t θ̄ + k` (`t, k ∈ ℝ`), which contains both options
   (`t = 0` and `t = 1`, with `k = 0`).
2. **Basis changes.** The rotation by `β = ᾱ/(2N_f)` sends `(θ, ᾱ)` to the
   real-mass point `(θ̄, 0)`, and the rotation by `β = -θ/(2N_f)` sends it
   to the rotated-mass point `(0, θ̄)` (`real_mass_basis`,
   `rotated_mass_basis`). For any covariant `ξ`, the value at these points is
   `ξ + ᾱ` and `ξ - θ` respectively (`SpurionCovariant.at_real_mass`,
   `SpurionCovariant.at_rotated_mass`). For the two options this gives
   `{θ̄, 0}` and `{0, -θ̄}`, in the same order as `{θ, -ᾱ}`
   (`options_at_real_mass`, `options_at_rotated_mass`). These match
   `#EQ-10` and `#EQ-05`. The combination `ξ + ᾱ` is invariant
   (`covariant_iff_add_alpha_invariant`). It equals `θ̄` for the option
   `θ` and `0` for the option `-ᾱ` (`options_invariant_phase`).
3. **Consistency with `#EQ-04`.** For an `N_f × N_f` complex `U` with
   `U ↦ e^{2iβ} U`, `det U ↦ e^{2iN_fβ} det U` (`det_phase_rotate`). The
   term `e^{-iξ} det U` is then invariant when `ξ ↦ ξ + 2N_fβ`
   (`det_term_invariant`). Conversely, for one `U` with `det U ≠ 0`,
   invariance forces `ξ' = ξ + 2N_fβ + 2πm` for some integer `m`
   (`det_term_phase_forced`). For real `|λ|`, `ξ` and `f_π`, the `det U†`
   term is the complex conjugate of the `det U` term (`det_terms_conj`).
   `Tr(M U)` is invariant under `M ↦ e^{-2iβ} M`, `U ↦ e^{2iβ} U`
   (`mass_term_invariant`), and so is the full L175 mass term
   `Tr(M U + U† M†)` (`mass_term_full_invariant`).

**Scope honesty.** `ξ` is modelled as a real-valued function of real
`(θ, ᾱ)`, with no reduction modulo `2π` in part 1. The covariance law
`ξ ↦ ξ + 2N_fβ` is the one the task specifies. It is also the one that
keeps the `#EQ-04` determinant term invariant under `U ↦ e^{2iβ} U`. The
same `U ↦ e^{2iβ} U`, together with `M ↦ e^{-2iβ} M`, leaves the L175 mass
term `Tr(MU + U†M†)` invariant (`mass_term_full_invariant`). Nothing here decides
which option is physically correct, which the paper settles by matching
to QCD correlators (L249). The large-`N_c` Lagrangian at L225 and its
log-term sign (`ANOM-001-05`) are not formalized.

- **Inspire Key:** `Ai:2025quf` (`arXiv:2511.04216v1`)
- **LaTeX Source:** `clearingcomment.tex:L180-L248` (`Ai:2025quf#EQ-04`,
  `#EQ-05`, `#EQ-09`, `#EQ-10`, `#ASSUMP-03`)
- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.SpurionPhases

/-- Covariance of `ξ(θ, ᾱ)` under the spurious axial rotation by `β` with
`Nf` flavours: `θ ↦ θ + 2Nfβ`, `ᾱ ↦ ᾱ - 2Nfβ`, `ξ ↦ ξ + 2Nfβ`. -/
def SpurionCovariant (Nf : ℕ) (ξ : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ α β : ℝ, ξ (θ + 2 * Nf * β) (α - 2 * Nf * β) = ξ θ α + 2 * Nf * β

/-- Invariance of `f(θ, ᾱ)` under the same rotation. -/
def SpurionInvariant (Nf : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ α β : ℝ, f (θ + 2 * Nf * β) (α - 2 * Nf * β) = f θ α

/-- With `Nf ≠ 0`, the rotation by `c / (2 Nf)` shifts by exactly `c`. -/
theorem two_mul_Nf_mul_div {Nf : ℕ} (hN : Nf ≠ 0) (c : ℝ) :
    2 * (Nf : ℝ) * (c / (2 * Nf)) = c := by
  have : (2 * (Nf : ℝ)) ≠ 0 := by positivity
  field_simp

/-- **Classification of covariant assignments.** -/
theorem spurionCovariant_iff {Nf : ℕ} (hN : Nf ≠ 0) (ξ : ℝ → ℝ → ℝ) :
    SpurionCovariant Nf ξ ↔ ∃ h : ℝ → ℝ, ∀ θ α : ℝ, ξ θ α = -α + h (θ + α) := by
  constructor
  · intro hξ
    refine ⟨fun s => ξ s 0, fun θ α => ?_⟩
    have := hξ θ α (α / (2 * Nf))
    rw [two_mul_Nf_mul_div hN, sub_self] at this
    simp only
    linarith
  · rintro ⟨h, hh⟩ θ α β
    rw [hh, hh]
    ring_nf

/-- Equivalent form: `ξ(θ, ᾱ) = θ + g(θ + ᾱ)`. -/
theorem spurionCovariant_iff_theta_form {Nf : ℕ} (hN : Nf ≠ 0) (ξ : ℝ → ℝ → ℝ) :
    SpurionCovariant Nf ξ ↔ ∃ g : ℝ → ℝ, ∀ θ α : ℝ, ξ θ α = θ + g (θ + α) := by
  rw [spurionCovariant_iff hN]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨fun s => h s - s, fun θ α => by rw [hh]; ring⟩
  · rintro ⟨g, hg⟩
    exact ⟨fun s => s + g s, fun θ α => by rw [hg]; ring⟩

/-- **Classification of invariants:** exactly the functions of `θ̄ = θ + ᾱ`. -/
theorem spurionInvariant_iff {Nf : ℕ} (hN : Nf ≠ 0) (f : ℝ → ℝ → ℝ) :
    SpurionInvariant Nf f ↔ ∃ F : ℝ → ℝ, ∀ θ α : ℝ, f θ α = F (θ + α) := by
  constructor
  · intro hf
    refine ⟨fun s => f s 0, fun θ α => ?_⟩
    have := hf θ α (α / (2 * Nf))
    rw [two_mul_Nf_mul_div hN, sub_self] at this
    exact this.symm
  · rintro ⟨F, hF⟩ θ α β
    rw [hF, hF]
    ring_nf

/-- Two covariant assignments differ by an invariant. -/
theorem SpurionCovariant.sub_invariant {Nf : ℕ} {ξ₁ ξ₂ : ℝ → ℝ → ℝ}
    (h₁ : SpurionCovariant Nf ξ₁) (h₂ : SpurionCovariant Nf ξ₂) :
    SpurionInvariant Nf (fun θ α => ξ₁ θ α - ξ₂ θ α) := by
  intro θ α β
  simp only
  rw [h₁, h₂]
  ring

/-- `ξ` is covariant iff `ξ + ᾱ` is invariant. -/
theorem covariant_iff_add_alpha_invariant (Nf : ℕ) (ξ : ℝ → ℝ → ℝ) :
    SpurionCovariant Nf ξ ↔ SpurionInvariant Nf (fun θ α => ξ θ α + α) := by
  constructor
  · intro h θ α β
    simp only
    rw [h]
    ring
  · intro h θ α β
    have := h θ α β
    simp only at this
    linarith

/-- The option `ξ = θ` is covariant. -/
theorem theta_covariant (Nf : ℕ) : SpurionCovariant Nf (fun θ _ => θ) := by
  intro θ α β
  rfl

/-- The option `ξ = -ᾱ` is covariant. -/
theorem negAlpha_covariant (Nf : ℕ) : SpurionCovariant Nf (fun _ α => -α) := by
  intro θ α β
  ring

/-- The two options are different functions (they differ by `θ̄`). -/
theorem theta_ne_negAlpha :
    (fun (θ : ℝ) (_ : ℝ) => θ) ≠ (fun (_ : ℝ) (α : ℝ) => -α) := by
  intro h
  have := congrFun (congrFun h 1) 0
  norm_num at this

/-- The two options differ by exactly `θ̄ = θ + ᾱ`. -/
theorem options_differ_by_thetaBar (θ α : ℝ) : θ - (-α) = θ + α := by ring

/-- **Affine assignments.** `a θ + b ᾱ + k` is covariant iff `a - b = 1`. -/
theorem affine_covariant_iff {Nf : ℕ} (hN : Nf ≠ 0) (a b k : ℝ) :
    SpurionCovariant Nf (fun θ α => a * θ + b * α + k) ↔ a - b = 1 := by
  constructor
  · intro h
    have := h 0 0 (1 / (2 * Nf))
    rw [two_mul_Nf_mul_div hN] at this
    linarith
  · intro hab θ α β
    have ha : a = 1 + b := by linarith
    subst ha
    ring

/-- The rotation by `β = ᾱ / (2Nf)` reaches the real-mass basis `(θ̄, 0)`. -/
theorem real_mass_basis {Nf : ℕ} (hN : Nf ≠ 0) (θ α : ℝ) :
    (θ + 2 * Nf * (α / (2 * Nf)), α - 2 * Nf * (α / (2 * Nf))) = (θ + α, 0) := by
  rw [two_mul_Nf_mul_div hN, sub_self]

/-- The rotation by `β = -θ / (2Nf)` reaches the rotated-mass basis
`(0, θ̄)`. -/
theorem rotated_mass_basis {Nf : ℕ} (hN : Nf ≠ 0) (θ α : ℝ) :
    (θ + 2 * Nf * (-θ / (2 * Nf)), α - 2 * Nf * (-θ / (2 * Nf))) = (0, θ + α) := by
  rw [two_mul_Nf_mul_div hN]
  ext
  · ring
  · simp only
    ring

/-- A covariant `ξ` at the real-mass point equals `ξ + ᾱ`. -/
theorem SpurionCovariant.at_real_mass {Nf : ℕ} (hN : Nf ≠ 0) {ξ : ℝ → ℝ → ℝ}
    (h : SpurionCovariant Nf ξ) (θ α : ℝ) : ξ (θ + α) 0 = ξ θ α + α := by
  have := h θ α (α / (2 * Nf))
  rwa [two_mul_Nf_mul_div hN, sub_self] at this

/-- A covariant `ξ` at the rotated-mass point equals `ξ - θ`. -/
theorem SpurionCovariant.at_rotated_mass {Nf : ℕ} (hN : Nf ≠ 0) {ξ : ℝ → ℝ → ℝ}
    (h : SpurionCovariant Nf ξ) (θ α : ℝ) : ξ 0 (θ + α) = ξ θ α - θ := by
  have := h θ α (-θ / (2 * Nf))
  rw [two_mul_Nf_mul_div hN] at this
  have e1 : θ + -θ = 0 := by ring
  have e2 : α - -θ = θ + α := by ring
  rw [e1, e2] at this
  linarith

/-- **`#EQ-10` from `#EQ-09`.** At the real-mass point `(θ̄, 0)`, the options
`θ` and `-ᾱ` take the values `θ̄` and `0`. -/
theorem options_at_real_mass (θ α : ℝ) :
    (fun (θ' : ℝ) (_ : ℝ) => θ') (θ + α) 0 = θ + α ∧
      (fun (_ : ℝ) (α' : ℝ) => -α') (θ + α) 0 = 0 := by
  simp

/-- **`#EQ-05` from `#EQ-09`.** At the rotated-mass point `(0, θ̄)`, the
options `θ` and `-ᾱ` take the values `0` and `-θ̄`. -/
theorem options_at_rotated_mass (θ α : ℝ) :
    (fun (θ' : ℝ) (_ : ℝ) => θ') 0 (θ + α) = 0 ∧
      (fun (_ : ℝ) (α' : ℝ) => -α') 0 (θ + α) = -(θ + α) := by
  simp

/-- The invariant `ξ + ᾱ` equals `θ̄` for the option `θ` and `0` for the
option `-ᾱ`. -/
theorem options_invariant_phase (θ α : ℝ) :
    (fun (θ' : ℝ) (_ : ℝ) => θ') θ α + α = θ + α ∧
      (fun (_ : ℝ) (α' : ℝ) => -α') θ α + α = 0 := by
  simp

open Complex Matrix

/-- `det (e^{2iβ} U) = e^{2iNfβ} det U` for an `Nf × Nf` complex matrix. -/
theorem det_phase_rotate (Nf : ℕ) (β : ℝ) (U : Matrix (Fin Nf) (Fin Nf) ℂ) :
    (exp (2 * I * β) • U).det = exp (2 * I * (Nf * β : ℝ)) * U.det := by
  rw [det_smul, Fintype.card_fin, ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- **`#EQ-04` determinant term is invariant** when `U ↦ e^{2iβ} U` and
`ξ ↦ ξ + 2Nfβ`. -/
theorem det_term_invariant (Nf : ℕ) (β ξ : ℝ) (U : Matrix (Fin Nf) (Fin Nf) ℂ) :
    exp (-(I * ((ξ + 2 * Nf * β : ℝ) : ℂ))) * (exp (2 * I * β) • U).det =
      exp (-(I * (ξ : ℂ))) * U.det := by
  rw [det_phase_rotate, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The covariance law is forced modulo `2π`.** If
`e^{-iξ'} det(e^{2iβ} U) = e^{-iξ} det U` for one `U` with `det U ≠ 0`, then
`ξ' = ξ + 2Nfβ + 2πm` for some integer `m`. -/
theorem det_term_phase_forced (Nf : ℕ) (β ξ ξ' : ℝ) (U : Matrix (Fin Nf) (Fin Nf) ℂ)
    (hU : U.det ≠ 0)
    (h : exp (-(I * (ξ' : ℂ))) * (exp (2 * I * β) • U).det = exp (-(I * (ξ : ℂ))) * U.det) :
    ∃ m : ℤ, ξ' = ξ + 2 * Nf * β + 2 * Real.pi * m := by
  rw [det_phase_rotate, ← mul_assoc, ← Complex.exp_add] at h
  have h2 := mul_right_cancel₀ hU h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
  refine ⟨-m, ?_⟩
  have him := congrArg Complex.im hm
  simp [Complex.mul_im] at him
  push_cast
  linarith

/-- **Hermiticity of `#EQ-04`.** For real `|λ|`, `ξ` and `f_π`, the `det U†`
term is the complex conjugate of the `det U` term. -/
theorem det_terms_conj (Nf : ℕ) (lam ξ f : ℝ) (U : Matrix (Fin Nf) (Fin Nf) ℂ) :
    (lam : ℂ) * exp (I * ξ) * (f : ℂ) ^ 4 * Uᴴ.det =
      star ((lam : ℂ) * exp (-(I * ξ)) * (f : ℂ) ^ 4 * U.det) := by
  rw [det_conjTranspose]
  simp only [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
    map_neg, map_mul, Complex.conj_I]
  ring_nf

/-- **Mass term invariance.** `Tr((e^{-2iβ} M)(e^{2iβ} U)) = Tr(M U)`. -/
theorem mass_term_invariant (Nf : ℕ) (β : ℝ) (M U : Matrix (Fin Nf) (Fin Nf) ℂ) :
    ((exp (-(2 * I * β)) • M) * (exp (2 * I * β) • U)).trace = (M * U).trace := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_smul]

/-- **Full L175 mass term.** `Tr(M U + U† M†)` is invariant under
`M ↦ e^{-2iβ} M`, `U ↦ e^{2iβ} U`. -/
theorem mass_term_full_invariant (Nf : ℕ) (β : ℝ) (M U : Matrix (Fin Nf) (Fin Nf) ℂ) :
    ((exp (-(2 * I * β)) • M) * (exp (2 * I * β) • U) +
        (exp (2 * I * β) • U)ᴴ * (exp (-(2 * I * β)) • M)ᴴ).trace =
      (M * U + Uᴴ * Mᴴ).trace := by
  rw [← conjTranspose_mul, ← conjTranspose_mul, trace_add, trace_add, trace_conjTranspose,
    trace_conjTranspose, mass_term_invariant]

def t001_34_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-09"
  leanDecl := "LeanHEP.Topics.StrongCP.SpurionPhases.spurionCovariant_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 232
    lineEnd := 241
    latexLabel := some "eq:options2"
  }
  assumptions := ["Ai:2025quf#ASSUMP-03"]
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.SpurionPhases
