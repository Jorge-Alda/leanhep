import Mathlib
import LeanHEP.Common.Provenance

/-!
# Long-time Fourier coefficients of a periodic transfer operator

Ai:2024cnp, arXiv:2404.16026v2, `reply_to_recents.tex` L323–334, discusses
ground-state projection, the sum over sectors and the spectral gap. Here the
transfer symbol acts on a finite internal space. Its fixed-winding amplitude
is the Fourier coefficient of a matrix trace with an insertion. Time is a
positive integer tending to infinity and the winding is held fixed.

Write the selected eigenvalue as ρw on a central arc, where ρ > 0,
w is even and C⁴, w(0) = 1 is its unique maximum in modulus, and
h = −w″(0) > 0. Assume a C² overlap a, integrable traces, a uniform bound
on the sum of absolute weights, and a common modulus bound r < ρ on
all omitted eigenvalues, including the full exterior spectrum.
After multiplication by √N/ρ^N the fixed-winding coefficient equals
a(0)/√(2πh) with absolute error O(1/N). For a(0) ≠ 0 this also gives
a relative error of order 1/N.

Signed by @arossia94, model gpt-6.2-astra, effort ultra.
-/

open scoped BigOperators Matrix

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218
noncomputable section

variable {ι : Type*}

/-- The nonzero displacements come in adjoint pairs. `hop k` is the block
at displacement `k+1`, and the central block is `onsite`. -/
def blochMatrix (onsite : Matrix ι ι ℂ) {R : ℕ} (hop : Fin R → Matrix ι ι ℂ)
    (t : ℝ) : Matrix ι ι ℂ :=
  let forward := ∑ k, Complex.exp (Complex.I * ((k.val + 1 : ℕ) : ℂ) * (t : ℂ)) • hop k
  onsite + (forward + forwardᴴ)

theorem blochMatrix_isHermitian {onsite : Matrix ι ι ℂ} (h : onsite.IsHermitian)
    {R : ℕ} (hop : Fin R → Matrix ι ι ℂ) (t : ℝ) : (blochMatrix onsite hop t).IsHermitian :=
  h.add (Matrix.isHermitian_add_transpose_self _)

variable [Fintype ι] [DecidableEq ι]

/-- Observable weight on an eigenvector in Mathlib's orthonormal eigenbasis. -/
def bandWeight {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (B : Matrix ι ι ℂ) (i : ι) : ℂ :=
  ((star hA.eigenvectorUnitary : Matrix ι ι ℂ) * B * (hA.eigenvectorUnitary : Matrix ι ι ℂ)) i i

/-- The fixed-angle amplitude is exactly a finite sum of real eigenvalue powers,
with the observable's diagonal entries in the eigenbasis as coefficients. -/
theorem fixedAngle_spectral_sum {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (B : Matrix ι ι ℂ) (N : ℕ) :
    (B * A ^ N).trace = ∑ i, bandWeight hA B i * (hA.eigenvalues i : ℂ) ^ N := by
  have hp := congrArg (fun X : Matrix ι ι ℂ => X ^ N) hA.spectral_theorem
  simp only [← map_pow] at hp
  rw [hp, Unitary.conjStarAlgAut_apply, Matrix.diagonal_pow, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, bandWeight, Function.comp_def]

/-- At every time the error from dropping any collection of bands is bounded
by the weights omitted times the `N`-th power of their common modulus bound. -/
theorem spectral_band_remainder (w : ι → ℂ) (e : ι → ℝ) (keep : Finset ι)
    {r : ℝ} (hgap : ∀ i ∉ keep, |e i| ≤ r) (N : ℕ) :
    ‖(∑ i, w i * (e i : ℂ) ^ N) - (∑ i ∈ keep, w i * (e i : ℂ) ^ N)‖ ≤
      (∑ i ∈ keepᶜ, ‖w i‖) * r ^ N := by
  classical
  rw [← Finset.sum_compl_add_sum keep (fun i => w i * (e i : ℂ) ^ N), add_sub_cancel_right,
    Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hgap i (Finset.mem_compl.mp hi)) N)
    (norm_nonneg _)

/-- The hypothesis on omitted weights and eigenvalues is uniform in the angle.
This estimate still holds when some leading weights vanish. -/
theorem uniform_fixedAngle_remainder {T : ℝ → Matrix ι ι ℂ} (hT : ∀ t, (T t).IsHermitian)
    (B : ℝ → Matrix ι ι ℂ) (keep : ℝ → Finset ι) {r W : ℝ} (hr : 0 ≤ r)
    (hgap : ∀ t i, i ∉ keep t → |(hT t).eigenvalues i| ≤ r)
    (hweight : ∀ t, (∑ i ∈ (keep t)ᶜ, ‖bandWeight (hT t) (B t) i‖) ≤ W) (t : ℝ) (N : ℕ) :
    ‖((B t) * (T t) ^ N).trace -
      (∑ i ∈ keep t, bandWeight (hT t) (B t) i * ((hT t).eigenvalues i : ℂ) ^ N)‖ ≤ W * r ^ N := by
  rw [fixedAngle_spectral_sum (hT t)]
  exact (spectral_band_remainder _ _ _ (hgap t) N).trans
    (mul_le_mul_of_nonneg_right (hweight t) (pow_nonneg hr _))

/-- The weight of an entire eigenspace; summing handles multiplicity. -/
def weightAt (w : ι → ℂ) (e : ι → ℝ) (x : ℝ) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i => e i = x), w i

omit [DecidableEq ι] in
theorem eigenspace_power_sum (w : ι → ℂ) (e : ι → ℝ) (x : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i => e i = x), w i * (e i : ℂ) ^ N =
      weightAt w e x * (x : ℂ) ^ N := by
  rw [weightAt, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

/-- After division by ρ^N, the absolute error from retaining the weights at
±ρ is bounded by a geometric sequence. The weight at −ρ changes sign with
parity and may cancel the positive contribution. Here ρ > 0 bounds the
spectral radius of the finite Hermitian matrix. -/
theorem fixedAngle_signed_periphery {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (B : Matrix ι ι ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) (hmax : ∀ i, |hA.eigenvalues i| ≤ ρ) :
    ∃ q C : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ C ∧ ∀ N : ℕ,
      ‖(B * A ^ N).trace / (ρ : ℂ) ^ N -
        (weightAt (bandWeight hA B) hA.eigenvalues ρ +
         (-1 : ℂ) ^ N * weightAt (bandWeight hA B) hA.eigenvalues (-ρ))‖ ≤ C * q ^ N := by
  classical
  let e := hA.eigenvalues
  let w := bandWeight hA B
  let pos := Finset.univ.filter (fun i => e i = ρ)
  let neg := Finset.univ.filter (fun i => e i = -ρ)
  let keep := pos ∪ neg
  have hdis : Disjoint pos neg := by
    apply Finset.disjoint_left.mpr
    intro i hp hn
    have hp' : e i = ρ := (Finset.mem_filter.mp hp).2
    have hn' : e i = -ρ := (Finset.mem_filter.mp hn).2
    linarith
  have hstrict (i : ι) (hi : i ∉ keep) : |e i| < ρ := by
    apply lt_of_le_of_ne (hmax i)
    intro he
    apply hi
    rcases (abs_eq hρ.le).mp he with hp | hn
    · exact Finset.mem_union_left neg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    · exact Finset.mem_union_right pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  obtain ⟨r, hr, hlt, hgap⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < ρ ∧ ∀ i ∉ keep, |e i| ≤ r := by
    by_cases h : keepᶜ.Nonempty
    · obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image keepᶜ (fun i => |e i|) h
      exact ⟨_, abs_nonneg _, hstrict j (Finset.mem_compl.mp hj), fun i hi => hjmax i (Finset.mem_compl.mpr hi)⟩
    · exact ⟨0, le_rfl, hρ, fun i hi => (h ⟨i, Finset.mem_compl.mpr hi⟩).elim⟩
  let C := ∑ i ∈ keepᶜ, ‖w i‖
  refine ⟨r / ρ, C, div_nonneg hr hρ.le, (div_lt_one hρ).mpr hlt, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro N
  have hper : ∑ i ∈ keep, w i * (e i : ℂ) ^ N =
      (weightAt w e ρ + (-1 : ℂ) ^ N * weightAt w e (-ρ)) * (ρ : ℂ) ^ N := by
    rw [Finset.sum_union hdis, eigenspace_power_sum, eigenspace_power_sum, Complex.ofReal_neg,
      ← neg_one_mul (ρ : ℂ), mul_pow]
    ring
  have hrem := spectral_band_remainder w e keep hgap N
  rw [hper] at hrem
  have hn : (ρ : ℂ) ^ N ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ.ne')
  rw [fixedAngle_spectral_sum hA, div_sub' hn, mul_comm ((ρ : ℂ) ^ N), norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hρ, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hrem (pow_nonneg hρ.le N)

end
end LeanHEP.Topics.StrongCP.Extensions.T001_218

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218

noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology

/-- The Fourier character used to select displacement `n` from the transfer symbol. -/
def windingPhase (n : ℤ) (t : ℝ) : ℂ := Complex.exp ((-(n : ℝ) * t : ℝ) * Complex.I)

/-- Fourier inversion on one Brillouin zone with Haar normalization `dt / (2π)`. -/
def windingCoefficient (n : ℤ) (f : ℝ → ℂ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi, windingPhase n t * f t

/-- Uniform errors in the symbol give the same absolute error bound in every
winding sector. This step requires integrability but no smoothness. -/
theorem windingCoefficient_error {f g : ℝ → ℂ} {E : ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi)
    (h : ∀ t ∈ Icc (-Real.pi) Real.pi, ‖f t - g t‖ ≤ E) (n : ℤ) :
    ‖windingCoefficient n f - windingCoefficient n g‖ ≤ E := by
  have hphase : Continuous (windingPhase n) := by unfold windingPhase; fun_prop
  have hf' : IntervalIntegrable (fun t => windingPhase n t * f t) volume (-Real.pi) Real.pi := by
    simpa only [mul_comm] using hf.mul_continuousOn hphase.continuousOn
  have hg' : IntervalIntegrable (fun t => windingPhase n t * g t) volume (-Real.pi) Real.pi := by
    simpa only [mul_comm] using hg.mul_continuousOn hphase.continuousOn
  have hzone : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have he (t : ℝ) (ht : t ∈ uIoc (-Real.pi) Real.pi) :
      ‖windingPhase n t * f t - windingPhase n t * g t‖ ≤ E := by
    rw [← mul_sub, norm_mul, windingPhase, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact h t (Ioc_subset_Icc_self (uIoc_of_le hzone ▸ ht))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos (by positivity)] at hi
  rw [windingCoefficient, windingCoefficient, ← smul_sub, ← intervalIntegral.integral_sub hf' hg',
    norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (2 * Real.pi)⁻¹ * (E * (2 * Real.pi)) := mul_le_mul_of_nonneg_left hi (by positivity)
       _ = E := by field_simp

/-- For 0 ≤ r < ρ, a uniform W r^N symbol error contributes O(1/N) after
scaling the winding coefficient by √N/ρ^N. The retained band has scaled
prefactor L with an absolute O(1/N) error by hypothesis. -/
theorem winding_spectral_to_saddle {f g : ℕ → ℝ → ℂ} (n : ℤ)
    {rho r W K : ℝ} (hρ : 0 < rho) (hr : 0 ≤ r) (hrρ : r < rho) (hW : 0 ≤ W)
    (hf : ∀ N, IntervalIntegrable (f N) volume (-Real.pi) Real.pi)
    (hg : ∀ N, IntervalIntegrable (g N) volume (-Real.pi) Real.pi)
    (hgap : ∀ N t, t ∈ Icc (-Real.pi) Real.pi → ‖f N t - g N t‖ ≤ W * r ^ N)
    (L : ℂ) (hsaddle : ∀ᶠ N : ℕ in atTop,
      ‖Real.sqrt N • (windingCoefficient n (g N) / (rho : ℂ) ^ N) - L‖ ≤ K / N) :
    ∀ᶠ N : ℕ in atTop,
      ‖Real.sqrt N • (windingCoefficient n (f N) / (rho : ℂ) ^ N) - L‖ ≤ (K + W) / N := by
  let q := r / rho
  have hq : 0 ≤ q := div_nonneg hr hρ.le
  have hq' : q < 1 := (div_lt_one hρ).mpr hrρ
  have hsmall := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hq hq').eventually_le_const
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hsaddle, hsmall, eventually_ge_atTop (1 : ℕ)] with N htop hsmall hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have habs : Real.sqrt N * q ^ N ≤ 1 / N := by
    apply (le_div_iff₀ hNpos).mpr
    calc _ ≤ ((N : ℝ) * q^N) * N := by gcongr; exact Real.sqrt_le_self_iff.mpr (Or.inr hN')
         _ = (N : ℝ)^2 * q^N := by ring
         _ ≤ 1 := hsmall
  have hn := windingCoefficient_error (hf N) (hg N) (hgap N) n
  have hscaled : ‖Real.sqrt N • (windingCoefficient n (f N) / (rho : ℂ) ^ N) -
      Real.sqrt N • (windingCoefficient n (g N) / (rho : ℂ) ^ N)‖ ≤ W / N := by
    rw [← smul_sub, ← sub_div, norm_smul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc _ ≤ Real.sqrt N * ((W * r ^ N) / rho ^ N) := by gcongr
         _ = W * (Real.sqrt N * q ^ N) := by dsimp [q]; rw [div_pow]; ring
         _ ≤ W * (1 / N) := mul_le_mul_of_nonneg_left habs hW
         _ = W / N := by ring
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (Real.sqrt N • (windingCoefficient n (g N) / (rho : ℂ) ^ N)) _
       _ ≤ W / N + K / N := add_le_add hscaled htop
       _ = (K + W) / N := by ring

end
end LeanHEP.Topics.StrongCP.Extensions.T001_218

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff

/-- On a right half-interval a smooth even band has no linear or cubic Taylor term. -/
theorem even_band_quartic {w : ℝ → ℝ} (hw : ContDiff ℝ 4 w)
    (he : ∀ t, w (-t) = w t) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 R,
      |w t - (w 0 + iteratedDeriv 2 w 0 / 2 * t^2)| ≤ C * t^4 := by
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (n := 3) (a := 0) (b := R)
    hw.contDiffOn
  have heq : (fun t => w (-t)) = w := funext he
  have ho (k : ℕ) (hk : (-1 : ℝ)^k = -1) : iteratedDeriv k w 0 = 0 := by
    have H := iteratedDeriv_comp_neg k w 0
    rw [heq, neg_zero, hk, smul_eq_mul] at H
    linarith
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht
  have hD (k : ℕ) (hk : k ≤ 4) :
      iteratedDerivWithin k w (Icc 0 R) 0 = iteratedDeriv k w 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hR)
      (hw.of_le (by exact_mod_cast hk)).contDiffAt (left_mem_Icc.mpr hR.le)
  have H := hC t ht
  simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    hD 0 (by decide), hD 1 (by decide), hD 2 (by decide), hD 3 (by decide),
    ho 1 (by norm_num), ho 3 (by norm_num), iteratedDeriv_zero, smul_eq_mul,
    Real.norm_eq_abs] at H
  norm_num [Nat.factorial] at H
  calc _ = |w t - (w 0 + (1/2 * t^2) * iteratedDeriv 2 w 0)| := by congr 1; ring
       _ ≤ C * t^4 := by convert H using 2
       _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The matched Gaussian has the same value and curvature as the normalized band. -/
theorem gaussian_jet (h : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => Real.exp (-(h/2)*t^2)) 0 = -h := by
  let f := fun t : ℝ => -(h/2)*t^2
  have hd (t : ℝ) : HasDerivAt f (-h*t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (-(h/2))) using 1 <;> dsimp [f]; ring
  have hD : deriv (fun t => Real.exp (f t)) = fun t => Real.exp (f t)*(-h*t) := by
    funext t
    exact (hd t).exp.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (deriv (fun t => Real.exp (f t))) 0 = _
  rw [hD]
  have H := ((hd 0).exp.mul ((hasDerivAt_id (0:ℝ)).const_mul (-h))).deriv
  simpa [f, Pi.mul_def] using H

/-- Fourth-order Gaussian matching on the full integration arc for a smooth even band. -/
theorem compact_band_matching {w : ℝ → ℝ} (hw : ContDiff ℝ 4 w)
    (he : ∀ t, w (-t) = w t) (h0 : w 0 = 1) {h R : ℝ} (hR : 0 < R)
    (hcurv : iteratedDeriv 2 w 0 = -h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (-R) R,
      |w t - Real.exp (-(h/2)*t^2)| ≤ K*t^4 := by
  let g := fun t : ℝ => Real.exp (-(h/2)*t^2)
  have hg : ContDiff ℝ 4 g := by dsimp [g]; fun_prop
  obtain ⟨C,hC,hW⟩ := even_band_quartic hw he hR
  obtain ⟨D,hD,hG⟩ := even_band_quartic hg (fun t => by simp [g]) hR
  refine ⟨C+D, add_nonneg hC hD, ?_⟩
  intro t ht
  have hmem : |t| ∈ Icc 0 R := ⟨abs_nonneg _, abs_le.mpr ⟨ht.1,ht.2⟩⟩
  have hWA : w |t| = w t := by
    rcases le_total 0 t with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, he]
  have h₁ := hW _ hmem
  have h₂ := hG _ hmem
  rw [hWA, hcurv, h0] at h₁
  simp only [g, gaussian_jet, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Real.exp_zero, sq_abs] at h₂
  rw [show |t|^4 = t^4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul]] at h₁ h₂
  rw [sq_abs] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

/-- An isolated absolute maximum and negative curvature supply a Gaussian envelope
throughout the compact arc, even when the real band changes sign away from zero. -/
theorem compact_band_envelope {w : ℝ → ℝ} (hw : ContDiff ℝ 4 w)
    (he : ∀ t, w (-t) = w t) (h0 : w 0 = 1) {h R : ℝ} (hh : 0 < h) (hR : 0 < R)
    (hcurv : iteratedDeriv 2 w 0 = -h)
    (hstrict : ∀ t ∈ Ioc 0 R, |w t| < 1) :
    ∃ b : ℝ, 0 < b ∧ b ≤ h/2 ∧ ∀ t ∈ Icc (-R) R, |w t| ≤ Real.exp (-b*t^2) := by
  obtain ⟨C,hC,hW⟩ := even_band_quartic hw he hR
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 < w t ∧ C*t^2 < h/4 := by
    have hc : Continuous (fun t : ℝ => C*t^2) := by fun_prop
    exact ((hw.continuous.continuousAt (x := 0)).eventually (Ioi_mem_nhds (show 0 < w 0 by rw [h0]; norm_num))).and
      ((hc.continuousAt (x := 0)).eventually (Iio_mem_nhds (by simpa using (by linarith : 0 < h/4))))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := min R (r/2)
  have hδ : 0 < δ := lt_min hR (half_pos hr)
  have hδR : δ ≤ R := min_le_left _ _
  obtain ⟨y,hy,hymax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hδR)
    hw.continuous.abs.continuousOn
  have hylt := hstrict y ⟨hδ.trans_le hy.1,hy.2⟩
  let d := (1-|w y|)/(1+R^2)
  have hd : 0 < d := div_pos (sub_pos.mpr hylt) (by positivity)
  have hdEq : d*(1+R^2) = 1-|w y| := div_mul_cancel₀ _ (by positivity)
  let b := min (h/4) d
  have hb : 0 < b := lt_min (by linarith) hd
  have hbh : b ≤ h/4 := min_le_left _ _
  refine ⟨b,hb, by linarith, ?_⟩
  intro x hx
  have hmem : |x| ∈ Icc 0 R := ⟨abs_nonneg _, abs_le.mpr ⟨hx.1,hx.2⟩⟩
  have hWA : w |x| = w x := by
    rcases le_total 0 x with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, he]
  have hab : |w x| ≤ 1 - b*x^2 := by
    by_cases hsmall : |x| ≤ δ
    · have hlt : |x| < r := lt_of_le_of_lt (hsmall.trans (min_le_right _ _)) (half_lt_self hr)
      have hnearx := hball (show x ∈ Metric.ball 0 r by simpa [Real.dist_eq] using hlt)
      have H := (abs_le.mp (hW |x| hmem)).2
      rw [hWA,h0,hcurv,sq_abs] at H
      have h4 : |x|^4 = x^4 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul]
      rw [h4] at H
      rw [abs_of_pos hnearx.1]
      nlinarith [mul_le_mul_of_nonneg_right hnearx.2.le (sq_nonneg x),
        mul_le_mul_of_nonneg_right hbh (sq_nonneg x)]
    · have H := hymax (show |x| ∈ Icc δ R from ⟨le_of_not_ge hsmall, hmem.2⟩)
      change abs (w |x|) ≤ |w y| at H
      rw [hWA] at H
      have hx2 : x^2 ≤ R^2 := by nlinarith [sq_abs x, mul_self_le_mul_self (abs_nonneg x) hmem.2]
      have hbd : b ≤ d := min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_right hbd (sq_nonneg x),
        mul_le_mul_of_nonneg_left hx2 hd.le]
  exact hab.trans (by linarith [Real.add_one_le_exp (-b*x^2)])

end
end LeanHEP.Topics.StrongCP.Extensions.T001_218

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218
open MeasureTheory Real

/-- The second and fourth moments of a fixed Gaussian control the integrated Taylor error. -/
noncomputable def saddleErrorConstant (b C₂ C₄ : ℝ) : ℝ :=
  (∫ y : ℝ, (C₂ * y ^ 2 + C₄ * y ^ 4) * Real.exp (-b * y ^ 2)) / (2 * Real.pi)

theorem saddleMoment_integrable {b : ℝ} (hb : 0 < b) (C₂ C₄ : ℝ) :
    Integrable (fun y : ℝ => (C₂ * y ^ 2 + C₄ * y ^ 4) * Real.exp (-b * y ^ 2)) := by
  have moment (n : ℕ) : Integrable (fun y : ℝ => y ^ n * Real.exp (-b * y ^ 2)) := by
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  simpa only [Pi.add_def, add_mul, mul_assoc] using ((moment 2).const_mul C₂).add ((moment 4).const_mul C₄)

theorem saddlePrefactor {h : ℝ} (hh : 0 < h) :
    (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / (h / 2)) = (Real.sqrt (2 * Real.pi * h))⁻¹ := by
  have hp := Real.pi_pos
  have hN : 0 < Real.pi / (h / 2) := by positivity
  have hD : 0 < 2 * Real.pi * h := by positivity
  have hs : Real.sqrt (Real.pi / (h / 2)) * Real.sqrt (2 * Real.pi * h) = 2 * Real.pi := by
    rw [← Real.sqrt_mul hN.le]
    convert Real.sqrt_sq (show 0 ≤ 2 * Real.pi by positivity) using 2
    field_simp
  rw [inv_mul_eq_div, inv_eq_one_div]
  apply (div_eq_div_iff (by positivity) (Real.sqrt_pos.mpr hD).ne').mpr
  simpa using hs

/-- Pointwise Gaussian comparison for a possibly complex, zero-extended band integrand.
After multiplication by `sqrt m`, the quadratic amplitude and quartic phase errors both
contribute at most a constant times `1/m`. The integration measure is `dx / (2π)`. -/
theorem saddleIntegral_error {m h b C₂ C₄ : ℝ} (hm : 0 < m) (hh : 0 < h) (hb : 0 < b)
    {F : ℝ → ℂ} (hF : Integrable F) (A : ℂ)
    (hTaylor : ∀ x : ℝ, ‖F x - Real.exp (-(m * h / 2) * x ^ 2) • A‖ ≤
      (C₂ * x ^ 2 + C₄ * m * x ^ 4) * Real.exp (-(m * b) * x ^ 2)) :
    ‖(Real.sqrt m / (2 * Real.pi)) • (∫ x, F x) - (Real.sqrt (2 * Real.pi * h))⁻¹ • A‖ ≤
      saddleErrorConstant b C₂ C₄ / m := by
  let r := Real.sqrt m
  have hr : 0 < r := Real.sqrt_pos.2 hm
  have hr2 : r ^ 2 = m := Real.sq_sqrt hm.le
  have rescale (y : ℝ) (z : ℝ) : -(m * z) * (y / r) ^ 2 = -z * y ^ 2 := by
    rw [← hr2]; field_simp
  have Taylor (y : ℝ) : ‖F (y / r) - Real.exp (-(h / 2) * y ^ 2) • A‖ ≤
      m⁻¹ * ((C₂ * y ^ 2 + C₄ * y ^ 4) * Real.exp (-b * y ^ 2)) := by
    have H := hTaylor (y / r)
    rw [show m * h / 2 = m * (h / 2) by ring, rescale, rescale] at H
    refine H.trans_eq ?_
    rw [← hr2]; field_simp
  have hscaled : Integrable (fun y => F (y / r)) := (integrable_comp_div_iff F hr.ne').2 hF
  have hmain := (integrable_exp_neg_mul_sq (show 0 < h / 2 by positivity)).smul_const A
  have hbound := norm_integral_le_of_norm_le ((saddleMoment_integrable hb C₂ C₄).const_mul m⁻¹)
    (ae_of_all _ Taylor)
  rw [integral_sub hscaled hmain, Measure.integral_comp_div, abs_of_pos hr,
    integral_smul_const, integral_gaussian, integral_const_mul] at hbound
  have hp : 0 < (2 * Real.pi)⁻¹ := by positivity
  have pref := saddlePrefactor hh
  calc
    _ = ‖(2 * Real.pi)⁻¹ • (r • (∫ y, F y) - Real.sqrt (Real.pi / (h / 2)) • A)‖ := by
      rw [smul_sub, smul_smul, smul_smul, pref, div_eq_mul_inv, mul_comm (2 * Real.pi)⁻¹ r]
    _ ≤ _ := by
      rw [norm_smul, Real.norm_of_nonneg hp.le]
      convert mul_le_mul_of_nonneg_left hbound hp.le using 1
      unfold saddleErrorConstant
      ring

/-- A signed band weight can be compared before taking its integer power. The lost
factor of one power in the difference of powers costs at most half the Gaussian decay. -/
theorem saddleBand_integral {w : ℝ → ℝ} {a : ℝ → ℂ} {A : ℂ} {h b K L R : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hbh : b ≤ h / 2) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hw : ContinuousOn w (Set.Icc (-R) R)) (ha : ContinuousOn a (Set.Icc (-R) R))
    (hdec : ∀ x ∈ Set.Icc (-R) R, |w x| ≤ Real.exp (-b * x ^ 2))
    (hphase : ∀ x ∈ Set.Icc (-R) R, |w x - Real.exp (-(h / 2) * x ^ 2)| ≤ K * x ^ 4)
    (hamp : ∀ x ∈ Set.Icc (-R) R, ‖a x - A‖ ≤ L * x ^ 2)
    (n : ℕ) (hn : 2 ≤ n) :
    ‖(Real.sqrt n / (2 * Real.pi)) • (∫ x in Set.Icc (-R) R, w x ^ n • a x) -
      (Real.sqrt (2 * Real.pi * h))⁻¹ • A‖ ≤
      saddleErrorConstant (b / 2) (L + ‖A‖ / R ^ 2) (K * ‖A‖) / n := by
  classical
  let S := Set.Icc (-R) R
  let F := S.indicator (fun x => w x ^ n • a x)
  have hF : Integrable F := (integrable_indicator_iff measurableSet_Icc).mpr ((hw.pow n).smul ha).integrableOn_Icc
  have nn : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have H := saddleIntegral_error (F := F) (C₂ := L + ‖A‖ / R ^ 2) (C₄ := K * ‖A‖)
    hn' (show 0 < h by linarith) (show 0 < b / 2 by positivity) hF A
  rw [show (∫ x, F x) = ∫ x in Set.Icc (-R) R, w x ^ n • a x from
    integral_indicator measurableSet_Icc] at H
  apply H
  intro x
  let q := Real.exp (-(h / 2) * x ^ 2)
  let d := Real.exp (-b * x ^ 2)
  let g := Real.exp (-((n : ℝ) * (b / 2)) * x ^ 2)
  have hd : 0 < d := Real.exp_pos _
  have hg : 0 < g := Real.exp_pos _
  have hq : 0 < q := Real.exp_pos _
  have hqd : q ≤ d := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hbh) (sq_nonneg x)])
  have hqn : q ^ n = Real.exp (-(n * h / 2) * x ^ 2) := by
    dsimp [q]; rw [← Real.exp_natCast_mul]; congr 1; ring
  have halfBound (k : ℕ) (hk : (n : ℝ) / 2 ≤ k) : d ^ k ≤ g := by
    dsimp [d,g]; rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg hb.le (sq_nonneg x))]
  have hdn := halfBound n (by linarith)
  have hnsub : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith
  rw [← hqn]
  by_cases hx : x ∈ S
  · change ‖S.indicator _ x - q ^ n • A‖ ≤ _
    rw [Set.indicator_of_mem hx]
    have hp : |w x ^ n - q ^ n| ≤ K * x ^ 4 * n * g := calc
      _ ≤ |w x - q| * n * max |w x| |q| ^ (n - 1) := abs_pow_sub_pow_le ..
      _ ≤ K * x ^ 4 * n * d ^ (n - 1) := by
        gcongr
        · exact hphase x hx
        · exact max_le (hdec x hx) ((abs_of_pos hq).le.trans hqd)
      _ ≤ _ := mul_le_mul_of_nonneg_left (halfBound _ hnsub) (by positivity)
    have hwg : |w x ^ n| ≤ g := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hdec x hx) _).trans hdn
    calc
      _ = ‖w x ^ n • (a x - A) + (w x ^ n - q ^ n) • A‖ := by rw [smul_sub,sub_smul]; abel_nf
      _ ≤ _ := norm_add_le ..
      _ = |w x ^ n| * ‖a x - A‖ + |w x ^ n - q ^ n| * ‖A‖ := by simp only [norm_smul,Real.norm_eq_abs]
      _ ≤ g * (L * x ^ 2) + (K * x ^ 4 * n * g) * ‖A‖ := by gcongr; exact hamp x hx
      _ ≤ _ := by dsimp [g]; nlinarith only [mul_nonneg (div_nonneg (norm_nonneg A) (sq_nonneg R)) (mul_nonneg (sq_nonneg x) hg.le)]
  · change ‖S.indicator _ x - q ^ n • A‖ ≤ _
    rw [Set.indicator_of_notMem hx, zero_sub, norm_neg, norm_smul,Real.norm_eq_abs,abs_pow,abs_of_pos hq]
    have hxR : R ^ 2 ≤ x ^ 2 := by
      have Habs : R ≤ |x| := le_of_lt (lt_of_not_ge (fun H => hx (abs_le.mp H)))
      simpa using pow_le_pow_left₀ hR.le Habs 2
    have htail : ‖A‖ ≤ (‖A‖ / R ^ 2) * x ^ 2 := calc
      _ = (‖A‖ / R ^ 2) * R ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hxR (by positivity)
    calc
      _ ≤ g * ((‖A‖ / R ^ 2) * x ^ 2) := mul_le_mul ((pow_le_pow_left₀ hq.le hqd _).trans hdn) htail (norm_nonneg _) hg.le
      _ ≤ _ := by dsimp [g]; nlinarith only [mul_nonneg hL (mul_nonneg (sq_nonneg x) hg.le), mul_nonneg (mul_nonneg (mul_nonneg hK (norm_nonneg A)) hn'.le) (mul_nonneg (by positivity : 0 ≤ x ^ 4) hg.le)]

end LeanHEP.Topics.StrongCP.Extensions.T001_218

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218
open MeasureTheory Set Real
open scoped ContDiff

/-- The even part of the full complex amplitude, including its winding phase. -/
noncomputable def saddleEvenAmplitude (a : ℝ → ℂ) (t : ℝ) : ℂ :=
  (2 : ℝ)⁻¹ • (a t + a (-t))

theorem saddleEvenAmplitude_even (a : ℝ → ℂ) (t : ℝ) :
    saddleEvenAmplitude a (-t) = saddleEvenAmplitude a t := by simp [saddleEvenAmplitude,add_comm]

@[simp] theorem saddleEvenAmplitude_zero (a : ℝ → ℂ) : saddleEvenAmplitude a 0 = a 0 := by
  simp [saddleEvenAmplitude, ← two_smul ℝ (a 0)]

theorem saddleEvenAmplitude_smooth {a : ℝ → ℂ} (ha : ContDiff ℝ 2 a) :
    ContDiff ℝ 2 (saddleEvenAmplitude a) := by unfold saddleEvenAmplitude; fun_prop

/-- Reflection on the centered arc leaves the integral invariant for an even band. -/
theorem saddleEvenAmplitude_integral {w : ℝ → ℝ} {a : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (he : ∀ t, w (-t) = w t) (hw : Continuous w) (ha : Continuous a) (n : ℕ) :
    (∫ t in Icc (-R) R, w t ^ n • saddleEvenAmplitude a t) =
      ∫ t in Icc (-R) R, w t ^ n • a t := by
  let f := fun t => w t ^ n • a t
  have hf : Continuous f := (hw.pow n).smul ha
  have hab : -R ≤ R := by linarith
  have hreflect : (∫ t in Icc (-R) R, f (-t)) = ∫ t in Icc (-R) R, f t := by
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    rw [intervalIntegral.integral_comp_neg]; simp
  have hsub (x : ℝ) : w x ^ n • saddleEvenAmplitude a x =
      (2 : ℝ)⁻¹ • (f x + f (-x)) := by
    dsimp [saddleEvenAmplitude,f]; rw [he]; ring
  simp_rw [hsub]
  have hneg : Continuous fun t => f (-t) := hf.comp continuous_neg
  have hadd := integral_add (μ := volume.restrict (Icc (-R) R)) (f := f) (g := fun t => f (-t)) hf.continuousOn.integrableOn_Icc hneg.continuousOn.integrableOn_Icc
  rw [integral_smul, hadd,hreflect,← two_smul ℝ,smul_smul]
  simp [f]

/-- Reflection removes the linear amplitude term in the integrated expansion. -/
theorem saddleEvenAmplitude_quadratic {a : ℝ → ℂ} (ha : ContDiff ℝ 2 a) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-R) R, ‖saddleEvenAmplitude a t - a 0‖ ≤ C * t ^ 2 := by
  let f := saddleEvenAmplitude a
  have hf := saddleEvenAmplitude_smooth ha
  have heq : (fun t => f (-t)) = f := funext (saddleEvenAmplitude_even a)
  have hd0 : deriv f 0 = 0 := by
    have H := iteratedDeriv_comp_neg (𝕜 := ℝ) 1 f 0
    rw [heq, neg_zero, pow_one, neg_smul, one_smul, iteratedDeriv_one] at H
    linear_combination (1/2 : ℂ) * H
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (n := 1) (a := 0) (b := R) hf.contDiffOn
  have hd := iteratedDerivWithin_eq_iteratedDeriv (n := 1) (f := f) (uniqueDiffOn_Icc hR)
      (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt (left_mem_Icc.mpr hR.le)
  have hb (t : ℝ) (ht : t ∈ Icc 0 R) : ‖f t - a 0‖ ≤ max C 0 * t ^ 2 := by
    have hn : 0 ≤ (t - 0)^(1+1) := by simpa only [sub_zero] using sq_nonneg t
    have H := (hC t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hn)
    change ‖f t - taylorWithinEval f 1 (Icc 0 R) 0 t‖ ≤ _ at H
    simp only [taylorWithinEval_succ,taylor_within_zero_eval,hd,iteratedDeriv_one,hd0] at H
    simpa [f] using H
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  by_cases ht0 : 0 ≤ t
  · exact hb _ ⟨ht0,ht.2⟩
  · have H := hb (-t) ⟨by linarith, by linarith [ht.1]⟩
    simpa only [f,saddleEvenAmplitude_even,neg_sq] using H

end LeanHEP.Topics.StrongCP.Extensions.T001_218

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218
open MeasureTheory Set Real

/-- The normalized fixed-winding contribution from a single smooth isolated band.
The amplitude may include a complex Fourier phase. The constant may depend on that
amplitude, while the leading coefficient depends on it only through `a 0`. -/
theorem smoothBand_saddle {w : ℝ → ℝ} {a : ℝ → ℂ} {h R : ℝ}
    (hw : ContDiff ℝ 4 w) (ha : ContDiff ℝ 2 a) (he : ∀ t, w (-t) = w t)
    (h0 : w 0 = 1) (hh : 0 < h) (hR : 0 < R) (hcurv : iteratedDeriv 2 w 0 = -h)
    (hstrict : ∀ t ∈ Ioc 0 R, |w t| < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      ‖(Real.sqrt n / (2 * Real.pi)) • (∫ t in Icc (-R) R, w t ^ n • a t) -
        (Real.sqrt (2 * Real.pi * h))⁻¹ • a 0‖ ≤ C / n := by
  obtain ⟨b,hb,hbh,hdec⟩ := compact_band_envelope hw he h0 hh hR hcurv hstrict
  obtain ⟨K,hK,hphase⟩ := compact_band_matching hw he h0 hR hcurv
  obtain ⟨L,hL,hamp⟩ := saddleEvenAmplitude_quadratic ha hR
  let C := saddleErrorConstant (b / 2) (L + ‖a 0‖ / R ^ 2) (K * ‖a 0‖)
  refine ⟨max C 0,le_max_right _ _,fun n hn => ?_⟩
  rw [← saddleEvenAmplitude_integral hR.le he hw.continuous ha.continuous n]
  exact (saddleBand_integral hR hb hbh hK hL hw.continuous.continuousOn
    (saddleEvenAmplitude_smooth ha).continuous.continuousOn hdec hphase hamp n hn).trans
    (div_le_div_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg n))

/-- The fixed winding enters through a smooth Fourier character. Its value at the
saddle is one, so it leaves the leading coefficient unchanged. -/
theorem smoothWindingBand_saddle {w : ℝ → ℝ} {a : ℝ → ℂ} {h R : ℝ} (k : ℤ)
    (hw : ContDiff ℝ 4 w) (ha : ContDiff ℝ 2 a) (he : ∀ t, w (-t) = w t)
    (h0 : w 0 = 1) (hh : 0 < h) (hR : 0 < R) (hcurv : iteratedDeriv 2 w 0 = -h)
    (hstrict : ∀ t ∈ Ioc 0 R, |w t| < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ‖(Real.sqrt n / (2 * Real.pi)) •
        (∫ t in Icc (-R) R, windingPhase k t * (w t ^ n • a t)) -
        (Real.sqrt (2 * Real.pi * h))⁻¹ • a 0‖ ≤ C / n := by
  have hreal : ContDiff ℝ 2 (fun t : ℝ => -(k : ℝ) * t) := by fun_prop
  have hcoe : ContDiff ℝ 2 (fun t : ℝ => ((-(k : ℝ) * t : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hreal
  have hphase : ContDiff ℝ 2 (windingPhase k) := by unfold windingPhase; fun_prop
  obtain ⟨C,hC,H⟩ := smoothBand_saddle hw (hphase.mul ha) he h0 hh hR hcurv hstrict
  refine ⟨C,hC, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  simpa only [Pi.mul_apply, windingPhase, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, mul_smul_comm] using H n hn

end LeanHEP.Topics.StrongCP.Extensions.T001_218

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Retain the selected band only on the arc on which it is isolated. -/
def cutBand (R ρ : ℝ) (w : ℝ → ℝ) (a : ℝ → ℂ) (N : ℕ) : ℝ → ℂ :=
  (Icc (-R) R).indicator (fun t => (ρ*w t)^N • a t)

theorem cutBand_integrable {R ρ : ℝ} {w : ℝ → ℝ} {a : ℝ → ℂ}
    (hw : Continuous w) (ha : Continuous a) (N : ℕ) :
    IntervalIntegrable (cutBand R ρ w a N) volume (-Real.pi) Real.pi := by
  apply Integrable.intervalIntegrable
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((((continuous_const.mul hw).pow N).smul ha).continuousOn.integrableOn_Icc)

/-- Fourier inversion of the cut band reduces to the local integral, with the
spectral radius factored out exactly at every time. -/
theorem cutBand_winding {R ρ : ℝ} (hRπ : R ≤ Real.pi) (hρ : 0 < ρ)
    (w : ℝ → ℝ) (a : ℝ → ℂ) (N : ℕ) (n : ℤ) :
    Real.sqrt N • (windingCoefficient n (cutBand R ρ w a N) / (ρ : ℂ)^N) =
      (Real.sqrt N / (2*Real.pi)) • ∫ t in Icc (-R) R,
        windingPhase n t * (w t^N • a t) := by
  classical
  let S := Icc (-R) R
  let f := fun t => windingPhase n t * (w t^N • a t)
  have he (t : ℝ) : windingPhase n t * cutBand R ρ w a N t =
      S.indicator (fun x => ρ^N • f x) t := by
    by_cases ht : t ∈ S
    · simp [cutBand, S] at ht ⊢
      simp [ht, f, Complex.real_smul, mul_pow]
      ring
    · change windingPhase n t * S.indicator _ t = S.indicator _ t
      simp only [Set.indicator_of_notMem ht, mul_zero]
  have hs : S ⊆ Icc (-Real.pi) Real.pi := Icc_subset_Icc (neg_le_neg hRπ) hRπ
  unfold windingCoefficient
  simp_rw [he]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hs, integral_smul]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [hρ.ne',Real.pi_ne_zero]
  simp [S,f,Complex.real_smul,mul_assoc]

/-- At each angle all omitted bands obey a common modulus bound. Inside the
central arc one band is kept and its weight is the observable overlap. Outside
the arc every band is omitted. -/
theorem cutBand_remainder {T B : ℝ → Matrix ι ι ℂ} (hT : ∀ t, (T t).IsHermitian)
    (j : ℝ → ι) (w : ℝ → ℝ) (a : ℝ → ℂ) {R ρ r W : ℝ} (hr : 0 ≤ r)
    (he : ∀ t ∈ Icc (-R) R, (hT t).eigenvalues (j t) = ρ * w t)
    (ha : ∀ t ∈ Icc (-R) R, bandWeight (hT t) (B t) (j t) = a t)
    (hgap : ∀ t ∈ Icc (-Real.pi) Real.pi, ∀ i, (t ∈ Icc (-R) R → i ≠ j t) →
      |(hT t).eigenvalues i| ≤ r)
    (hW : ∀ t ∈ Icc (-Real.pi) Real.pi, ∑ i, ‖bandWeight (hT t) (B t) i‖ ≤ W)
    (N : ℕ) (t : ℝ) (ht : t ∈ Icc (-Real.pi) Real.pi) :
    ‖(B t * T t^N).trace - cutBand R ρ w a N t‖ ≤ W*r^N := by
  classical
  let keep : Finset ι := if t ∈ Icc (-R) R then {j t} else ∅
  have H := spectral_band_remainder (bandWeight (hT t) (B t)) (hT t).eigenvalues keep
    (r := r) (fun i hi => hgap t ht i (fun hx h => hi (by simp [keep,hx,h]))) N
  have hsum : ∑ i ∈ keepᶜ, ‖bandWeight (hT t) (B t) i‖ ≤ W :=
    (Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)).trans (hW t ht)
  rw [fixedAngle_spectral_sum]
  have hid : (∑ i ∈ keep, bandWeight (hT t) (B t) i * ((hT t).eigenvalues i : ℂ)^N) =
      cutBand R ρ w a N t := by
    by_cases h : t ∈ Icc (-R) R
    · simp [keep, cutBand, h, ha t h, he t h, Complex.real_smul, mul_comm]
    · simp [keep, cutBand, h]
  rw [← hid]
  exact H.trans (mul_le_mul_of_nonneg_right hsum (pow_nonneg hr _))

end
end LeanHEP.Topics.StrongCP.Extensions.T001_218

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under the smoothness, strict maximum in modulus, integrability and uniform
spectral and weight bounds below, the fixed-winding matrix amplitude divided by ρ^N and multiplied by √N
has leading coefficient a(0)/√(2πh) and an absolute O(1/N) error. The smooth
functions need only represent the selected eigenvalue and overlap on the central arc.
The exterior and the other eigenvalues enter through an explicit modulus gap. -/
theorem fixedWinding_asymptotic {T B : ℝ → Matrix ι ι ℂ} (hT : ∀ t, (T t).IsHermitian)
    (j : ℝ → ι) (w : ℝ → ℝ) (a : ℝ → ℂ) {R ρ r W h : ℝ}
    (hR : 0 < R) (hRπ : R ≤ π) (hρ : 0 < ρ) (hr : 0 ≤ r) (hrρ : r < ρ) (hW₀ : 0 ≤ W)
    (hw : ContDiff ℝ 4 w) (ha : ContDiff ℝ 2 a) (heven : ∀ t, w (-t) = w t)
    (h0 : w 0 = 1) (hh : 0 < h) (hcurv : iteratedDeriv 2 w 0 = -h)
    (hstrict : ∀ t ∈ Ioc 0 R, |w t| < 1)
    (he : ∀ t ∈ Icc (-R) R, (hT t).eigenvalues (j t) = ρ * w t)
    (hov : ∀ t ∈ Icc (-R) R, bandWeight (hT t) (B t) (j t) = a t)
    (hgap : ∀ t ∈ Icc (-π) π, ∀ i, (t ∈ Icc (-R) R → i ≠ j t) →
      |(hT t).eigenvalues i| ≤ r)
    (hW : ∀ t ∈ Icc (-π) π, ∑ i, ‖bandWeight (hT t) (B t) i‖ ≤ W)
    (hi : ∀ N : ℕ, IntervalIntegrable (fun t => (B t * T t^N).trace) volume (-π) π)
    (n : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ‖Real.sqrt N • (windingCoefficient n (fun t => (B t * T t^N).trace) / (ρ : ℂ)^N)
        - (Real.sqrt (2*π*h))⁻¹ • a 0‖ ≤ C/N := by
  obtain ⟨K,hK,hsaddle⟩ := smoothWindingBand_saddle n hw ha heven h0 hh hR hcurv hstrict
  refine ⟨K+W,add_nonneg hK hW₀, winding_spectral_to_saddle n hρ hr hrρ hW₀ hi
    (cutBand_integrable hw.continuous ha.continuous)
    (cutBand_remainder hT j w a hr he hov hgap hW) _ ?_⟩
  simpa only [cutBand_winding hRπ hρ] using hsaddle

end
end LeanHEP.Topics.StrongCP.Extensions.T001_218

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218

open Filter
open scoped Topology

/-- For numerator and denominator with O(1/N) errors after the same scaling, a nonzero leading
denominator overlap gives an eventual `1/N` ratio bound. The leading numerator
may vanish. The scale may in particular be `sqrt N / rho^N`. -/
theorem normalized_winding_ratio_rate {s f g : ℕ → ℂ} {a b : ℂ} (hb : b ≠ 0)
    {Kf Kg : ℝ} (hf : ∀ᶠ N : ℕ in atTop, ‖s N * f N - a‖ ≤ Kf / N)
    (hg : ∀ᶠ N : ℕ in atTop, ‖s N * g N - b‖ ≤ Kg / N) :
    ∀ᶠ N : ℕ in atTop, g N ≠ 0 ∧
      ‖f N / g N - a / b‖ ≤ (2 * (Kf + ‖a / b‖ * Kg) / ‖b‖) / N := by
  have hbpos := norm_pos_iff.mpr hb
  have hsmall : ∀ᶠ N : ℕ in atTop, Kg / N ≤ ‖b‖ / 2 := by
    simpa only [pow_one] using (tendsto_const_div_pow Kg 1 one_ne_zero).eventually_le_const (half_pos hbpos)
  filter_upwards [hf, hg, hsmall, eventually_ge_atTop (1 : ℕ)] with N hnum hden hsmall hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hbound : ‖b‖ / 2 ≤ ‖s N * g N‖ := by
    have H := norm_sub_norm_le b (s N * g N)
    rw [norm_sub_rev] at H
    linarith
  have hsg : s N * g N ≠ 0 := norm_pos_iff.mp ((half_pos hbpos).trans_le hbound)
  have hs := left_ne_zero_of_mul hsg
  have hg' := right_ne_zero_of_mul hsg
  refine ⟨hg', ?_⟩
  have heq : f N / g N - a / b =
      ((s N * f N - a) - a / b * (s N * g N - b)) / (s N * g N) := by
    field_simp [hs, hg', hb]
    ring
  have herr : ‖(s N * f N - a) - a / b * (s N * g N - b)‖ ≤
      (Kf + ‖a / b‖ * Kg) / N := calc
    _ ≤ ‖s N * f N - a‖ + ‖a / b * (s N * g N - b)‖ := norm_sub_le ..
    _ ≤ Kf / N + ‖a / b‖ * (Kg / N) := by rw [norm_mul]; gcongr
    _ = _ := by ring
  rw [heq, norm_div]
  calc _ ≤ ((Kf + ‖a / b‖ * Kg) / N) / (‖b‖ / 2) :=
        div_le_div₀ ((norm_nonneg _).trans herr) herr (half_pos hbpos) hbound
       _ = _ := by ring

end LeanHEP.Topics.StrongCP.Extensions.T001_218

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218

open Polynomial

/-- After shifting every step by one, the coefficients at 0,1,2 encode
displacements −1,0,1 with weights 1,3,1. -/
noncomputable def walkPolynomial : ℝ[X] := X ^ 2 + 3 * X + 1

/-- Scalar Bloch eigenvalue of the nearest-neighbour convolution with holding weight three. -/
noncomputable def walkSymbol (t : ℝ) : ℝ := 3 + 2 * Real.cos t

theorem walkSymbol_fourier (t : ℝ) :
    (walkSymbol t : ℂ) = Complex.exp (-(t : ℂ) * Complex.I) + 3 +
      Complex.exp ((t : ℂ) * Complex.I) := by
  simp only [walkSymbol, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

theorem walkSymbol_lower (t : ℝ) : 1 ≤ walkSymbol t := by
  unfold walkSymbol
  linarith [Real.neg_one_le_cos t]

theorem walkSymbol_maximum (t : ℝ) :
    walkSymbol t ≤ 5 ∧ (walkSymbol t = 5 ↔ ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = t) := by
  unfold walkSymbol
  constructor
  · linarith [Real.cos_le_one t]
  · rw [← Real.cos_eq_one_iff]
    constructor <;> intro h <;> linarith

theorem walkSymbol_curvature :
    deriv (deriv walkSymbol) 0 = -2 := by
  have hd : deriv walkSymbol = fun t => 2 * (-Real.sin t) := by
    funext t
    exact (((Real.hasDerivAt_cos t).const_mul 2).const_add 3).deriv
  rw [hd]
  simp

theorem walkPolynomial_nonneg (k : ℕ) : 0 ≤ walkPolynomial.coeff k := by
  simp only [walkPolynomial, coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X, coeff_one]
  split_ifs <;> norm_num

theorem walkPolynomial_pow_nonneg (m k : ℕ) : 0 ≤ (walkPolynomial ^ m).coeff k := by
  induction m generalizing k with
  | zero => simp [coeff_one]; split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x.1) (walkPolynomial_nonneg x.2)

/-- The sector of winding one has strictly positive weight at every nonzero time. -/
theorem walk_winding_one_positive (m : ℕ) :
    0 < (walkPolynomial ^ (m+1)).coeff (m+2) := by
  induction m with
  | zero => norm_num [walkPolynomial, coeff_X_pow, coeff_X, coeff_one]
  | succ m ih =>
    rw [pow_succ walkPolynomial (m+1), coeff_mul]
    apply Finset.sum_pos'
    · exact fun x _ => mul_nonneg (walkPolynomial_pow_nonneg _ _) (walkPolynomial_nonneg _)
    · refine ⟨(m+2, 1), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by change m + 2 + 1 = m.succ + 2; omega), mul_pos ih ?_⟩
      norm_num [walkPolynomial, coeff_X_pow, coeff_X, coeff_one]

/-- At time m+1 the inserted first-step displacement gives the polynomial X²−1:
the left and right steps have opposite sign and a holding step contributes zero. -/
theorem walk_current_identity (m k : ℕ) :
    ((m : ℝ) + 1) * ((X^2 - 1) * walkPolynomial^m).coeff (k+1) =
      ((k : ℝ) - m) * (walkPolynomial^(m+1)).coeff (k+1) := by
  have hD : X * derivative walkPolynomial - walkPolynomial = X^2 - 1 := by
    simp [walkPolynomial, derivative_pow, C_ofNat]; ring
  have hp :
      C ((m : ℝ) + 1) * ((X^2 - 1) * walkPolynomial^m) =
      X * derivative (walkPolynomial^(m+1)) - C ((m : ℝ) + 1) * walkPolynomial^(m+1) := by
    rw [← hD, derivative_pow_succ, pow_succ]
    ring
  have h := congrArg (fun p : ℝ[X] => p.coeff (k+1)) hp
  simp only [coeff_C_mul, coeff_sub, coeff_X_mul, coeff_derivative] at h
  linarith

/-- The normalized expectation of one signed step at fixed winding one is exactly 1/(m+1). -/
theorem walk_normalized_current (m : ℕ) :
    ((X^2 - 1) * walkPolynomial^m).coeff (m+2) /
      (walkPolynomial^(m+1)).coeff (m+2) = 1 / ((m : ℝ) + 1) := by
  have h := walk_current_identity m (m+1)
  push_cast at h
  rw [div_eq_div_iff (walk_winding_one_positive m).ne' (by positivity)]
  linear_combination h

/-- At winding one an insertion of the constant c gives c at every positive time. -/
theorem walk_normalized_constant (m : ℕ) (c : ℝ) :
    (C c * walkPolynomial^(m+1)).coeff (m+2) /
      (walkPolynomial^(m+1)).coeff (m+2) = c := by
  rw [coeff_C_mul, mul_div_cancel_right₀ _ (walk_winding_one_positive m).ne']

end LeanHEP.Topics.StrongCP.Extensions.T001_218

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218
open Real

/-- The probability one-half for each of the steps `+1` and `−1` gives `cos t`. -/
theorem parityWalk_symbol (t : ℝ) :
    (Real.cos t : ℂ) = (Complex.exp ((t : ℂ) * Complex.I) +
      Complex.exp (-(t : ℂ) * Complex.I)) / 2 := by
  simp only [Complex.ofReal_cos, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- The sole algebraic maximum modulo `2π` is nondegenerate. Its negative
is attained at `π`, so the absolute maximum has a second point. -/
theorem parityWalk_extrema :
    (∀ t, Real.cos t ≤ 1 ∧ (Real.cos t = 1 ↔ ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = t)) ∧
      iteratedDeriv 2 Real.cos 0 = -1 ∧ Real.cos Real.pi = -1 := by
  refine ⟨fun t => ⟨Real.cos_le_one _, Real.cos_eq_one_iff t⟩, ?_, Real.cos_pi⟩
  simp [iteratedDeriv_succ]

theorem parityWalk_winding_zero_integral (N : ℕ) :
    windingCoefficient 0 (fun t => (Real.cos t : ℂ) ^ N) =
      (2 * Real.pi)⁻¹ • ((∫ t in -Real.pi..Real.pi, Real.cos t ^ N : ℝ) : ℂ) := by
  simp only [windingCoefficient, windingPhase, Int.cast_zero, neg_zero, zero_mul,
    Complex.ofReal_zero, Complex.exp_zero, one_mul, ← Complex.ofReal_pow, intervalIntegral.integral_ofReal]

/-- An odd number of nearest-neighbour steps without holding cannot return to
winding zero. This also follows directly by integrating the odd power on the circle. -/
theorem parityWalk_winding_zero_odd (m : ℕ) :
    windingCoefficient 0 (fun t => (Real.cos t : ℂ) ^ (2*m+1)) = 0 := by
  have h : (∫ t in -Real.pi..Real.pi, Real.cos t ^ (2*m+1)) = 0 := by
    simpa using (@integral_sin_pow_mul_cos_pow_odd (-Real.pi) Real.pi 0 m)
  rw [parityWalk_winding_zero_integral, h]; simp

theorem parityWalk_even_integral (m : ℕ) :
    (∫ t in -Real.pi..Real.pi, Real.cos t ^ (2*m)) =
      (2 * Real.pi) * ((m.centralBinom : ℝ) / 4^m) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    have hb : ((m : ℝ)+1) * ((m+1).centralBinom : ℝ) =
        2*(2*(m : ℝ)+1) * (m.centralBinom : ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hden : 2*(m : ℝ)+2 ≠ 0 := by positivity
    have ratio : (2*(m : ℝ)+1) / (2*(m : ℝ)+2) * ((m.centralBinom : ℝ) / 4^m) =
        ((m+1).centralBinom : ℝ) / 4^(m+1) := by
      rw [pow_succ]
      field_simp
      linarith
    rw [show 2 * (m+1) = 2*m+2 by omega, integral_cos_pow, ih]
    simp only [Real.sin_pi, Real.sin_neg, neg_zero, mul_zero, sub_zero, zero_div, zero_add,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [← ratio]; ring

/-- At time `2m` the same amplitude is the central binomial return probability. -/
theorem parityWalk_winding_zero_even (m : ℕ) :
    windingCoefficient 0 (fun t => (Real.cos t : ℂ) ^ (2*m)) = (m.centralBinom : ℂ) / 4^m := by
  rw [parityWalk_winding_zero_integral, parityWalk_even_integral, Complex.real_smul]
  push_cast
  field_simp

end LeanHEP.Topics.StrongCP.Extensions.T001_218

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218
open Filter Real
open scoped Topology

/-- The two equal-modulus stationary points double the even-time prefactor.
The odd subsequence has zero amplitude by `parityWalk_winding_zero_odd`. -/
theorem parityWalk_even_prefactor :
    Tendsto (fun m : ℕ => Real.sqrt (2*(m : ℝ)) •
      windingCoefficient 0 (fun t => (Real.cos t : ℂ) ^ (2*m))) atTop
      (𝓝 ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ)) := by
  have hdiv : Tendsto (fun m : ℕ => (1 : ℝ)/(2*(m : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds)
  have h := (hdiv.const_sub 1).div Real.Wallis.tendsto_W_nhds_pi_div_two
    (show Real.pi / 2 ≠ 0 by positivity)
  have hlim : (1 - 0) / (Real.pi / 2) = 2/Real.pi := by ring
  rw [hlim] at h
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp h.sqrt).congr
  intro m
  have hfac : (m.centralBinom : ℝ) * (m.factorial : ℝ) ^ 2 = ((2*m).factorial : ℝ) := by
    have H := Nat.add_choose_mul_factorial_mul_factorial m m
    rw [← two_mul] at H
    exact_mod_cast (show m.centralBinom * m.factorial ^ 2 = (2*m).factorial by simpa [sq, Nat.mul_assoc, Nat.centralBinom] using H)
  have hpow : (2 : ℝ)^(4*m) = (4^m : ℝ)^2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul, show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1; omega
  have hcb : (m.centralBinom : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero m
  have ht : 2*(m : ℝ)+1 ≠ 0 := by positivity
  have hrad : (1 - 1/(2*(m : ℝ)+1)) / Real.Wallis.W m =
      (Real.sqrt (2*(m : ℝ)) * ((m.centralBinom : ℝ) / 4^m))^2 := by
    rw [Real.Wallis.W_eq_factorial_ratio, ← hfac, hpow, mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ 2*(m : ℝ) by positivity)]
    field_simp [hcb]
    ring
  change (↑(Real.sqrt ((1 - 1 / (2 * (m : ℝ) + 1)) / Real.Wallis.W m)) : ℂ) = _
  rw [hrad, Real.sqrt_sq (by positivity), parityWalk_winding_zero_even, Complex.real_smul]
  push_cast
  rfl

end LeanHEP.Topics.StrongCP.Extensions.T001_218

namespace LeanHEP.Topics.StrongCP.Extensions.T001_218

def fixedAngle_spectral_sum_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-74"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_218.fixedAngle_spectral_sum"
  kind := .claim
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "reply_to_recents.tex", lineStart := 323, lineEnd := 327 }
  assumptions := ["Ai:2024cnp#ASSUMP-35", "Ai:2024cnp#ASSUMP-36"]
  validityLimits := ["Ai:2024cnp#LIMIT-25"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def fixedAngle_signed_periphery_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-75"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_218.fixedAngle_signed_periphery"
  kind := .claim
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "reply_to_recents.tex", lineStart := 327, lineEnd := 327 }
  assumptions := ["Ai:2024cnp#ASSUMP-37"]
  validityLimits := ["Ai:2024cnp#LIMIT-25"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def fixedWinding_asymptotic_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-77"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_218.fixedWinding_asymptotic"
  kind := .claim
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "reply_to_recents.tex", lineStart := 331, lineEnd := 331 }
  assumptions := ["Ai:2024cnp#ASSUMP-37", "Ai:2024cnp#ASSUMP-38"]
  validityLimits := ["Ai:2024cnp#LIMIT-26"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def walk_normalized_current_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-77"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_218.walk_normalized_current"
  kind := .claim
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "reply_to_recents.tex", lineStart := 331, lineEnd := 331 }
  assumptions := ["Ai:2024cnp#ASSUMP-37", "Ai:2024cnp#ASSUMP-38"]
  validityLimits := ["Ai:2024cnp#LIMIT-26"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_218
namespace LeanHEP.Topics.StrongCP.Extensions.T001_218
open Real Set Filter

/-- For step weights `1,3,1`, every fixed winding has the same leading coefficient
`√(5/(4π))` after division by `5^N/√N`. The absolute scaled error is `O(1/N)`. -/
theorem walk_winding_prefactor (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ‖Real.sqrt N • (windingCoefficient k (fun t => (walkSymbol t : ℂ)^N) / (5 : ℂ)^N) -
        (Real.sqrt (5 / (4 * Real.pi)) : ℂ)‖ ≤ C / N := by
  let w := fun t => walkSymbol t / 5
  have hw : ContDiff ℝ 4 w := by unfold w walkSymbol; fun_prop
  have he (t : ℝ) : w (-t) = w t := by simp [w, walkSymbol]
  have h0 : w 0 = 1 := by norm_num [w, walkSymbol]
  have hc : iteratedDeriv 2 w 0 = -(2/5 : ℝ) := by
    rw [show w = (walkSymbol · / 5) by rfl, iteratedDeriv_div_const]
    have h := walkSymbol_curvature
    norm_num [iteratedDeriv_succ, h]
  have hstrict (t : ℝ) (ht : t ∈ Ioc 0 Real.pi) : |w t| < 1 := by
    have hl := walkSymbol_lower t
    have hcos := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) (Ioc_subset_Icc_self ht) ht.1
    rw [Real.cos_zero] at hcos
    unfold w
    rw [abs_of_pos (div_pos (by linarith) (by norm_num)), div_lt_one (by norm_num)]
    unfold walkSymbol
    linarith
  obtain ⟨C,hC,H⟩ := smoothWindingBand_saddle (a := fun _ => (1 : ℂ)) k hw contDiff_const
    he h0 (by norm_num : (0 : ℝ) < 2/5) Real.pi_pos hc hstrict
  have hp : (Real.sqrt (2*Real.pi*(2/5)))⁻¹ = Real.sqrt (5/(4*Real.pi)) := by
    rw [← Real.sqrt_inv]; congr 1; field_simp [Real.pi_ne_zero]; ring
  refine ⟨C,hC, ?_⟩
  filter_upwards [H] with N hN
  have heq : windingCoefficient k (fun t => (walkSymbol t : ℂ)^N) =
      windingCoefficient k (cutBand Real.pi 5 w (fun _ => 1) N) := by
    unfold windingCoefficient
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at ht
    have hwt : 5 * w t = walkSymbol t := by dsimp [w]; ring
    simp only [cutBand, Set.indicator_of_mem ht, hwt, Complex.real_smul, Complex.ofReal_pow, mul_one]
  rw [heq, ← Complex.ofReal_ofNat (n := 5), cutBand_winding le_rfl (by norm_num : (0 : ℝ) < 5)]
  simpa only [hp, Complex.real_smul, mul_one] using hN

end LeanHEP.Topics.StrongCP.Extensions.T001_218
