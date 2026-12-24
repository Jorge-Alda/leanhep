import LeanHEP.Topics.StrongCP.Extensions.T001_136
import LeanHEP.Common.Provenance

/-!
# Unitary and Wick-rotated trace ratios, genuine convergence, spectral-gap rates, and disconnected graphs

Ai:2024cnp, reply_to_recents.tex L131–166 (EQ-18, EQ-19, ASSUMP-09 and LIMIT-08).
Extends T001-113, T001-123 and T001-136 on finite-dimensional matrices and finite graphs with a finite group.

* `wick_converges`, `wick_small_N_zero`: for Hermitian `H` on a nonempty finite set and `dt > 0, ε > 0`,
  the Wick-rotated trace `(wickOp hH dt ε ^ N).trace` is eventually nonzero (though it may vanish at small `N`),
  and `traceRatio P (wickOp hH dt ε)` converges to the ground-eigenspace average of `P`.
* `unitary_genuine_converges_iff`, `unitary_constant_spectrum_converges`,
  `unitary_zero_den_alternates`, `unitary_nonvanishing_oscillates`, `unitary_identity_fails_at_zeros`:
  for unitary `U = wickOp hH dt 0`, genuine convergence requires eventual denominator nonvanishing and
  equal `P`-fraction across every distinct eigenspace of `U`; explicit 2×2 and 3×3 witnesses show oscillation
  both with and without denominator zeros.
* `eventually_trace_ne_zero_iff`, `genuine_converges_iff`, `symmetric_no_genuine_convergence`,
  `symmetric_junk_witness`: separates genuine convergence (`∀ᶠ N, (S^N).trace ≠ 0`) from Lean's totalized
  `x / 0 = 0` convention in `T001_136.ratio_converges_iff_symmetric`.
* `ratio_tendsto_one_genuine`, `spectral_gap_rate`, `nested_spectral_gap_rate`,
  `graph_spectral_gap_rate`: exposes eventual denominator nonvanishing and explicit `O((ρ₂/ρ)^N)` bounds.
* `simple_top_eigenvector_character`, `simple_top_char_proj_limit`, `positive_power_char_proj_limit`,
  `unitary_sign_character_witness`: classifies `traceRatio (proj U χ) S` for Hermitian `S` with a
  simple nonzero max-modulus eigenvalue (`ρ > 0`) and 1D characters `χ`.
* `disconnected_full_orbits`, `disconnected_interior_orbits`, `disconnected_rank_difference`,
  `disconnected_projectors_agree_iff`, `connected_interior_trivial_iff`, `connected_full_trivial_iff`,
  `connected_graph_trace_eq_iff`: extends orbit counts and projector agreement to arbitrary (possibly
  disconnected or empty) finite graphs, and simplifies `T001_136.graph_trace_eq_iff` on connected graphs.

No continuum gauge group, functional integral, or continuum time limit is constructed.

@Jorge-Alda | gemini-4-neon | high
-/

open Matrix LeanHEP Filter Topology
open scoped ComplexOrder
open LeanHEP.Topics.StrongCP.Extensions.T001_113
open LeanHEP.Topics.StrongCP.Extensions.T001_123
open LeanHEP.Topics.StrongCP.Extensions.T001_136

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_144

/-! ## Section 1: Unitary and Wick-rotated evolution trace ratios -/

section UnitaryAndWick

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Exponential evolution operator `exp((-i - ε) dt H)` defined via the spectral decomposition of
Hermitian `H`. At `ε = 0` this is unitary `exp(-i dt H)`; at `ε > 0` it is the Wick-rotated operator. -/
def wickOp {H : Matrix X X ℂ} (hH : H.IsHermitian) (dt ε : ℝ) : Matrix X X ℂ :=
  eigenMatrix hH *
    diagonal (fun i => Complex.exp (((-(ε : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ))) *
    (eigenMatrix hH)ᴴ

theorem wickOp_pow {H : Matrix X X ℂ} (hH : H.IsHermitian) (dt ε : ℝ) (N : ℕ) :
    (wickOp hH dt ε) ^ N =
      eigenMatrix hH *
        diagonal (fun i =>
          Complex.exp (((-(ε : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ)) ^ N) *
        (eigenMatrix hH)ᴴ := by
  let D : X → ℂ := fun i =>
    Complex.exp (((-(ε : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ))
  change (wickOp hH dt ε) ^ N = eigenMatrix hH * diagonal (fun i => D i ^ N) * (eigenMatrix hH)ᴴ
  induction N with
  | zero =>
    simp only [pow_zero, diagonal_one, Matrix.mul_one, eigenMatrix_mul_star]
  | succ n ih =>
    calc (wickOp hH dt ε) ^ (n + 1)
        = (eigenMatrix hH * diagonal (fun i => D i ^ n) * (eigenMatrix hH)ᴴ) *
            (eigenMatrix hH * diagonal D * (eigenMatrix hH)ᴴ) := by rw [pow_succ, ih, wickOp]
      _ = eigenMatrix hH * diagonal (fun i => D i ^ n) *
            ((eigenMatrix hH)ᴴ * eigenMatrix hH) * diagonal D * (eigenMatrix hH)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = eigenMatrix hH * (diagonal (fun i => D i ^ n) * diagonal D) * (eigenMatrix hH)ᴴ := by
          rw [eigenMatrix_star_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = eigenMatrix hH * diagonal (fun i => D i ^ (n + 1)) * (eigenMatrix hH)ᴴ := by
          rw [diagonal_mul_diagonal]
          rfl

/-- At `ε = 0`, `wickOp hH dt 0` is unitary. -/
theorem wickOp_unitary {H : Matrix X X ℂ} (hH : H.IsHermitian) (dt : ℝ) :
    (wickOp hH dt 0)ᴴ * wickOp hH dt 0 = 1 ∧ wickOp hH dt 0 * (wickOp hH dt 0)ᴴ = 1 := by
  let D : X → ℂ := fun i =>
    Complex.exp (((-(0 : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ))
  have hwick : wickOp hH dt 0 = eigenMatrix hH * diagonal D * (eigenMatrix hH)ᴴ := by
    simp [wickOp, D]
  have hd : ∀ i, star (D i) * D i = 1 := by
    intro i
    dsimp only [D]
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hsum :
        starRingEnd ℂ (((-(0 : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ)) +
          ((-(0 : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ) = 0 := by
      simp [map_mul, Complex.conj_ofReal]
    rw [hsum, Complex.exp_zero]
  have hstar : (wickOp hH dt 0)ᴴ =
      eigenMatrix hH * diagonal (fun i => star (D i)) * (eigenMatrix hH)ᴴ := by
    rw [hwick, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, Matrix.mul_assoc]
    rfl
  constructor
  · calc (wickOp hH dt 0)ᴴ * wickOp hH dt 0
        = eigenMatrix hH * diagonal (fun i => star (D i)) *
            ((eigenMatrix hH)ᴴ * eigenMatrix hH) * diagonal D * (eigenMatrix hH)ᴴ := by
          rw [hstar, hwick]; simp only [Matrix.mul_assoc]
      _ = eigenMatrix hH * (diagonal (fun i => star (D i)) * diagonal D) * (eigenMatrix hH)ᴴ := by
          rw [eigenMatrix_star_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = eigenMatrix hH * 1 * (eigenMatrix hH)ᴴ := by
          rw [diagonal_mul_diagonal]
          have : diagonal (fun i => star (D i) * D i) = 1 := by
            rw [← diagonal_one]; congr 1; funext i; exact hd i
          rw [this]
      _ = 1 := by rw [Matrix.mul_one, eigenMatrix_mul_star]
  · calc wickOp hH dt 0 * (wickOp hH dt 0)ᴴ
        = eigenMatrix hH * diagonal D *
            ((eigenMatrix hH)ᴴ * eigenMatrix hH) * diagonal (fun i => star (D i)) * (eigenMatrix hH)ᴴ := by
          rw [hstar, hwick]; simp only [Matrix.mul_assoc]
      _ = eigenMatrix hH * (diagonal D * diagonal (fun i => star (D i))) * (eigenMatrix hH)ᴴ := by
          rw [eigenMatrix_star_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = eigenMatrix hH * 1 * (eigenMatrix hH)ᴴ := by
          rw [diagonal_mul_diagonal]
          have : diagonal (fun i => D i * star (D i)) = 1 := by
            rw [← diagonal_one]; congr 1; funext i; rw [mul_comm]; exact hd i
          rw [this]
      _ = 1 := by rw [Matrix.mul_one, eigenMatrix_mul_star]

/-- Complex diagonal weight `⟨uᵢ, P uᵢ⟩` in the eigenbasis of `H`. -/
def cWeight {H : Matrix X X ℂ} (hH : H.IsHermitian) (P : Matrix X X ℂ) (i : X) : ℂ :=
  ((eigenMatrix hH)ᴴ * P * eigenMatrix hH) i i

theorem cWeight_one {H : Matrix X X ℂ} (hH : H.IsHermitian) (i : X) :
    cWeight hH 1 i = 1 := by
  rw [cWeight, Matrix.mul_one, eigenMatrix_star_mul, one_apply_eq]

theorem cWeight_sum {H : Matrix X X ℂ} (hH : H.IsHermitian) (P : Matrix X X ℂ) :
    ∑ i, cWeight hH P i = P.trace := by
  change ((eigenMatrix hH)ᴴ * P * eigenMatrix hH).trace = P.trace
  rw [trace_mul_cycle, eigenMatrix_mul_star, Matrix.one_mul]

theorem wickOp_trace_mul {H : Matrix X X ℂ} (hH : H.IsHermitian) (P : Matrix X X ℂ)
    (dt ε : ℝ) (N : ℕ) :
    (P * (wickOp hH dt ε) ^ N).trace =
      ∑ i, cWeight hH P i *
        Complex.exp (((-(ε : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ)) ^ N := by
  rw [wickOp_pow, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_diagonal, cWeight]

theorem wickOp_trace {H : Matrix X X ℂ} (hH : H.IsHermitian) (dt ε : ℝ) (N : ℕ) :
    ((wickOp hH dt ε) ^ N).trace =
      ∑ i, Complex.exp (((-(ε : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ)) ^ N := by
  have h := wickOp_trace_mul hH 1 dt ε N
  rw [Matrix.one_mul] at h
  simpa [cWeight_one] using h

/-- For Hermitian `H` on a nonempty finite set, `dt > 0`, `ε > 0`, and any matrix `P`, the
Wick-rotated trace `(wickOp hH dt ε ^ N).trace` is eventually nonzero and the trace ratio converges
to the average of `P` over the minimal-eigenvalue subspace of `H`. -/
theorem wick_converges [Nonempty X] {H : Matrix X X ℂ} (hH : H.IsHermitian)
    (P : Matrix X X ℂ) {dt ε E₀ : ℝ} (hdt : 0 < dt) (hε : 0 < ε)
    (hmin : ∀ i, E₀ ≤ hH.eigenvalues i) (hex : ∃ i, hH.eigenvalues i = E₀) :
    (∀ᶠ N in atTop, ((wickOp hH dt ε) ^ N).trace ≠ 0) ∧
      Tendsto (traceRatio P (wickOp hH dt ε)) atTop
        (𝓝 ((∑ i with hH.eigenvalues i = E₀, cWeight hH P i) /
          ((Finset.univ.filter fun i => hH.eigenvalues i = E₀).card : ℂ))) := by
  set z : ℂ := (-(ε : ℂ) - Complex.I) * (dt : ℂ)
  have hbase_ne (N : ℕ) : Complex.exp (z * (E₀ : ℂ)) ^ N ≠ 0 :=
    pow_ne_zero N (Complex.exp_ne_zero _)
  have hfac (f : X → ℂ) (N : ℕ) :
      (∑ i, f i * Complex.exp (z * (hH.eigenvalues i : ℂ)) ^ N) / Complex.exp (z * (E₀ : ℂ)) ^ N =
        ∑ i, f i * Complex.exp (z * ((hH.eigenvalues i - E₀ : ℝ) : ℂ)) ^ N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_assoc, ← div_pow, ← Complex.exp_sub]
    congr 2
    push_cast
    ring
  have hterm (f : X → ℂ) :
      Tendsto (fun N : ℕ =>
        ∑ i, f i * Complex.exp (z * ((hH.eigenvalues i - E₀ : ℝ) : ℂ)) ^ N) atTop
        (𝓝 (∑ i with hH.eigenvalues i = E₀, f i)) := by
    have hlim : ∑ i with hH.eigenvalues i = E₀, f i =
        ∑ i, if hH.eigenvalues i = E₀ then f i else 0 := by
      rw [Finset.sum_filter]
    rw [hlim]
    refine tendsto_finsetSum _ fun i _ => ?_
    split_ifs with hi
    · simp [hi]
    · have hgt : 0 < hH.eigenvalues i - E₀ := sub_pos.mpr (lt_of_le_of_ne (hmin i) (Ne.symm hi))
      have hnorm : ‖Complex.exp (z * ((hH.eigenvalues i - E₀ : ℝ) : ℂ))‖ < 1 := by
        rw [Complex.norm_exp]
        have hre : (z * ((hH.eigenvalues i - E₀ : ℝ) : ℂ)).re =
            -(ε * dt * (hH.eigenvalues i - E₀)) := by
          simp [z, Complex.mul_re, Complex.sub_re, Complex.sub_im]
        rw [hre]
        exact Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hε hdt])
      have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
      simpa using h0.const_mul (f i)
  have hcard_pos : 0 < (Finset.univ.filter fun i => hH.eigenvalues i = E₀).card := by
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hcard_ne : ((Finset.univ.filter fun i => hH.eigenvalues i = E₀).card : ℂ) ≠ 0 := by
    exact_mod_cast hcard_pos.ne'
  have hden := hterm (fun _ => (1 : ℂ))
  have hden_lim : ∑ i with hH.eigenvalues i = E₀, (1 : ℂ) =
      ((Finset.univ.filter fun i => hH.eigenvalues i = E₀).card : ℂ) := by
    simp
  rw [hden_lim] at hden
  have hnum := hterm (cWeight hH P)
  have hne : ∀ᶠ N in atTop, ((wickOp hH dt ε) ^ N).trace ≠ 0 := by
    filter_upwards [hden.eventually_ne hcard_ne] with N hN h0
    apply hN
    rw [← hfac (fun _ => (1 : ℂ)) N]
    have htr : ∑ i, (1 : ℂ) * Complex.exp (z * (hH.eigenvalues i : ℂ)) ^ N = 0 := by
      simpa [wickOp_trace, z] using h0
    rw [htr, zero_div]
  refine ⟨hne, ?_⟩
  have hdiv := hnum.div hden hcard_ne
  refine hdiv.congr fun N => ?_
  simp only [Pi.div_apply, traceRatio, wickOp_trace_mul, wickOp_trace]
  rw [← hfac (cWeight hH P) N, ← hfac (fun _ => (1 : ℂ)) N]
  have h1s : (∑ i, (1 : ℂ) * Complex.exp (z * (hH.eigenvalues i : ℂ)) ^ N) =
      ∑ i, Complex.exp (z * (hH.eigenvalues i : ℂ)) ^ N := by simp
  rw [h1s, div_div_div_cancel_right₀ (hbase_ne N)]

/-- Even for `ε > 0`, the Wick-rotated trace can vanish at a small positive power `N = 1`.
On `Fin 3` with `H = diag(0, 1, 1)`, `dt = π`, `ε = log 2 / π`, `tr(U_ε^1) = 1 + 2(-1/2) = 0`. -/
theorem wick_small_N_zero :
    ∃ (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian),
      0 < Real.pi ∧ 0 < Real.log 2 / Real.pi ∧
      ((wickOp hH Real.pi (Real.log 2 / Real.pi)) ^ 1).trace = 0 := by
  let H : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![0, 1, 1]
  have hH : H.IsHermitian := by
    refine isHermitian_diagonal_iff.mpr fun i => ?_
    fin_cases i <;> simp [IsSelfAdjoint]
  have hε : 0 < Real.log 2 / Real.pi := div_pos (Real.log_pos (by norm_num)) Real.pi_pos
  refine ⟨H, hH, Real.pi_pos, hε, ?_⟩
  rw [pow_one]
  have htr := wickOp_trace hH Real.pi (Real.log 2 / Real.pi) 1
  rw [pow_one] at htr
  -- Determine the eigenvalues of `diagonal ![0, 1, 1]` via characteristic polynomial or trace of H, H^2, H^3
  -- Actually simpler: prove directly that `wickOp hH Real.pi (Real.log 2 / Real.pi) = diagonal ![1, -1/2, -1/2]`!
  have hspec : ∀ i : Fin 3, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    have hcol_ne : ∃ j : Fin 3, eigenMatrix hH j i ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := congrFun (congrFun (eigenMatrix_star_mul hH) i) i
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun j _ => by rw [h j, mul_zero], one_apply_eq] at h1
      exact zero_ne_one h1
    obtain ⟨j, hj⟩ := hcol_ne
    have hmul := congrFun (congrFun (pow_mul_eigen hH 1) j) i
    rw [pow_one, mul_diagonal] at hmul
    simp only [H, diagonal_mul, pow_one] at hmul
    fin_cases j
    · have h0 : (0 : ℂ) * eigenMatrix hH 0 i = eigenMatrix hH 0 i * (hH.eigenvalues i : ℂ) := hmul
      rw [zero_mul] at h0
      left
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left hj)
    · have h1 : (1 : ℂ) * eigenMatrix hH 1 i = eigenMatrix hH 1 i * (hH.eigenvalues i : ℂ) := hmul
      rw [one_mul] at h1
      right
      have : (hH.eigenvalues i : ℂ) = 1 := mul_left_cancel₀ hj (by rw [mul_one]; exact h1.symm)
      exact_mod_cast this
    · have h2 : (1 : ℂ) * eigenMatrix hH 2 i = eigenMatrix hH 2 i * (hH.eigenvalues i : ℂ) := hmul
      rw [one_mul] at h2
      right
      have : (hH.eigenvalues i : ℂ) = 1 := mul_left_cancel₀ hj (by rw [mul_one]; exact h2.symm)
      exact_mod_cast this
  have htrH : ∑ i : Fin 3, hH.eigenvalues i = 2 := by
    have h1 := trace_weights_one hH 1
    rw [pow_one] at h1
    have h2 : H.trace = 2 := by
      simp only [H, Matrix.trace, diag_apply, diagonal_apply_eq, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    rw [h2, powerSum] at h1
    simp only [one_mul, pow_one] at h1
    exact_mod_cast h1.symm
  have hexp0 : Complex.exp (((-((Real.log 2 / Real.pi : ℝ) : ℂ) - Complex.I) * (Real.pi : ℂ)) * (0 : ℂ)) = 1 := by
    simp
  have hexp1 : Complex.exp (((-((Real.log 2 / Real.pi : ℝ) : ℂ) - Complex.I) * (Real.pi : ℂ)) * (1 : ℂ)) =
      -(1 / 2 : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have harg : ((-(Real.log 2 / Real.pi : ℝ) : ℂ) - Complex.I) * (Real.pi : ℂ) * 1 =
        (-(Real.log 2 : ℝ) : ℂ) + -(Real.pi * Complex.I) := by
      push_cast
      field_simp [hpi]
      ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, ← Complex.ofReal_exp,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Complex.exp_pi_mul_I]
    push_cast
    ring
  rw [htr]
  have hsum_val : ∀ i : Fin 3,
      Complex.exp (((-((Real.log 2 / Real.pi : ℝ) : ℂ) - Complex.I) * (Real.pi : ℂ)) *
        (hH.eigenvalues i : ℂ)) =
        1 - (3 / 2 : ℂ) * (hH.eigenvalues i : ℂ) := by
    intro i
    rcases hspec i with hi | hi
    · rw [hi, Complex.ofReal_zero, hexp0]; ring
    · rw [hi, Complex.ofReal_one, hexp1]; ring
  simp only [pow_one, hsum_val, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Complex.ofReal_sum, htrH]
  push_cast
  ring

/-- Cesàro independence on the unit circle: if distinct unit-modulus numbers `w_a` satisfy
`∑_a c_a w_a^N → 0`, then every coefficient `c_a` vanishes. -/
theorem cesaro_unit_circle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w c : ι → ℂ} (hw : ∀ a, ‖w a‖ = 1) (hinj : Function.Injective w)
    (h0 : Tendsto (fun N : ℕ => ∑ a, c a * w a ^ N) atTop (𝓝 0)) (b : ι) :
    c b = 0 := by
  have hwb_ne : w b ≠ 0 := norm_ne_zero_iff.mp (by rw [hw b]; exact one_ne_zero)
  have havg_term (a : ι) :
      Tendsto (fun M : ℕ => ((M : ℂ)⁻¹) * ∑ N ∈ Finset.range M, (w a / w b) ^ N) atTop
        (𝓝 (if a = b then (1 : ℂ) else 0)) := by
    split_ifs with hab
    · subst hab
      have h1 (M : ℕ) (hM : 0 < M) :
          ((M : ℂ)⁻¹) * ∑ N ∈ Finset.range M, (w a / w a) ^ N = 1 := by
        have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        simp [div_self hwb_ne, inv_mul_cancel₀ hMc]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop 0] with M hM
        exact (h1 M hM).symm)
    · have hne : w a / w b ≠ 1 := by
        intro h
        exact hab (hinj (by rw [div_eq_one_iff_eq hwb_ne] at h; exact h))
      have hnorm : ‖w a / w b‖ = 1 := by rw [norm_div, hw a, hw b, div_one]
      have hbound (M : ℕ) :
          ‖((M : ℂ)⁻¹) * ∑ N ∈ Finset.range M, (w a / w b) ^ N‖ ≤
            (2 / ‖w a / w b - 1‖) * (M : ℝ)⁻¹ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast, geom_sum_eq hne, norm_div]
        have hnum : ‖(w a / w b) ^ M - 1‖ ≤ 2 := by
          calc ‖(w a / w b) ^ M - 1‖ ≤ ‖(w a / w b) ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 1 + 1 := by rw [norm_pow, hnorm, one_pow, norm_one]
            _ = 2 := by norm_num
        have hd : 0 < ‖w a / w b - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hdiv : ‖(w a / w b) ^ M - 1‖ / ‖w a / w b - 1‖ ≤ 2 / ‖w a / w b - 1‖ :=
          div_le_div_of_nonneg_right hnum hd.le
        calc (M : ℝ)⁻¹ * (‖(w a / w b) ^ M - 1‖ / ‖w a / w b - 1‖)
            ≤ (M : ℝ)⁻¹ * (2 / ‖w a / w b - 1‖) := mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (2 / ‖w a / w b - 1‖) * (M : ℝ)⁻¹ := mul_comm _ _
      have hlim : Tendsto (fun M : ℕ => (2 / ‖w a / w b - 1‖) * (M : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (2 / ‖w a / w b - 1‖)
      exact squeeze_zero_norm hbound hlim
  have hlhs : Tendsto (fun M : ℕ =>
      ((M : ℂ)⁻¹) * ∑ N ∈ Finset.range M, (∑ a, c a * w a ^ N) * (w b)⁻¹ ^ N) atTop (𝓝 (c b)) := by
    have hcb : c b = ∑ a, c a * (if a = b then (1 : ℂ) else 0) := by simp
    rw [hcb]
    have hsum := tendsto_finsetSum Finset.univ fun a _ => (havg_term a).const_mul (c a)
    refine hsum.congr fun M => ?_
    calc ∑ a, c a * ((M : ℂ)⁻¹ * ∑ N ∈ Finset.range M, (w a / w b) ^ N)
        = ∑ a, ∑ N ∈ Finset.range M, c a * ((M : ℂ)⁻¹ * (w a / w b) ^ N) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ N ∈ Finset.range M, ∑ a, c a * ((M : ℂ)⁻¹ * (w a / w b) ^ N) := Finset.sum_comm
      _ = (M : ℂ)⁻¹ * ∑ N ∈ Finset.range M, (∑ a, c a * w a ^ N) * (w b)⁻¹ ^ N := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun N _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [div_eq_mul_inv, mul_pow]
          ring
  have hrhs : Tendsto (fun M : ℕ =>
      ((M : ℂ)⁻¹) * ∑ N ∈ Finset.range M, (∑ a, c a * w a ^ N) * (w b)⁻¹ ^ N) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at h0 ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := h0 (ε / 2) (half_pos hε)
    let B : ℝ := ∑ N ∈ Finset.range K, ‖∑ a, c a * w a ^ N‖
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * B / ε)
    refine ⟨max (max K M₀) 1, fun M hM => ?_⟩
    have hMK : K ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)
    have hMM₀ : M₀ ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM)
    have hMpos : (0 : ℝ) < M := by
      have : 1 ≤ M := le_trans (le_max_right _ _) hM
      exact_mod_cast (by omega : 0 < M)
    rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast]
    have hnorm_sum : ‖∑ N ∈ Finset.range M, (∑ a, c a * w a ^ N) * (w b)⁻¹ ^ N‖ ≤
        B + (M : ℝ) * (ε / 2) := by
      calc ‖∑ N ∈ Finset.range M, (∑ a, c a * w a ^ N) * (w b)⁻¹ ^ N‖
          ≤ ∑ N ∈ Finset.range M, ‖(∑ a, c a * w a ^ N) * (w b)⁻¹ ^ N‖ := norm_sum_le _ _
        _ = ∑ N ∈ Finset.range M, ‖∑ a, c a * w a ^ N‖ := by
            refine Finset.sum_congr rfl fun N _ => ?_
            rw [norm_mul, norm_pow, norm_inv, hw b, inv_one, one_pow, mul_one]
        _ = ∑ N ∈ Finset.range K, ‖∑ a, c a * w a ^ N‖ +
            ∑ N ∈ Finset.Ico K M, ‖∑ a, c a * w a ^ N‖ :=
            (Finset.sum_range_add_sum_Ico _ hMK).symm
        _ ≤ B + ∑ _N ∈ Finset.Ico K M, (ε / 2) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun N hN => ?_)
            have hKN : K ≤ N := (Finset.mem_Ico.mp hN).1
            simpa [dist_zero_right] using (hK N hKN).le
        _ = B + ((M - K : ℕ) : ℝ) * (ε / 2) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ B + (M : ℝ) * (ε / 2) := by
            gcongr
            exact_mod_cast Nat.sub_le M K
    have hBM : (M : ℝ)⁻¹ * B < ε / 2 := by
      have h1 : 2 * B / ε < M := lt_of_lt_of_le hM₀ (by exact_mod_cast hMM₀)
      have h2 : B < M * (ε / 2) := by
        have := (div_lt_iff₀ hε).mp h1
        linarith
      rw [inv_mul_lt_iff₀ hMpos]
      linarith
    calc (M : ℝ)⁻¹ * ‖∑ N ∈ Finset.range M, (∑ a, c a * w a ^ N) * (w b)⁻¹ ^ N‖
        ≤ (M : ℝ)⁻¹ * (B + (M : ℝ) * (ε / 2)) := mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
      _ = (M : ℝ)⁻¹ * B + ε / 2 := by field_simp [hMpos.ne']
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  exact tendsto_nhds_unique hlhs hrhs

/-- Simultaneous recurrence on the torus: for any finite family of unit-modulus complex numbers `w`,
there is a strictly increasing sequence `N_k` with `w i ^ N_k → 1` for every `i`. -/
theorem exists_simultaneous_recurrence {ι : Type*} [Fintype ι] {w : ι → ℂ} (hw : ∀ i, ‖w i‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Tendsto (fun k => w i ^ φ k) atTop (𝓝 1) := by
  let S : Set (ι → ℂ) := Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hcomp : IsCompact S := isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hmem : ∀ n : ℕ, (fun i => w i ^ n) ∈ S := by
    intro n i _
    simp [Metric.mem_closedBall, dist_zero_right, hw i]
  obtain ⟨z, _, ψ, hψ, hz⟩ := hcomp.tendsto_subseq hmem
  have hcoord : ∀ i, Tendsto (fun k => w i ^ ψ k) atTop (𝓝 (z i)) :=
    fun i => (continuous_apply i).continuousAt.tendsto.comp hz
  have hznorm (i : ι) : ‖z i‖ = 1 := by
    have h1 : Tendsto (fun k => ‖w i ^ ψ k‖) atTop (𝓝 ‖z i‖) :=
      (continuous_norm.tendsto (z i)).comp (hcoord i)
    have h2 : (fun k => ‖w i ^ ψ k‖) = fun _ => (1 : ℝ) := by
      funext k; rw [norm_pow, hw i, one_pow]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Extract gaps `φ k = ψ (b k) - ψ (a k)` strictly increasing with `w i ^ φ k → 1`
  have hstep : ∀ (k : ℕ) (m : ℕ), ∃ d : ℕ, m < d ∧
      ∀ i, ‖w i ^ d - 1‖ < (1 : ℝ) / (k + 1) := by
    intro k m
    have hε : (0 : ℝ) < 1 / (2 * (k + 1 : ℝ)) := by positivity
    have hball : ∀ᶠ n in atTop, ∀ i, ‖w i ^ ψ n - z i‖ < 1 / (2 * (k + 1 : ℝ)) := by
      rw [eventually_all]
      intro i
      refine eventually_atTop.mpr ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcoord i) _ hε
      exact ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
    obtain ⟨P, hP⟩ := eventually_atTop.mp hball
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp (hψ.tendsto_atTop.eventually (eventually_ge_atTop (ψ P + m + 1)))
    let q := max (P + 1) Q
    have hqP : P < q := lt_of_lt_of_le (Nat.lt_succ_self P) (le_max_left _ _)
    have hgap : m < ψ q - ψ P := by
      have h1 : ψ P + m + 1 ≤ ψ q := hQ q (le_max_right _ _)
      omega
    refine ⟨ψ q - ψ P, hgap, fun i => ?_⟩
    have hle : ψ P ≤ ψ q := hψ.monotone hqP.le
    have hwi_ne : w i ≠ 0 := norm_ne_zero_iff.mp (by rw [hw i]; exact one_ne_zero)
    have hdiv : w i ^ (ψ q - ψ P) = w i ^ ψ q / w i ^ ψ P := by
      rw [eq_div_iff (pow_ne_zero _ hwi_ne), ← pow_add, Nat.sub_add_cancel hle]
    have hsub : w i ^ (ψ q - ψ P) - 1 = (w i ^ ψ q - w i ^ ψ P) / w i ^ ψ P := by
      rw [hdiv, div_sub_one (pow_ne_zero _ hwi_ne)]
    rw [hsub, norm_div, norm_pow, hw i, one_pow, div_one]
    calc ‖w i ^ ψ q - w i ^ ψ P‖
        = ‖(w i ^ ψ q - z i) - (w i ^ ψ P - z i)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖w i ^ ψ q - z i‖ + ‖w i ^ ψ P - z i‖ := norm_sub_le _ _
      _ < 1 / (2 * (k + 1 : ℝ)) + 1 / (2 * (k + 1 : ℝ)) :=
          add_lt_add (hP q hqP.le i) (hP P le_rfl i)
      _ = 1 / (k + 1 : ℝ) := by field_simp; ring
  let build : ℕ → ℕ := Nat.rec (hstep 0 0).choose (fun k prev => (hstep (k + 1) prev).choose)
  have hbuild_mono : ∀ k, build k < build (k + 1) :=
    fun k => (hstep (k + 1) (build k)).choose_spec.1
  have hbuild_err : ∀ k i, ‖w i ^ build k - 1‖ < 1 / (k + 1 : ℝ) := by
    intro k i
    cases k with
    | zero => exact (hstep 0 0).choose_spec.2 i
    | succ k => exact (hstep (k + 1) (build k)).choose_spec.2 i
  refine ⟨build, strictMono_nat_of_lt_succ hbuild_mono, fun i => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_eq_norm]
  calc ‖w i ^ build k - 1‖ < 1 / (k + 1 : ℝ) := hbuild_err k i
    _ ≤ 1 / (K + 1 : ℝ) := by gcongr
    _ < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < K + 1)]
        have h1 : 1 < K * ε := by
          have := (div_lt_iff₀ hε).mp hK
          linarith
        nlinarith

/-- Genuine convergence predicate: the denominator is eventually nonzero AND the ratio converges. -/
def GenuineConverges (P S : Matrix X X ℂ) (L : ℂ) : Prop :=
  (∀ᶠ N in atTop, (S ^ N).trace ≠ 0) ∧ Tendsto (traceRatio P S) atTop (𝓝 L)

/-- For unitary `U = wickOp hH dt 0` on a nonempty finite set and any matrix `P`, genuine convergence
of `traceRatio P U` to `L` holds exactly when `(U^N).trace ≠ 0` eventually, `L = P.trace / |X|`,
and every distinct eigenspace of `U` has the same `P`-fraction `L`. -/
theorem unitary_genuine_converges_iff [Nonempty X] {H : Matrix X X ℂ} (hH : H.IsHermitian)
    (P : Matrix X X ℂ) (dt : ℝ) (L : ℂ) :
    GenuineConverges P (wickOp hH dt 0) L ↔
      (∀ᶠ N in atTop, ((wickOp hH dt 0) ^ N).trace ≠ 0) ∧
        L = P.trace / (Fintype.card X : ℂ) ∧
        ∀ w : ℂ,
          ∑ i with Complex.exp ((-Complex.I * (dt : ℂ)) * (hH.eigenvalues i : ℂ)) = w, cWeight hH P i =
            L * ((Finset.univ.filter fun i =>
              Complex.exp ((-Complex.I * (dt : ℂ)) * (hH.eigenvalues i : ℂ)) = w).card : ℂ) := by
  let phase : X → ℂ := fun i => Complex.exp ((-Complex.I * (dt : ℂ)) * (hH.eigenvalues i : ℂ))
  have hphase_eq (i : X) :
      Complex.exp (((-((0 : ℝ) : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ)) = phase i := by
    simp [phase]
  have hphase_norm (i : X) : ‖phase i‖ = 1 := by
    simp only [phase, Complex.norm_exp]
    have : ((-Complex.I * (dt : ℂ)) * (hH.eigenvalues i : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [this, Real.exp_zero]
  have hnum (N : ℕ) : (P * (wickOp hH dt 0) ^ N).trace = ∑ i, cWeight hH P i * phase i ^ N := by
    rw [wickOp_trace_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hphase_eq]
  have hden (N : ℕ) : ((wickOp hH dt 0) ^ N).trace = ∑ i, phase i ^ N := by
    rw [wickOp_trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hphase_eq]
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · rintro ⟨hne, htend⟩
    obtain ⟨φ, hφ_mono, hφ⟩ := exists_simultaneous_recurrence hphase_norm
    have hnum_sub : Tendsto (fun k => (P * (wickOp hH dt 0) ^ φ k).trace) atTop (𝓝 P.trace) := by
      simp only [hnum, ← cWeight_sum hH P]
      refine tendsto_finsetSum _ fun i _ => ?_
      simpa using (hφ i).const_mul (cWeight hH P i)
    have hden_sub : Tendsto (fun k => ((wickOp hH dt 0) ^ φ k).trace) atTop (𝓝 (Fintype.card X : ℂ)) := by
      simp only [hden]
      have h1 : (Fintype.card X : ℂ) = ∑ _i : X, (1 : ℂ) := by simp
      rw [h1]
      exact tendsto_finsetSum _ fun i _ => hφ i
    have hratio_sub := hnum_sub.div hden_sub hcard_ne
    have hL : L = P.trace / (Fintype.card X : ℂ) :=
      tendsto_nhds_unique (htend.comp hφ_mono.tendsto_atTop) hratio_sub
    refine ⟨hne, hL, ?_⟩
    -- Apply Cesàro independence to the fiberwise sum over the distinct values of `phase`
    let W : Finset ℂ := Finset.univ.image phase
    let c : W → ℂ := fun w =>
      (∑ i with phase i = w.1, cWeight hH P i) -
        L * ((Finset.univ.filter fun i => phase i = w.1).card : ℂ)
    have hfiber (N : ℕ) :
        ∑ w : W, c w * w.1 ^ N =
          (P * (wickOp hH dt 0) ^ N).trace - L * ((wickOp hH dt 0) ^ N).trace := by
      rw [hnum, hden, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := W) (g := phase)
        (fun i hi => Finset.mem_image_of_mem _ hi)]
      rw [← Finset.sum_coe_sort W]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h1 : (∑ i with phase i = w, cWeight hH P i) * w ^ N =
          ∑ i with phase i = w, cWeight hH P i * phase i ^ N := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      have h2 : L * ((Finset.univ.filter fun i => phase i = w).card : ℂ) * w ^ N =
          ∑ i with phase i = w, L * phase i ^ N := by
        rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
          Finset.sum_const, nsmul_eq_mul]
        ring
      dsimp only [c]
      rw [sub_mul, h1, h2, ← Finset.sum_sub_distrib]
    have hdiff_zero : Tendsto (fun N => ∑ w : W, c w * w.1 ^ N) atTop (𝓝 0) := by
      have hbound : ∀ᶠ N in atTop,
          ‖∑ w : W, c w * w.1 ^ N‖ ≤ (Fintype.card X : ℝ) * ‖traceRatio P (wickOp hH dt 0) N - L‖ := by
        filter_upwards [hne] with N hN
        rw [hfiber N]
        have heq : (P * (wickOp hH dt 0) ^ N).trace - L * ((wickOp hH dt 0) ^ N).trace =
            ((wickOp hH dt 0) ^ N).trace * (traceRatio P (wickOp hH dt 0) N - L) := by
          rw [traceRatio]; field_simp [hN]
        rw [heq, norm_mul]
        have hden_le : ‖((wickOp hH dt 0) ^ N).trace‖ ≤ (Fintype.card X : ℝ) := by
          rw [hden]
          calc ‖∑ i, phase i ^ N‖ ≤ ∑ i, ‖phase i ^ N‖ := norm_sum_le _ _
            _ = ∑ _i : X, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by rw [norm_pow, hphase_norm i, one_pow]
            _ = (Fintype.card X : ℝ) := by simp
        exact mul_le_mul_of_nonneg_right hden_le (norm_nonneg _)
      have h0 : Tendsto (fun N => (Fintype.card X : ℝ) * ‖traceRatio P (wickOp hH dt 0) N - L‖)
          atTop (𝓝 0) := by
        have := (tendsto_iff_norm_sub_tendsto_zero.mp htend).const_mul (Fintype.card X : ℝ)
        simpa using this
      exact squeeze_zero_norm' hbound h0
    have hW_norm (w : W) : ‖w.1‖ = 1 := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp w.2
      rw [← hi]; exact hphase_norm i
    intro w
    by_cases hw : w ∈ W
    · have h0 := cesaro_unit_circle hW_norm Subtype.val_injective hdiff_zero ⟨w, hw⟩
      exact sub_eq_zero.mp h0
    · have hemp : Finset.univ.filter (fun i => phase i = w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hi
        exact hw (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      change ∑ i ∈ Finset.univ.filter (fun i => phase i = w), cWeight hH P i =
        L * ((Finset.univ.filter (fun i => phase i = w)).card : ℂ)
      rw [hemp]
      simp
  · rintro ⟨hne, -, hbal⟩
    refine ⟨hne, ?_⟩
    have hconst : ∀ᶠ N in atTop, traceRatio P (wickOp hH dt 0) N = L := by
      filter_upwards [hne] with N hN
      rw [traceRatio, div_eq_iff hN, hnum, hden]
      let W : Finset ℂ := Finset.univ.image phase
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := W) (g := phase)
        (fun i hi => Finset.mem_image_of_mem _ hi),
        ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := W) (g := phase)
        (fun i hi => Finset.mem_image_of_mem _ hi) (f := fun i => phase i ^ N),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h1 : ∑ i with phase i = w, cWeight hH P i * phase i ^ N =
          (∑ i with phase i = w, cWeight hH P i) * w ^ N := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      have h2 : ∑ i with phase i = w, phase i ^ N =
          ((Finset.univ.filter fun i => phase i = w).card : ℂ) * w ^ N := by
        rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [h1, h2, hbal w, mul_assoc]
    exact tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)

/-- For Hermitian `H` on a nonempty finite set `X`, when all eigenvalues of `U = wickOp hH dt 0`
coincide (e.g. `H = c • 1` or `dt (λ_i - λ_j) ∈ 2πℤ`), `(U^N).trace` never vanishes,
`traceRatio P U N = P.trace / |X|` for all `N`, and `GenuineConverges P U (P.trace / |X|)` holds. -/
theorem unitary_constant_spectrum_converges [Nonempty X] {H : Matrix X X ℂ} (hH : H.IsHermitian)
    (P : Matrix X X ℂ) (dt : ℝ)
    (hconst : ∀ i j, Complex.exp ((-Complex.I * (dt : ℂ)) * (hH.eigenvalues i : ℂ)) =
      Complex.exp ((-Complex.I * (dt : ℂ)) * (hH.eigenvalues j : ℂ))) :
    (∀ N, ((wickOp hH dt 0) ^ N).trace ≠ 0) ∧
      (∀ N, traceRatio P (wickOp hH dt 0) N = P.trace / (Fintype.card X : ℂ)) ∧
      GenuineConverges P (wickOp hH dt 0) (P.trace / (Fintype.card X : ℂ)) := by
  obtain ⟨i₀⟩ := ‹Nonempty X›
  set w₀ := Complex.exp ((-Complex.I * (dt : ℂ)) * (hH.eigenvalues i₀ : ℂ))
  have hw₀ : w₀ ≠ 0 := Complex.exp_ne_zero _
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hden (N : ℕ) : ((wickOp hH dt 0) ^ N).trace = (Fintype.card X : ℂ) * w₀ ^ N := by
    rw [wickOp_trace]
    have heq (i : X) :
        Complex.exp (((-(0 : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ)) = w₀ := by
      simpa [w₀] using hconst i i₀
    calc ∑ i : X, Complex.exp (((-(0 : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ)) ^ N
        = ∑ _i : X, w₀ ^ N := Finset.sum_congr rfl fun i _ => by rw [heq i]
      _ = (Fintype.card X : ℂ) * w₀ ^ N := by simp
  have hnum (N : ℕ) : (P * (wickOp hH dt 0) ^ N).trace = P.trace * w₀ ^ N := by
    rw [wickOp_trace_mul]
    have heq (i : X) :
        Complex.exp (((-(0 : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ)) = w₀ := by
      simpa [w₀] using hconst i i₀
    calc ∑ i : X, cWeight hH P i * Complex.exp (((-(0 : ℂ) - Complex.I) * (dt : ℂ)) * (hH.eigenvalues i : ℂ)) ^ N
        = ∑ i : X, cWeight hH P i * w₀ ^ N := Finset.sum_congr rfl fun i _ => by rw [heq i]
      _ = P.trace * w₀ ^ N := by rw [← Finset.sum_mul, cWeight_sum]
  have hne : ∀ N, ((wickOp hH dt 0) ^ N).trace ≠ 0 := fun N => by
    rw [hden]; exact mul_ne_zero hcard_ne (pow_ne_zero N hw₀)
  have hval : ∀ N, traceRatio P (wickOp hH dt 0) N = P.trace / (Fintype.card X : ℂ) := fun N => by
    rw [traceRatio, hnum, hden, mul_div_mul_right _ _ (pow_ne_zero N hw₀)]
  exact ⟨hne, hval, Eventually.of_forall hne, tendsto_const_nhds.congr (fun N => (hval N).symm)⟩

/-- Unitary `2×2` witness with infinitely many denominator zeros: `U = diag(1, -1)`, `P = diag(1, 0)`.
The odd trace vanishes identically and totalized `traceRatio` alternates between `1/2` and `0`. -/
theorem unitary_zero_den_alternates :
    ∃ (U P : Matrix (Fin 2) (Fin 2) ℂ),
      Uᴴ * U = 1 ∧ P * P = P ∧ P.IsHermitian ∧ Commute P U ∧
      (∀ n, (U ^ (2 * n + 1)).trace = 0) ∧
      (∀ n, traceRatio P U (2 * n) = 1 / 2 ∧ traceRatio P U (2 * n + 1) = 0) ∧
      ¬ ∃ L, Tendsto (traceRatio P U) atTop (𝓝 L) := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
  have hU2 : U * U = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp
  refine ⟨U, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hUh : Uᴴ = U := isHermitian_diagonal_iff.mpr fun i => by fin_cases i <;> simp [IsSelfAdjoint]
    rw [hUh, hU2]
  · rw [diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp
  · exact isHermitian_diagonal_iff.mpr fun i => by fin_cases i <;> simp [IsSelfAdjoint]
  · change P * U = U * P; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; exact mul_comm _ _
  · intro n
    rw [(swap_pow hU2 n).2]
    simp [U]
  · intro n
    rw [traceRatio, traceRatio, (swap_pow hU2 n).1, (swap_pow hU2 n).2, Matrix.mul_one]
    constructor
    · simp [P]
    · simp [U]
  · rintro ⟨L, hL⟩
    have h1 : Tendsto (fun n => traceRatio P U (2 * n)) atTop (𝓝 (1 / 2 : ℂ)) :=
      tendsto_const_nhds.congr fun n => by
        rw [traceRatio, (swap_pow hU2 n).1, Matrix.mul_one]; simp [P]
    have h2 : Tendsto (fun n => traceRatio P U (2 * n + 1)) atTop (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr fun n => by
        rw [traceRatio, (swap_pow hU2 n).2]; simp [U]
    have e1 := tendsto_nhds_unique (hL.comp even_tendsto) h1
    have e2 := tendsto_nhds_unique (hL.comp odd_tendsto) h2
    norm_num [e1] at e2

/-- Unitary `3×3` witness whose trace never vanishes (`tr(U^N) ∈ {1, 3}`), yet `traceRatio P U`
alternates between `1/3` and `1` and does not converge. -/
theorem unitary_nonvanishing_oscillates :
    ∃ (U P : Matrix (Fin 3) (Fin 3) ℂ),
      Uᴴ * U = 1 ∧ P * P = P ∧ P.IsHermitian ∧ Commute P U ∧
      (∀ N, (U ^ N).trace ≠ 0) ∧
      (∀ n, traceRatio P U (2 * n) = 1 / 3 ∧ traceRatio P U (2 * n + 1) = 1) ∧
      ¬ ∃ L, Tendsto (traceRatio P U) atTop (𝓝 L) := by
  let U : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 1, -1]
  let P : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 0, 0]
  have hU2 : U * U = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp
  have hPU : P * U = P := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp
  have htrU : U.trace = 1 := by
    simp only [U, Matrix.trace, diag_apply, diagonal_apply_eq, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have htrP : P.trace = 1 := by
    simp only [P, Matrix.trace, diag_apply, diagonal_apply_eq, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  refine ⟨U, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hUh : Uᴴ = U := isHermitian_diagonal_iff.mpr fun i => by fin_cases i <;> simp [IsSelfAdjoint]
    rw [hUh, hU2]
  · rw [diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp
  · exact isHermitian_diagonal_iff.mpr fun i => by fin_cases i <;> simp [IsSelfAdjoint]
  · change P * U = U * P; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; exact mul_comm _ _
  · intro N
    obtain ⟨n, rfl | rfl⟩ := N.even_or_odd'
    · rw [(swap_pow hU2 n).1]; simp
    · rw [(swap_pow hU2 n).2, htrU]; exact one_ne_zero
  · intro n
    rw [traceRatio, traceRatio, (swap_pow hU2 n).1, (swap_pow hU2 n).2, Matrix.mul_one, hPU,
      htrP, htrU]
    constructor
    · simp
    · norm_num
  · rintro ⟨L, hL⟩
    have h1 : Tendsto (fun n => traceRatio P U (2 * n)) atTop (𝓝 (1 / 3 : ℂ)) :=
      tendsto_const_nhds.congr fun n => by
        rw [traceRatio, (swap_pow hU2 n).1, Matrix.mul_one, htrP]; simp
    have h2 : Tendsto (fun n => traceRatio P U (2 * n + 1)) atTop (𝓝 (1 : ℂ)) :=
      tendsto_const_nhds.congr fun n => by
        rw [traceRatio, (swap_pow hU2 n).2, hPU, htrP, htrU]; norm_num
    have e1 := tendsto_nhds_unique (hL.comp even_tendsto) h1
    have e2 := tendsto_nhds_unique (hL.comp odd_tendsto) h2
    norm_num [e1] at e2

/-- Unitary `2×2` witness (`U = diag(1, -1)`) showing that even for `P = 1`, totalized
`traceRatio 1 U` alternates between `1` and `0` (via `0 / 0 = 0` at odd powers where
`tr(U^(2n+1)) = 0`) and fails to converge. -/
theorem unitary_identity_fails_at_zeros :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ),
      Uᴴ * U = 1 ∧
      (∀ n, traceRatio 1 U (2 * n) = 1 ∧ traceRatio 1 U (2 * n + 1) = 0) ∧
      ¬ ∃ L, Tendsto (traceRatio 1 U) atTop (𝓝 L) := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  have hU2 : U * U = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp
  refine ⟨U, ?_, ?_, ?_⟩
  · have hUh : Uᴴ = U := isHermitian_diagonal_iff.mpr fun i => by fin_cases i <;> simp [IsSelfAdjoint]
    rw [hUh, hU2]
  · intro n
    rw [traceRatio, traceRatio, (swap_pow hU2 n).1, (swap_pow hU2 n).2]
    constructor
    · simp
    · simp [U]
  · rintro ⟨L, hL⟩
    have h1 : Tendsto (fun n => traceRatio 1 U (2 * n)) atTop (𝓝 (1 : ℂ)) :=
      tendsto_const_nhds.congr fun n => by
        rw [traceRatio, (swap_pow hU2 n).1]; simp
    have h2 : Tendsto (fun n => traceRatio 1 U (2 * n + 1)) atTop (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr fun n => by
        rw [traceRatio, (swap_pow hU2 n).2]; simp [U]
    have e1 := tendsto_nhds_unique (hL.comp even_tendsto) h1
    have e2 := tendsto_nhds_unique (hL.comp odd_tendsto) h2
    norm_num [e1] at e2

end UnitaryAndWick

/-! ## Section 2: Genuine convergence vs totalized division, and explicit spectral-gap rates -/

section GenuineAndRate

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- For nonzero Hermitian `S`, `(S^N).trace` is eventually nonzero iff `S` is not spectrally
symmetric (some positive modulus has unequal multiplicities of `+r` and `-r`). -/
theorem eventually_trace_ne_zero_iff {S : Matrix X X ℂ} (hS : S.IsHermitian) (h0 : S ≠ 0) :
    (∀ᶠ N in atTop, (S ^ N).trace ≠ 0) ↔
      ∃ r > 0, oddMass hS.eigenvalues (fun _ => 1) r ≠ 0 := by
  obtain ⟨ρ, hρ, hle, hex⟩ := exists_radius hS h0
  constructor
  · intro hne
    by_contra hsym
    push Not at hsym
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hne
    have hodd := hN₀ (2 * N₀ + 1) (by omega)
    rw [trace_weights_one hS, odd_zero hsym N₀, Complex.ofReal_zero] at hodd
    exact hodd rfl
  · intro hex_odd
    obtain ⟨r₁, hr₁, hd, hz⟩ := exists_top (a := hS.eigenvalues) (fun _ => 1) hex_odd
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (odd_ne hr₁ hd hz)
    rw [eventually_atTop]
    refine ⟨2 * n₁ + 1, fun N hN => ?_⟩
    rw [trace_weights_one hS, Ne, Complex.ofReal_eq_zero]
    obtain ⟨k, rfl | rfl⟩ := N.even_or_odd'
    · exact (even_pos hρ hex k).ne'
    · exact hn₁ k (by omega)

/-- Exact classification of genuine convergence (requiring eventual nonvanishing of `(S^N).trace`)
for nonzero Hermitian `S` and Hermitian `P`. -/
theorem genuine_converges_iff {S P : Matrix X X ℂ} (hS : S.IsHermitian) (hP : P.IsHermitian)
    {ρ L : ℝ} (hρ : 0 < ρ) (hle : ∀ i, |hS.eigenvalues i| ≤ ρ)
    (hex : ∃ i, |hS.eigenvalues i| = ρ) :
    GenuineConverges P S (L : ℂ) ↔
      ∃ r₁ > 0, oddMass hS.eigenvalues (fun _ => 1) r₁ ≠ 0 ∧
        (∀ r > r₁, oddMass hS.eigenvalues (fun _ => 1) r = 0) ∧
        L = topRatio hS.eigenvalues (weight hS P) ρ ∧
        ∀ r ≥ r₁, oddMass hS.eigenvalues (weight hS P) r =
          topRatio hS.eigenvalues (weight hS P) ρ * oddMass hS.eigenvalues (fun _ => 1) r := by
  have hS0 : S ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hex
    have := hS.eigenvalues_eq_zero_iff.mpr h
    rw [this] at hi
    simp at hi
    linarith
  constructor
  · rintro ⟨hne, htend⟩
    obtain ⟨r₁, hr₁, hd, hz⟩ := exists_top (a := hS.eigenvalues) (fun _ => 1)
      ((eventually_trace_ne_zero_iff hS hS0).mp hne)
    obtain ⟨hL, hbal⟩ := (ratio_converges_iff hS hP hρ hle hex hr₁ hd hz).mp htend
    exact ⟨r₁, hr₁, hd, hz, hL, hbal⟩
  · rintro ⟨r₁, hr₁, hd, hz, hL, hbal⟩
    refine ⟨(eventually_trace_ne_zero_iff hS hS0).mpr ⟨r₁, hr₁, hd⟩, ?_⟩
    exact (ratio_converges_iff hS hP hρ hle hex hr₁ hd hz).mpr ⟨hL, hbal⟩

/-- Spectrally symmetric Hermitian `S` never admits genuine convergence for any `P` and `L`. -/
theorem symmetric_no_genuine_convergence {S : Matrix X X ℂ} (hS : S.IsHermitian)
    (hz : ∀ r > 0, oddMass hS.eigenvalues (fun _ => 1) r = 0) (P : Matrix X X ℂ) (L : ℂ) :
    ¬ GenuineConverges P S L := by
  rintro ⟨hne, -⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hne
  have hodd := hN₀ (2 * N₀ + 1) (by omega)
  rw [trace_weights_one hS, odd_zero hz N₀, Complex.ofReal_zero] at hodd
  exact hodd rfl

/-- Concrete `4×4` separation between totalized and genuine convergence: `S = diag(2, -2, 1, -1)`
and `P = diag(0, 0, 1, 0)` satisfy `Tendsto (traceRatio P S) atTop (𝓝 0)` under `x / 0 = 0`, yet
at every odd power `(S^(2n+1)).trace = 0` while `(P * S^(2n+1)).trace = 1 ≠ 0`, so genuine
convergence fails. -/
theorem symmetric_junk_witness :
    ∃ P S : Matrix (Fin 4) (Fin 4) ℂ,
      P * P = P ∧ P.IsHermitian ∧ S.IsHermitian ∧ Commute P S ∧
      Tendsto (traceRatio P S) atTop (𝓝 0) ∧
      (∀ n, (S ^ (2 * n + 1)).trace = 0 ∧ (P * S ^ (2 * n + 1)).trace = 1) ∧
      ¬ ∃ L, GenuineConverges P S L := by
  let S : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![2, -2, 1, -1]
  let P : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![0, 0, 1, 0]
  have hS : S.IsHermitian := isHermitian_diagonal_iff.mpr fun i => by fin_cases i <;> simp [IsSelfAdjoint]
  have hP : P.IsHermitian := isHermitian_diagonal_iff.mpr fun i => by fin_cases i <;> simp [IsSelfAdjoint]
  have hpow (N : ℕ) : S ^ N = diagonal ![(2 : ℂ) ^ N, (-2 : ℂ) ^ N, 1 ^ N, (-1 : ℂ) ^ N] := by
    induction N with
    | zero => rw [pow_zero, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp
    | succ n ih =>
      rw [pow_succ, ih, diagonal_mul_diagonal]
      congr 1; funext i; fin_cases i <;> simp [pow_succ]
  have hodd (n : ℕ) : (S ^ (2 * n + 1)).trace = 0 ∧ (P * S ^ (2 * n + 1)).trace = 1 := by
    rw [hpow]
    constructor
    · simp only [Matrix.trace, diag_apply, diagonal_apply_eq, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      rw [Odd.neg_pow ⟨n, rfl⟩, Odd.neg_pow ⟨n, rfl⟩]
      norm_num
    · rw [diagonal_mul_diagonal]
      simp [Matrix.trace, Fin.sum_univ_four]
  have heven (n : ℕ) : traceRatio P S (2 * n) = (1 : ℂ) / (2 * (4 : ℂ) ^ n + 2) := by
    rw [traceRatio, hpow, diagonal_mul_diagonal]
    have htr1 : (diagonal fun i : Fin 4 =>
        (![0, 0, 1, 0] : Fin 4 → ℂ) i * (![(2 : ℂ) ^ (2 * n), (-2) ^ (2 * n), 1 ^ (2 * n), (-1) ^ (2 * n)] : Fin 4 → ℂ) i).trace = 1 := by
      simp [Matrix.trace, Fin.sum_univ_four]
    have htr2 : (diagonal ![(2 : ℂ) ^ (2 * n), (-2) ^ (2 * n), 1 ^ (2 * n), (-1) ^ (2 * n)]).trace =
        2 * (4 : ℂ) ^ n + 2 := by
      simp only [Matrix.trace, diag_apply, diagonal_apply_eq, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        one_pow]
      rw [Even.neg_pow ⟨n, by ring⟩, Even.neg_pow ⟨n, by ring⟩, pow_mul]
      norm_num
      ring
    rw [htr1, htr2]
  have heven_real (n : ℕ) : traceRatio P S (2 * n) = (((1 : ℝ) / (2 * (4 : ℝ) ^ n + 2) : ℝ) : ℂ) := by
    rw [heven]; push_cast; rfl
  have htend : Tendsto (traceRatio P S) atTop (𝓝 0) := by
    have hreal : ∀ N, traceRatio P S N = (((traceRatio P S N).re : ℝ) : ℂ) := by
      intro N
      obtain ⟨n, rfl | rfl⟩ := N.even_or_odd'
      · rw [heven_real, Complex.ofReal_re]
      · rw [traceRatio, (hodd n).1, div_zero]; simp
    rw [funext hreal]
    have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := rfl
    rw [h0, tendsto_real, tendsto_iff_even_odd]
    constructor
    · have hle (n : ℕ) : ‖(traceRatio P S (2 * n)).re‖ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by
        rw [heven_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
        have hpos : (0 : ℝ) < 2 * (4 : ℝ) ^ n := by positivity
        calc 1 / (2 * (4 : ℝ) ^ n + 2) ≤ 1 / (2 * (4 : ℝ) ^ n) := by gcongr; linarith
          _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by rw [_root_.one_div_pow]; ring
      refine squeeze_zero_norm hle ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (1 / 2 : ℝ)
    · refine tendsto_const_nhds.congr fun n => ?_
      rw [traceRatio, (hodd n).1, div_zero, Complex.zero_re]
  refine ⟨P, S, ?_, hP, hS, ?_, htend, hodd, ?_⟩
  · rw [diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp
  · change P * S = S * P; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; exact mul_comm _ _
  · rintro ⟨L, hne, -⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hne
    exact hN₀ (2 * N₀ + 1) (by omega) (hodd N₀).1

/-- For Hermitian `S` with a unique eigenvalue `λ₀` of maximal modulus `ρ = |λ₀| > 0` and all
other eigenvalues bounded in modulus by `ρ₂ ≥ 0`, `(S^N).trace ≠ 0` holds at every `N` satisfying
`(|X| - 1) (ρ₂/ρ)^N < 1`, with explicit finite-`N` error bound
`‖traceRatio P S N - weight hS P i₀‖ ≤ ((|X| - 1) (ρ₂/ρ)^N) / (1 - (|X| - 1) (ρ₂/ρ)^N)` for any
Hermitian idempotent `P`. -/
theorem spectral_gap_rate {S P : Matrix X X ℂ} (hS : S.IsHermitian)
    (hP : P.IsHermitian) (hiP : P * P = P) {i₀ : X} {ρ ρ₂ : ℝ}
    (hρ : 0 < ρ) (habs : |hS.eigenvalues i₀| = ρ)
    (hρ₂0 : 0 ≤ ρ₂) (hgap : ∀ j, j ≠ i₀ → |hS.eigenvalues j| ≤ ρ₂)
    {N : ℕ} (hN : ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N < 1) :
    (S ^ N).trace ≠ 0 ∧
      ‖traceRatio P S N - (weight hS P i₀ : ℂ)‖ ≤
        ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N /
          (1 - ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N) := by
  set lam0 := hS.eigenvalues i₀
  have hlam0_ne : lam0 ≠ 0 := by intro h; rw [h, abs_zero] at habs; linarith
  have hcard_erase : (Finset.univ.erase i₀).card = Fintype.card X - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have htail_den : |∑ j ∈ Finset.univ.erase i₀, (hS.eigenvalues j / lam0) ^ N| ≤
      ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N := by
    calc |∑ j ∈ Finset.univ.erase i₀, (hS.eigenvalues j / lam0) ^ N|
        ≤ ∑ j ∈ Finset.univ.erase i₀, |(hS.eigenvalues j / lam0) ^ N| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i₀, (ρ₂ / ρ) ^ N := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_pow, abs_div, habs]
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (hgap j (Finset.ne_of_mem_erase hj)) hρ.le) N
      _ = ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N := by
          rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
  have hden_split : powerSum hS.eigenvalues (fun _ => 1) N / lam0 ^ N =
      1 + ∑ j ∈ Finset.univ.erase i₀, (hS.eigenvalues j / lam0) ^ N := by
    rw [powerSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), one_mul, add_div,
      div_self (pow_ne_zero N hlam0_ne), Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by rw [one_mul, div_pow]
  have hden_lower : 1 - ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N ≤
      |powerSum hS.eigenvalues (fun _ => 1) N / lam0 ^ N| := by
    rw [hden_split]
    have := abs_sub_abs_le_abs_sub (1 : ℝ) (-(∑ j ∈ Finset.univ.erase i₀, (hS.eigenvalues j / lam0) ^ N))
    simp only [sub_neg_eq_add, abs_one, abs_neg] at this
    linarith
  have hden_pos : 0 < |powerSum hS.eigenvalues (fun _ => 1) N / lam0 ^ N| :=
    lt_of_lt_of_le (sub_pos.mpr hN) hden_lower
  have hden_ne_r : powerSum hS.eigenvalues (fun _ => 1) N ≠ 0 := by
    intro h0; rw [h0, zero_div, abs_zero] at hden_pos; exact lt_irrefl 0 hden_pos
  have hden_ne : (S ^ N).trace ≠ 0 := by
    rw [trace_weights_one hS]; exact_mod_cast hden_ne_r
  refine ⟨hden_ne, ?_⟩
  -- For Hermitian idempotent `P`, `0 ≤ weight hS P j ≤ 1` for every `j`.
  have hw_bounds (j : X) : 0 ≤ weight hS P j ∧ weight hS P j ≤ 1 := by
    have hP0 : P.PosSemidef := by
      have : P = Pᴴ * P := by rw [hP.eq, hiP]
      rw [this]; exact posSemidef_conjTranspose_mul_self P
    have hQ : (1 - P).IsHermitian := isHermitian_one.sub hP
    have hiQ : (1 - P) * (1 - P) = 1 - P := by simp [Matrix.mul_sub, Matrix.sub_mul, hiP]
    have hQ0 : (1 - P).PosSemidef := by
      have : 1 - P = (1 - P)ᴴ * (1 - P) := by rw [hQ.eq, hiQ]
      rw [this]; exact posSemidef_conjTranspose_mul_self (1 - P)
    have hq_nonneg := weight_nonneg hS hQ0 j
    have hq_eq : weight hS (1 - P) j = 1 - weight hS P j := by
      rw [weight, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, eigenMatrix_star_mul,
        Matrix.sub_apply, one_apply_eq, Complex.sub_re, Complex.one_re, weight]
    rw [hq_eq, sub_nonneg] at hq_nonneg
    exact ⟨weight_nonneg hS hP0 j, hq_nonneg⟩
  have hw_diff (j : X) : |weight hS P j - weight hS P i₀| ≤ 1 := by
    rw [abs_le]
    have hj := hw_bounds j
    have hi := hw_bounds i₀
    constructor <;> linarith
  have hnum_split :
      (powerSum hS.eigenvalues (weight hS P) N -
        weight hS P i₀ * powerSum hS.eigenvalues (fun _ => 1) N) / lam0 ^ N =
        ∑ j ∈ Finset.univ.erase i₀, (weight hS P j - weight hS P i₀) * (hS.eigenvalues j / lam0) ^ N := by
    rw [← powerSum_sub, powerSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      sub_self, zero_mul, zero_add, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by rw [mul_div_assoc, div_pow]
  have hnum_le :
      |(powerSum hS.eigenvalues (weight hS P) N -
        weight hS P i₀ * powerSum hS.eigenvalues (fun _ => 1) N) / lam0 ^ N| ≤
        ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N := by
    rw [hnum_split]
    calc |∑ j ∈ Finset.univ.erase i₀, (weight hS P j - weight hS P i₀) * (hS.eigenvalues j / lam0) ^ N|
        ≤ ∑ j ∈ Finset.univ.erase i₀, |(weight hS P j - weight hS P i₀) * (hS.eigenvalues j / lam0) ^ N| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i₀, (ρ₂ / ρ) ^ N := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_pow, abs_div, habs]
          calc |weight hS P j - weight hS P i₀| * (|hS.eigenvalues j| / ρ) ^ N
              ≤ 1 * (ρ₂ / ρ) ^ N :=
                mul_le_mul (hw_diff j)
                  (pow_le_pow_left₀ (by positivity)
                    (div_le_div_of_nonneg_right (hgap j (Finset.ne_of_mem_erase hj)) hρ.le) N)
                  (by positivity) zero_le_one
            _ = (ρ₂ / ρ) ^ N := one_mul _
      _ = ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N := by
          rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
  rw [traceRatio_eq hS hP, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hrat : powerSum hS.eigenvalues (weight hS P) N / powerSum hS.eigenvalues (fun _ => 1) N -
      weight hS P i₀ =
      ((powerSum hS.eigenvalues (weight hS P) N -
        weight hS P i₀ * powerSum hS.eigenvalues (fun _ => 1) N) / lam0 ^ N) /
        (powerSum hS.eigenvalues (fun _ => 1) N / lam0 ^ N) := by
    rw [div_div_div_cancel_right₀ (pow_ne_zero N hlam0_ne)]
    field_simp [hden_ne_r]
  rw [hrat, abs_div]
  calc |((powerSum hS.eigenvalues (weight hS P) N -
          weight hS P i₀ * powerSum hS.eigenvalues (fun _ => 1) N) / lam0 ^ N)| /
        |powerSum hS.eigenvalues (fun _ => 1) N / lam0 ^ N|
      ≤ (((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N) /
          |powerSum hS.eigenvalues (fun _ => 1) N / lam0 ^ N| :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ ≤ (((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N) /
          (1 - ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N) :=
        div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hN) hden_lower

/-- For Hermitian `S` with a unique maximal-modulus eigenvalue of modulus `ρ > 0`, all other
eigenvalues bounded in modulus by `ρ₂ ≥ 0`, and two nested Hermitian idempotents `P₁ ≤ P₂`
(`P₁ * P₂ = P₁` and `P₂ * P₁ = P₁`) that both fix the top-modulus eigenvector
(`weight hS P_k i₀ = 1`), at every `N` satisfying `(|X| - 1) (ρ₂/ρ)^N < 1` we have `(S^N).trace ≠ 0`
and `‖traceRatio P₂ S N - traceRatio P₁ S N‖ ≤ ((P₂ - P₁).trace.re * (ρ₂ / ρ)^N) / (1 - (|X| - 1) (ρ₂/ρ)^N)`
(where `(P₂ - P₁).trace.re = rank P₂ - rank P₁`). -/
theorem nested_spectral_gap_rate {S P₁ P₂ : Matrix X X ℂ} (hS : S.IsHermitian)
    (hP₁ : P₁.IsHermitian) (hiP₁ : P₁ * P₁ = P₁)
    (hP₂ : P₂.IsHermitian) (hiP₂ : P₂ * P₂ = P₂)
    (h12 : P₁ * P₂ = P₁) (h21 : P₂ * P₁ = P₁)
    {i₀ : X} {ρ ρ₂ : ℝ} (hρ : 0 < ρ) (habs : |hS.eigenvalues i₀| = ρ)
    (hρ₂0 : 0 ≤ ρ₂) (hgap : ∀ j, j ≠ i₀ → |hS.eigenvalues j| ≤ ρ₂)
    (hw₁ : weight hS P₁ i₀ = 1) (hw₂ : weight hS P₂ i₀ = 1)
    {N : ℕ} (hN : ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N < 1) :
    (S ^ N).trace ≠ 0 ∧
      ‖traceRatio P₂ S N - traceRatio P₁ S N‖ ≤
        ((P₂ - P₁).trace.re * (ρ₂ / ρ) ^ N) /
          (1 - ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N) := by
  set D := P₂ - P₁
  have hD : D.IsHermitian := hP₂.sub hP₁
  have hiD : D * D = D := by
    simp [D, Matrix.mul_sub, Matrix.sub_mul, hiP₁, hiP₂, h12, h21]
  have hD0 : D.PosSemidef := by
    have : D = Dᴴ * D := by rw [hD.eq, hiD]
    rw [this]; exact posSemidef_conjTranspose_mul_self D
  have hwD_nonneg (j : X) : 0 ≤ weight hS D j := weight_nonneg hS hD0 j
  have hwD_i₀ : weight hS D i₀ = 0 := by
    have : weight hS D i₀ = weight hS P₂ i₀ - weight hS P₁ i₀ := by
      simp [weight, D, Matrix.mul_sub, Matrix.sub_mul]
    rw [this, hw₁, hw₂, sub_self]
  have hwD_sum : ∑ j ∈ Finset.univ.erase i₀, weight hS D j = D.trace.re := by
    have htot : ∑ j, weight hS D j = D.trace.re := by
      have h1 := trace_weights hS hD 0
      simp only [pow_zero, powerSum, mul_one] at h1
      rw [h1, Complex.ofReal_re]
    rw [← htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hwD_i₀, zero_add]
  have htr_nonneg : 0 ≤ D.trace.re := by
    rw [← hwD_sum]; exact Finset.sum_nonneg fun j _ => hwD_nonneg j
  set lam0 := hS.eigenvalues i₀
  have hlam0_ne : lam0 ≠ 0 := by intro h; rw [h, abs_zero] at habs; linarith
  have hcard_erase : (Finset.univ.erase i₀).card = Fintype.card X - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hden_split : powerSum hS.eigenvalues (fun _ => 1) N / lam0 ^ N =
      1 + ∑ j ∈ Finset.univ.erase i₀, (hS.eigenvalues j / lam0) ^ N := by
    rw [powerSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), one_mul, add_div,
      div_self (pow_ne_zero N hlam0_ne), Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j _ => by rw [one_mul, div_pow]
  have htail_den : |∑ j ∈ Finset.univ.erase i₀, (hS.eigenvalues j / lam0) ^ N| ≤
      ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N := by
    calc |∑ j ∈ Finset.univ.erase i₀, (hS.eigenvalues j / lam0) ^ N|
        ≤ ∑ j ∈ Finset.univ.erase i₀, |(hS.eigenvalues j / lam0) ^ N| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i₀, (ρ₂ / ρ) ^ N := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_pow, abs_div, habs]
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (hgap j (Finset.ne_of_mem_erase hj)) hρ.le) N
      _ = ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N := by
          rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
  have hden_lower : 1 - ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N ≤
      |powerSum hS.eigenvalues (fun _ => 1) N / lam0 ^ N| := by
    rw [hden_split]
    have := abs_sub_abs_le_abs_sub (1 : ℝ) (-(∑ j ∈ Finset.univ.erase i₀, (hS.eigenvalues j / lam0) ^ N))
    simp only [sub_neg_eq_add, abs_one, abs_neg] at this
    linarith
  have hden_pos : 0 < |powerSum hS.eigenvalues (fun _ => 1) N / lam0 ^ N| :=
    lt_of_lt_of_le (sub_pos.mpr hN) hden_lower
  have hden_ne_r : powerSum hS.eigenvalues (fun _ => 1) N ≠ 0 := by
    intro h0; rw [h0, zero_div, abs_zero] at hden_pos; exact lt_irrefl 0 hden_pos
  have hden_ne : (S ^ N).trace ≠ 0 := by
    rw [trace_weights_one hS]; exact_mod_cast hden_ne_r
  refine ⟨hden_ne, ?_⟩
  have hdiff_eq : traceRatio P₂ S N - traceRatio P₁ S N = traceRatio D S N := by
    rw [traceRatio, traceRatio, traceRatio, ← sub_div, ← trace_sub, ← Matrix.sub_mul]
  rw [hdiff_eq, traceRatio_eq hS hD, Complex.norm_real, Real.norm_eq_abs]
  have hnum_split : powerSum hS.eigenvalues (weight hS D) N / lam0 ^ N =
      ∑ j ∈ Finset.univ.erase i₀, weight hS D j * (hS.eigenvalues j / lam0) ^ N := by
    rw [powerSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hwD_i₀, zero_mul, zero_add,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by rw [mul_div_assoc, div_pow]
  have hnum_le : |powerSum hS.eigenvalues (weight hS D) N / lam0 ^ N| ≤
      D.trace.re * (ρ₂ / ρ) ^ N := by
    rw [hnum_split]
    calc |∑ j ∈ Finset.univ.erase i₀, weight hS D j * (hS.eigenvalues j / lam0) ^ N|
        ≤ ∑ j ∈ Finset.univ.erase i₀, |weight hS D j * (hS.eigenvalues j / lam0) ^ N| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, weight hS D j * (ρ₂ / ρ) ^ N := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_of_nonneg (hwD_nonneg j), abs_pow, abs_div, habs]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (hgap j (Finset.ne_of_mem_erase hj)) hρ.le) N)
            (hwD_nonneg j)
      _ = D.trace.re * (ρ₂ / ρ) ^ N := by rw [← Finset.sum_mul, hwD_sum]
  rw [← div_div_div_cancel_right₀ (pow_ne_zero N hlam0_ne), abs_div]
  calc |powerSum hS.eigenvalues (weight hS D) N / lam0 ^ N| /
        |powerSum hS.eigenvalues (fun _ => 1) N / lam0 ^ N|
      ≤ (D.trace.re * (ρ₂ / ρ) ^ N) / |powerSum hS.eigenvalues (fun _ => 1) N / lam0 ^ N| :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ ≤ (D.trace.re * (ρ₂ / ρ) ^ N) / (1 - ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N) :=
        div_le_div_of_nonneg_left (mul_nonneg htr_nonneg (by positivity)) (sub_pos.mpr hN) hden_lower

/-- Extract the unique top-modulus eigenvalue and invariant top eigenvector of a real symmetric
`A`-invariant matrix `T` on a nonempty finite set `X` (for a permutation action `A` of a finite
group `K`) with an entrywise positive power `T^k` (`k ≥ 1`). -/
theorem positive_power_spectral_gap [Nonempty X] {K : Type*} [Group K] [Fintype K]
    (A : K →* Equiv.Perm X) (T : Matrix X X ℝ) (ht : Tᵀ = T)
    (hA : ∀ g x y, T (A g x) (A g y) = T x y) {k : ℕ} (hk : k ≠ 0)
    (hpos : ∀ x y, 0 < (T ^ k) x y) :
    ∃ (hS : (T.map Complex.ofRealHom).IsHermitian) (i₀ : X) (ρ ρ₂ : ℝ),
      0 < ρ ∧ 0 ≤ ρ₂ ∧ ρ₂ < ρ ∧ |hS.eigenvalues i₀| = ρ ∧
      (∀ j, j ≠ i₀ → |hS.eigenvalues j| ≤ ρ₂) ∧
      (∀ g, induced A g *ᵥ (fun x => eigenMatrix hS x i₀) = fun x => eigenMatrix hS x i₀) := by
  obtain ⟨S, hSd⟩ : ∃ S, S = T.map Complex.ofRealHom := ⟨_, rfl⟩
  have hpow (N : ℕ) : S ^ N = (T ^ N).map Complex.ofRealHom := by rw [hSd, Matrix.map_pow]
  have hS : S.IsHermitian := by
    ext x y
    rw [hSd, conjTranspose_apply, map_apply, map_apply, ← congrFun (congrFun ht x) y]
    simp
  have hT (N : ℕ) (g : K) (x y : X) : (T ^ N) (A g x) (A g y) = (T ^ N) x y := by
    induction N generalizing x y with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply,
        ← Equiv.sum_comp (A g) fun z => (T ^ n) (A g x) z * T z (A g y)]
      exact Finset.sum_congr rfl fun z _ => by rw [ih, hA]
  have hM (x y : X) : 0 < (T ^ (2 * k)) x y := by
    rw [two_mul, pow_add, Matrix.mul_apply]
    exact Finset.sum_pos (fun z _ => mul_pos (hpos _ _) (hpos _ _)) Finset.univ_nonempty
  have h0 : S ≠ 0 := by
    intro h
    obtain ⟨x⟩ := ‹Nonempty X›
    have := congrFun (congrFun (hpow k) x) x
    rw [h, zero_pow hk, Matrix.zero_apply, map_apply] at this
    exact (hpos x x).ne (Complex.ofReal_injective this)
  obtain ⟨ρ, hρ, hle, i₀, hi₀⟩ := exists_radius hS h0
  set σ := ρ ^ (2 * k)
  have σ0 : 0 ≤ σ := by positivity
  have hb : Bounded (T ^ (2 * k)) σ := by
    intro y
    set R : Matrix X X ℂ := vecMulVec (fun x => (y x : ℂ)) fun x => (y x : ℂ)
    have hR0 : R.PosSemidef := by
      have := posSemidef_vecMulVec_self_star fun x => (y x : ℂ)
      convert this using 2
      funext x; simp
    have tr (N : ℕ) : powerSum hS.eigenvalues (weight hS R) N =
        ∑ x, y x * ∑ z, (T ^ N) x z * y z := by
      have h := trace_weights hS hR0.1 N
      have h2 : (R * S ^ N).trace = ((∑ x, y x * ∑ z, (T ^ N) x z * y z : ℝ) : ℂ) := by
        rw [trace_mul_comm, hpow]
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply, map_apply, vecMulVec_apply, R]
        push_cast
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by simp; ring
      rw [h2] at h
      exact_mod_cast h.symm
    rw [← tr]
    have t0 := tr 0
    simp only [pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at t0
    rw [← t0, powerSum, powerSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_zero, mul_one, mul_comm σ]
    refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hS hR0 i)
    rw [show σ = ρ ^ (2 * k) from rfl, pow_mul, pow_mul, ← sq_abs]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hle i) 2) k
  have top (i : X) (hi : |hS.eigenvalues i| = ρ) :
      Eig (T ^ (2 * k)) σ fun x => eigenMatrix hS x i := by
    intro x
    have h := congrFun (congrFun (pow_mul_eigen hS (2 * k)) x) i
    rw [mul_diagonal, Matrix.mul_apply, hpow] at h
    have e : hS.eigenvalues i ^ (2 * k) = σ := by rw [show σ = ρ ^ (2 * k) from rfl, ← hi, pow_mul, pow_mul, sq_abs]
    rw [e] at h
    rw [mul_comm (σ : ℂ)]
    exact h
  have uniq (j : X) (hj : |hS.eigenvalues j| = ρ) : j = i₀ := by
    by_contra hn
    have col (j : X) : ∃ x, eigenMatrix hS x j ≠ 0 := by
      by_contra h
      push Not at h
      have := congrFun (congrFun (eigenMatrix_star_mul hS) j) j
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun x _ => by rw [h x, mul_zero], one_apply_eq] at this
      exact zero_ne_one this
    obtain ⟨x₀, hx⟩ := col i₀
    have p := (top i₀ hi₀).proportional hM σ0 hb (top j hj) (x₀ := x₀) hx
    have o := congrFun (congrFun (eigenMatrix_star_mul hS) i₀) j
    have o1 := congrFun (congrFun (eigenMatrix_star_mul hS) i₀) i₀
    rw [one_apply_ne (Ne.symm hn), Matrix.mul_apply] at o
    rw [one_apply_eq, Matrix.mul_apply] at o1
    have c0 : eigenMatrix hS x₀ j / eigenMatrix hS x₀ i₀ = 0 := by
      rw [← mul_one (_ / _), ← o1, Finset.mul_sum, ← o]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show eigenMatrix hS x j = _ from p x]; ring
    obtain ⟨x₁, h1⟩ := col j
    exact h1 (by rw [show eigenMatrix hS x₁ j = _ from p x₁, c0, zero_mul])
  have hS_eq : S = T.map Complex.ofRealHom := hSd
  subst hS_eq
  by_cases hemp : (Finset.univ.erase i₀).Nonempty
  · obtain ⟨j₂, hj₂_mem, hj₂_max⟩ := (Finset.univ.erase i₀).exists_max_image (fun j => |hS.eigenvalues j|) hemp
    have hρ₂_lt : |hS.eigenvalues j₂| < ρ :=
      lt_of_le_of_ne (hle j₂) fun h => Finset.ne_of_mem_erase hj₂_mem (uniq j₂ h)
    refine ⟨hS, i₀, ρ, |hS.eigenvalues j₂|, hρ, abs_nonneg _, hρ₂_lt, hi₀,
      fun j hj => hj₂_max j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩), fun g => ?_⟩
    funext x
    rw [act_function]
    exact (top i₀ hi₀).fixed hM σ0 hb (A g⁻¹) (hT _ _) x
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine ⟨hS, i₀, ρ, 0, hρ, le_rfl, hρ, hi₀, fun j hj => by
      have : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
      rw [hemp] at this; exact absurd this (Finset.notMem_empty _), fun g => ?_⟩
    funext x
    rw [act_function]
    exact (top i₀ hi₀).fixed hM σ0 hb (A g⁻¹) (hT _ _) x

/-- Strengthens `T001_136.ratio_tendsto_one` by exposing eventual denominator nonvanishing (`GenuineConverges`). -/
theorem ratio_tendsto_one_genuine [Nonempty X] {K : Type*} [Group K] [Fintype K]
    (A : K →* Equiv.Perm X) (T : Matrix X X ℝ) (ht : Tᵀ = T)
    (hA : ∀ g x y, T (A g x) (A g y) = T x y) {k : ℕ} (hk : k ≠ 0)
    (hpos : ∀ x y, 0 < (T ^ k) x y) :
    GenuineConverges (proj (induced A) 1) (T.map Complex.ofRealHom) 1 := by
  obtain ⟨hS, i₀, ρ, ρ₂, hρ, hρ₂0, hρ₂lt, hi₀, hgap, _⟩ :=
    positive_power_spectral_gap A T ht hA hk hpos
  have hq : Tendsto (fun N : ℕ => ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ₂0 hρ.le)
      ((div_lt_one hρ).mpr hρ₂lt)).const_mul ((Fintype.card X - 1 : ℕ) : ℝ)
  have hne : ∀ᶠ N in atTop, ((T.map Complex.ofRealHom) ^ N).trace ≠ 0 := by
    filter_upwards [hq.eventually (gt_mem_nhds zero_lt_one)] with N hN
    exact (spectral_gap_rate hS (proj_hermitian (induced A) 1 (induced_unitary A))
      (proj_idem (induced A) 1) hρ hi₀ hρ₂0 hgap hN).1
  exact ⟨hne, ratio_tendsto_one A T ht hA hk hpos⟩

/-- Strengthens `T001_136.graph_limit` with eventual denominator nonvanishing and an explicit
exponential spectral-gap rate `O((ρ₂/ρ)^N)` for the difference between `interiorProj` and `fullProj`. -/
theorem graph_spectral_gap_rate {V E G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : E → V) (B : Set V) (T : Matrix (E → G) (E → G) ℝ) (ht : Tᵀ = T)
    (hA : ∀ g x y, T (linkAction s t g x) (linkAction s t g y) = T x y) {k : ℕ} (hk : k ≠ 0)
    (hpos : ∀ x y, 0 < (T ^ k) x y) :
    GenuineConverges (fullProj G s t) (T.map Complex.ofRealHom) 1 ∧
      GenuineConverges (interiorProj G s t B) (T.map Complex.ofRealHom) 1 ∧
      ∃ ρ ρ₂ : ℝ, 0 < ρ ∧ 0 ≤ ρ₂ ∧ ρ₂ < ρ ∧
        ∀ N : ℕ, ((Fintype.card (E → G) - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N < 1 →
          ((T.map Complex.ofRealHom) ^ N).trace ≠ 0 ∧
          ‖traceRatio (interiorProj G s t B) (T.map Complex.ofRealHom) N -
              traceRatio (fullProj G s t) (T.map Complex.ofRealHom) N‖ ≤
            ((interiorProj G s t B - fullProj G s t).trace.re * (ρ₂ / ρ) ^ N) /
              (1 - ((Fintype.card (E → G) - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N) := by
  have hg1 := ratio_tendsto_one_genuine (linkAction s t) T ht hA hk hpos
  have hg2 := ratio_tendsto_one_genuine (interiorAction s t B) T ht (fun g => hA g.1) hk hpos
  obtain ⟨hS, i₀, ρ, ρ₂, hρ, hρ₂0, hρ₂lt, hi₀, hgap, hfix⟩ :=
    positive_power_spectral_gap (linkAction s t) T ht hA hk hpos
  have hnest := proj_nested (induced (linkAction (G := G) s t)) (interiorGroup B)
  have hw_full : weight hS (fullProj G s t) i₀ = 1 := by
    have hf : fullProj G s t *ᵥ (fun x => eigenMatrix hS x i₀) = fun x => eigenMatrix hS x i₀ :=
      proj_fixed (induced (linkAction (G := G) s t)) 1 _ fun g => by simpa using hfix g
    have e : ((eigenMatrix hS)ᴴ * fullProj G s t * eigenMatrix hS) i₀ i₀ =
        ((eigenMatrix hS)ᴴ * eigenMatrix hS) i₀ i₀ := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ => congrArg _ (congrFun hf x)
    rw [weight, e, eigenMatrix_star_mul, one_apply_eq, Complex.one_re]
  have hw_int : weight hS (interiorProj G s t B) i₀ = 1 := by
    have hf : interiorProj G s t B *ᵥ (fun x => eigenMatrix hS x i₀) = fun x => eigenMatrix hS x i₀ :=
      proj_fixed (induced (interiorAction (G := G) s t B)) 1 _ fun g => by
        change induced (linkAction (G := G) s t) g.1 *ᵥ (fun x => eigenMatrix hS x i₀) =
          (1 : ℂ) • (fun x => eigenMatrix hS x i₀)
        rw [one_smul]; exact hfix g.1
    have e : ((eigenMatrix hS)ᴴ * interiorProj G s t B * eigenMatrix hS) i₀ i₀ =
        ((eigenMatrix hS)ᴴ * eigenMatrix hS) i₀ i₀ := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ => congrArg _ (congrFun hf x)
    rw [weight, e, eigenMatrix_star_mul, one_apply_eq, Complex.one_re]
  refine ⟨hg1, hg2, ρ, ρ₂, hρ, hρ₂0, hρ₂lt, fun N hN => ?_⟩
  exact nested_spectral_gap_rate hS
    (proj_hermitian (induced (linkAction (G := G) s t)) 1 (induced_unitary _))
    (proj_idem (induced (linkAction (G := G) s t)) 1)
    (proj_hermitian (induced (interiorAction (G := G) s t B)) 1 (induced_unitary _))
    (proj_idem (induced (interiorAction (G := G) s t B)) 1)
    hnest.2 hnest.1 hρ hi₀ hρ₂0 hgap hw_full hw_int hN

end GenuineAndRate

/-! ## Section 3: Simple top-modulus eigenvalue classification and 1D character projectors -/

section CharacterProjectors

variable {X K : Type*} [Fintype X] [DecidableEq X] [Group K] [Fintype K]

omit [Fintype K] in
/-- If Hermitian `S` commutes with a unitary representation `U` and has a unique (simple) eigenvalue
of maximal modulus `ρ > 0` at index `i₀`, then there exists a 1D character `χ₀ : K →* ℂ` by which
the top eigenvector transforms (`U g *ᵥ v₀ = χ₀ g • v₀`). -/
theorem simple_top_eigenvector_character {S : Matrix X X ℂ} (hS : S.IsHermitian)
    (U : K →* Matrix X X ℂ) (_hu : ∀ g, (U g)ᴴ = U g⁻¹) (hcomm : ∀ g, Commute (U g) S)
    {i₀ : X} {ρ : ℝ} (_hρ : 0 < ρ) (hi₀ : |hS.eigenvalues i₀| = ρ)
    (huniq : ∀ j, j ≠ i₀ → |hS.eigenvalues j| < ρ) :
    ∃ χ₀ : K →* ℂ, ∀ g, U g *ᵥ (fun x => eigenMatrix hS x i₀) = χ₀ g • (fun x => eigenMatrix hS x i₀) := by
  let v₀ : X → ℂ := fun x => eigenMatrix hS x i₀
  have hS_mul : S * eigenMatrix hS = eigenMatrix hS * diagonal (fun k => (hS.eigenvalues k : ℂ)) := by
    simpa [pow_one] using pow_mul_eigen hS 1
  have hS_star : (eigenMatrix hS)ᴴ * S =
      diagonal (fun k => (hS.eigenvalues k : ℂ)) * (eigenMatrix hS)ᴴ := by
    have h := congrArg Matrix.conjTranspose hS_mul
    rw [conjTranspose_mul, conjTranspose_mul, hS.eq, diagonal_conjTranspose] at h
    have hdiag : (star fun k => (hS.eigenvalues k : ℂ)) = fun k => (hS.eigenvalues k : ℂ) := by
      funext k; simp
    rwa [hdiag] at h
  have hcoord (g : K) (j : X) (hj : j ≠ i₀) : ((eigenMatrix hS)ᴴ * U g * eigenMatrix hS) j i₀ = 0 := by
    have h1 : (hS.eigenvalues j : ℂ) * ((eigenMatrix hS)ᴴ * U g * eigenMatrix hS) j i₀ =
        ((eigenMatrix hS)ᴴ * S * U g * eigenMatrix hS) j i₀ := by
      have hm : diagonal (fun k => (hS.eigenvalues k : ℂ)) * ((eigenMatrix hS)ᴴ * U g * eigenMatrix hS) =
          (eigenMatrix hS)ᴴ * S * U g * eigenMatrix hS := by
        calc diagonal (fun k => (hS.eigenvalues k : ℂ)) * ((eigenMatrix hS)ᴴ * U g * eigenMatrix hS)
            = (diagonal (fun k => (hS.eigenvalues k : ℂ)) * (eigenMatrix hS)ᴴ) * U g * eigenMatrix hS := by
              simp only [Matrix.mul_assoc]
          _ = (eigenMatrix hS)ᴴ * S * U g * eigenMatrix hS := by rw [← hS_star]
      rw [← hm, diagonal_mul]
    have h2 : ((eigenMatrix hS)ᴴ * S * U g * eigenMatrix hS) j i₀ =
        ((eigenMatrix hS)ᴴ * U g * eigenMatrix hS) j i₀ * (hS.eigenvalues i₀ : ℂ) := by
      have hm : (eigenMatrix hS)ᴴ * S * U g * eigenMatrix hS =
          ((eigenMatrix hS)ᴴ * U g * eigenMatrix hS) * diagonal (fun k => (hS.eigenvalues k : ℂ)) := by
        calc (eigenMatrix hS)ᴴ * S * U g * eigenMatrix hS
            = (eigenMatrix hS)ᴴ * (S * U g) * eigenMatrix hS := by simp only [Matrix.mul_assoc]
          _ = (eigenMatrix hS)ᴴ * (U g * S) * eigenMatrix hS := by rw [(hcomm g).eq]
          _ = (eigenMatrix hS)ᴴ * U g * (S * eigenMatrix hS) := by simp only [Matrix.mul_assoc]
          _ = ((eigenMatrix hS)ᴴ * U g * eigenMatrix hS) * diagonal (fun k => (hS.eigenvalues k : ℂ)) := by
              rw [hS_mul]; simp only [Matrix.mul_assoc]
      rw [hm, mul_diagonal]
    have hne : (hS.eigenvalues j : ℂ) ≠ (hS.eigenvalues i₀ : ℂ) := by
      intro heq
      have hr : hS.eigenvalues j = hS.eigenvalues i₀ := Complex.ofReal_injective heq
      have := huniq j hj
      rw [hr, hi₀] at this
      exact lt_irrefl ρ this
    have hzero : ((hS.eigenvalues j : ℂ) - (hS.eigenvalues i₀ : ℂ)) *
        ((eigenMatrix hS)ᴴ * U g * eigenMatrix hS) j i₀ = 0 := by
      linear_combination h1.trans h2
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  let c : K → ℂ := fun g => ((eigenMatrix hS)ᴴ * U g * eigenMatrix hS) i₀ i₀
  have hact (g : K) : U g *ᵥ v₀ = c g • v₀ := by
    have hmul : U g * eigenMatrix hS = eigenMatrix hS * ((eigenMatrix hS)ᴴ * U g * eigenMatrix hS) := by
      calc U g * eigenMatrix hS = 1 * (U g * eigenMatrix hS) := (Matrix.one_mul _).symm
        _ = (eigenMatrix hS * (eigenMatrix hS)ᴴ) * (U g * eigenMatrix hS) := by rw [eigenMatrix_mul_star]
        _ = eigenMatrix hS * ((eigenMatrix hS)ᴴ * U g * eigenMatrix hS) := by simp only [Matrix.mul_assoc]
    funext x
    have h1 : (U g *ᵥ v₀) x = (U g * eigenMatrix hS) x i₀ := rfl
    rw [h1, hmul, Matrix.mul_apply, Finset.sum_eq_single i₀]
    · simp [c, v₀, mul_comm]
    · intro j _ hj
      rw [hcoord g j hj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv₀_ne : ∃ x, v₀ x ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := congrFun (congrFun (eigenMatrix_star_mul hS) i₀) i₀
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun x _ => by
      change (eigenMatrix hS)ᴴ i₀ x * v₀ x = 0
      rw [h x, mul_zero], one_apply_eq] at h1
    exact zero_ne_one h1
  obtain ⟨x₀, hx₀⟩ := hv₀_ne
  let χ₀ : K →* ℂ := {
    toFun := c
    map_one' := by
      have h1 := congrFun (hact 1) x₀
      rw [map_one, one_mulVec, Pi.smul_apply, smul_eq_mul] at h1
      exact mul_right_cancel₀ hx₀ (by rw [one_mul]; exact h1.symm)
    map_mul' := fun g h => by
      have h1 : U (g * h) *ᵥ v₀ = (c g * c h) • v₀ := by
        rw [map_mul, ← mulVec_mulVec, hact h, mulVec_smul, hact g, smul_smul, mul_comm]
      have h2 := congrFun ((hact (g * h)).symm.trans h1) x₀
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      exact mul_right_cancel₀ hx₀ h2
  }
  exact ⟨χ₀, hact⟩

/-- For Hermitian `S` with a simple unique top-modulus eigenvalue of positive modulus `ρ > 0` whose
eigenvector transforms by character `χ₀` under a unitary representation `U` of a finite group `K`
(commuting with `S`), the trace ratio of the 1D character projector `proj U χ` genuinely converges
to `1` if `χ = χ₀` and to `0` if `χ ≠ χ₀`. -/
theorem simple_top_char_proj_limit {S : Matrix X X ℂ} (hS : S.IsHermitian)
    (U : K →* Matrix X X ℂ) (hu : ∀ g, (U g)ᴴ = U g⁻¹) (_hcomm : ∀ g, Commute (U g) S)
    {i₀ : X} {ρ : ℝ} (hρ : 0 < ρ) (hi₀ : |hS.eigenvalues i₀| = ρ)
    (huniq : ∀ j, j ≠ i₀ → |hS.eigenvalues j| < ρ)
    {χ₀ : K →* ℂ} (hχ₀ : ∀ g, U g *ᵥ (fun x => eigenMatrix hS x i₀) = χ₀ g • (fun x => eigenMatrix hS x i₀))
    (χ : K →* ℂ) :
    GenuineConverges (proj U χ) S (if χ = χ₀ then (1 : ℂ) else 0) := by
  have hP : (proj U χ).IsHermitian := proj_hermitian U χ hu
  have hiP : proj U χ * proj U χ = proj U χ := proj_idem U χ
  have hact_proj : proj U χ *ᵥ (fun x => eigenMatrix hS x i₀) =
      (if χ = χ₀ then (1 : ℂ) else 0) • (fun x => eigenMatrix hS x i₀) := by
    split_ifs with heq
    · subst heq
      rw [one_smul]
      exact proj_fixed U χ _ hχ₀
    · rw [zero_smul]
      have hfix0 : proj U χ₀ *ᵥ (fun x => eigenMatrix hS x i₀) = fun x => eigenMatrix hS x i₀ :=
        proj_fixed U χ₀ _ hχ₀
      rw [← hfix0, mulVec_mulVec, proj_orthogonal U χ χ₀ heq, zero_mulVec]
  have hw₀ : weight hS (proj U χ) i₀ = if χ = χ₀ then 1 else 0 := by
    have e : ((eigenMatrix hS)ᴴ * proj U χ * eigenMatrix hS) i₀ i₀ =
        (if χ = χ₀ then (1 : ℂ) else 0) * ((eigenMatrix hS)ᴴ * eigenMatrix hS) i₀ i₀ := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h := congrFun hact_proj x
      change (eigenMatrix hS)ᴴ i₀ x * (proj U χ *ᵥ fun y => eigenMatrix hS y i₀) x = _
      rw [h, Pi.smul_apply, smul_eq_mul]
      ring
    rw [weight, e, eigenMatrix_star_mul, one_apply_eq, mul_one]
    split_ifs <;> simp
  -- Find `ρ₂ < ρ` bounding all other eigenvalues
  obtain ⟨ρ₂, hρ₂0, hρ₂lt, hgap⟩ : ∃ ρ₂, 0 ≤ ρ₂ ∧ ρ₂ < ρ ∧ ∀ j, j ≠ i₀ → |hS.eigenvalues j| ≤ ρ₂ := by
    by_cases hemp : (Finset.univ.erase i₀).Nonempty
    · obtain ⟨j₂, hj₂_mem, hj₂_max⟩ := (Finset.univ.erase i₀).exists_max_image (fun j => |hS.eigenvalues j|) hemp
      exact ⟨|hS.eigenvalues j₂|, abs_nonneg _, huniq j₂ (Finset.ne_of_mem_erase hj₂_mem),
        fun j hj => hj₂_max j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ⟨0, le_rfl, hρ, fun j hj => by
        have : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
        rw [hemp] at this; exact absurd this (Finset.notMem_empty _)⟩
  have hq : Tendsto (fun N : ℕ => ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ₂0 hρ.le)
      ((div_lt_one hρ).mpr hρ₂lt)).const_mul ((Fintype.card X - 1 : ℕ) : ℝ)
  have hne : ∀ᶠ N in atTop, (S ^ N).trace ≠ 0 := by
    filter_upwards [hq.eventually (gt_mem_nhds zero_lt_one)] with N hN
    exact (spectral_gap_rate hS hP hiP hρ hi₀ hρ₂0 hgap hN).1
  refine ⟨hne, ?_⟩
  have hlim_zero : Tendsto (fun N : ℕ =>
      ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N /
        (1 - ((Fintype.card X - 1 : ℕ) : ℝ) * (ρ₂ / ρ) ^ N)) atTop (𝓝 0) := by
    have h1 := hq.div (tendsto_const_nhds.sub hq) (by norm_num : (1 - 0 : ℝ) ≠ 0)
    rw [zero_div] at h1
    exact h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim_zero
  filter_upwards [hq.eventually (gt_mem_nhds zero_lt_one)] with N hN
  have hrate := (spectral_gap_rate hS hP hiP hρ hi₀ hρ₂0 hgap hN).2
  have hcast : (weight hS (proj U χ) i₀ : ℂ) = if χ = χ₀ then (1 : ℂ) else 0 := by
    rw [hw₀]; split_ifs <;> simp
  rw [hcast] at hrate
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hrate

/-- For a real symmetric matrix `T` on a nonempty finite set `X` invariant under a permutation action
`A` of a finite group `K` with `T^k > 0` (`k ≥ 1`), every nontrivial 1D character projector
`proj (induced A) χ` (`χ ≠ 1`) has trace ratio genuinely converging to `0`, while `χ = 1` genuinely
converges to `1`. -/
theorem positive_power_char_proj_limit [Nonempty X] (A : K →* Equiv.Perm X)
    (T : Matrix X X ℝ) (ht : Tᵀ = T) (hA : ∀ g x y, T (A g x) (A g y) = T x y)
    {k : ℕ} (hk : k ≠ 0) (hpos : ∀ x y, 0 < (T ^ k) x y) (χ : K →* ℂ) :
    GenuineConverges (proj (induced A) χ) (T.map Complex.ofRealHom) (if χ = 1 then (1 : ℂ) else 0) := by
  obtain ⟨hS, i₀, ρ, ρ₂, hρ, hρ₂0, hρ₂lt, hi₀, hgap, hfix⟩ :=
    positive_power_spectral_gap A T ht hA hk hpos
  have hcomm : ∀ g, Commute (induced A g) (T.map Complex.ofRealHom) := by
    intro g
    change induced A g * T.map Complex.ofRealHom = T.map Complex.ofRealHom * induced A g
    ext x y
    rw [kernel_step, Matrix.mul_apply]
    have h1 : ∑ z, induced A g x z * (T.map Complex.ofRealHom) z y =
        (T.map Complex.ofRealHom) (A g⁻¹ x) y := by
      have he (z : X) : A g z = x ↔ z = A g⁻¹ x := by rw [map_inv]; exact (A g).eq_symm_apply.symm
      simp [induced_apply, he]
    rw [h1, map_apply, map_apply]
    have h2 := hA g (A g⁻¹ x) y
    have hinv : A g (A g⁻¹ x) = x := by
      change (A g * A g⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [hinv] at h2
    exact congrArg Complex.ofReal h2.symm
  exact simple_top_char_proj_limit hS (induced A) (induced_unitary A) hcomm hρ hi₀
    (fun j hj => (hgap j hj).trans_lt hρ₂lt) (χ₀ := 1) (fun g => by simpa using hfix g) χ

/-- Concrete witness that entrywise positivity `T > 0` plus commutation with a general unitary
representation `U` (not a permutation action) does NOT force the top character to be trivial: for
`Multiplicative (ZMod 2)` acting by `U(ofAdd 1) = -1` on `Fin 1` with `T = 1`,
`traceRatio (proj U 1) T` genuinely converges to `0` while `traceRatio (proj U χ) T` genuinely
converges to `1` for the sign character `χ`. -/
theorem unitary_sign_character_witness :
    ∃ (U : Multiplicative (ZMod 2) →* Matrix (Fin 1) (Fin 1) ℂ)
      (χ : Multiplicative (ZMod 2) →* ℂ)
      (T : Matrix (Fin 1) (Fin 1) ℝ),
      (∀ g, (U g)ᴴ = U g⁻¹) ∧ (∀ g, Commute (U g) (T.map Complex.ofRealHom)) ∧
      (∀ x y, 0 < T x y) ∧ χ ≠ 1 ∧
      GenuineConverges (proj U 1) (T.map Complex.ofRealHom) 0 ∧
      GenuineConverges (proj U χ) (T.map Complex.ofRealHom) 1 := by
  let χ : Multiplicative (ZMod 2) →* ℂ := {
    toFun := fun g => if Multiplicative.toAdd g = 0 then 1 else -1
    map_one' := by simp
    map_mul' := fun a b => by
      change (if Multiplicative.toAdd a + Multiplicative.toAdd b = 0 then (1 : ℂ) else -1) =
        (if Multiplicative.toAdd a = 0 then (1 : ℂ) else -1) *
        (if Multiplicative.toAdd b = 0 then (1 : ℂ) else -1)
      have ha : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 := by
        fin_cases a <;> decide
      have hb : Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 := by
        fin_cases b <;> decide
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
      · norm_num
      · norm_num
      · norm_num
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h11]; norm_num
  }
  let U : Multiplicative (ZMod 2) →* Matrix (Fin 1) (Fin 1) ℂ := {
    toFun := fun g => χ g • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    map_one' := by simp [χ]
    map_mul' := fun a b => by
      change χ (a * b) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = (χ a • 1) * (χ b • 1)
      rw [map_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  }
  let T : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hχne : χ ≠ 1 := by
    intro h
    have h1 := congrFun (congrArg DFunLike.coe h) (Multiplicative.ofAdd (1 : ZMod 2))
    have h2 : χ (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
      change (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = -1
      have : (1 : ZMod 2) ≠ 0 := by decide
      simp [this]
    rw [h2, MonoidHom.one_apply] at h1
    norm_num at h1
  have hT1 : T.map Complex.ofRealHom = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [T]
  have hTpow (N : ℕ) : (T.map Complex.ofRealHom) ^ N = 1 := by rw [hT1, one_pow]
  have hχ0 : χ (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by
    change (if (0 : ZMod 2) = 0 then (1 : ℂ) else -1) = 1; simp
  have hχ1 : χ (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
    change (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = -1
    have : (1 : ZMod 2) ≠ 0 := by decide
    simp [this]
  have hp1 : proj U 1 = 0 := by
    rw [proj]
    have hsum : ∑ g : Multiplicative (ZMod 2), ((1 : Multiplicative (ZMod 2) →* ℂ) g)⁻¹ • U g = 0 := by
      have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) =
          {Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      ext a b; fin_cases a; fin_cases b
      change (((1 : ℂ)⁻¹ • (χ (Multiplicative.ofAdd (0 : ZMod 2)) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) +
        ((1 : ℂ)⁻¹ • (χ (Multiplicative.ofAdd (1 : ZMod 2)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))) 0 0 = 0
      rw [hχ0, hχ1]
      simp
    rw [hsum, smul_zero]
  have hpχ : proj U χ = 1 := by
    rw [proj]
    have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
    have hterm (g : Multiplicative (ZMod 2)) : (χ g)⁻¹ • U g = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      change (χ g)⁻¹ • (χ g • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1
      rw [smul_smul, inv_mul_cancel₀ (character_ne χ g), one_smul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, hcard, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    norm_num
  refine ⟨U, χ, T, ?_, ?_, ?_, hχne, ?_, ?_⟩
  · intro g
    have hinv : g⁻¹ = g := by fin_cases g <;> decide
    have hreal : star (χ g) = χ g := by
      change star (if Multiplicative.toAdd g = 0 then (1 : ℂ) else -1) =
        if Multiplicative.toAdd g = 0 then (1 : ℂ) else -1
      split_ifs <;> simp
    rw [hinv]
    change (χ g • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ = χ g • 1
    rw [conjTranspose_smul, hreal, conjTranspose_one]
  · intro g; rw [hT1]; exact Commute.one_right _
  · intro x y; fin_cases x; fin_cases y; simp [T]
  · refine ⟨Eventually.of_forall fun N => by rw [hTpow]; simp, ?_⟩
    exact tendsto_const_nhds.congr fun N => by rw [traceRatio, hp1, Matrix.zero_mul, Matrix.trace_zero, zero_div]
  · refine ⟨Eventually.of_forall fun N => by rw [hTpow]; simp, ?_⟩
    exact tendsto_const_nhds.congr fun N => by rw [traceRatio, hpχ, hTpow]; simp

end CharacterProjectors

/-! ## Section 4: Disconnected finite graphs and triviality of graph gauge actions -/

section DisconnectedGraphs

variable {V E G : Type*} [Group G]

/-- Connected-component equivalence relation on vertices. -/
def compSetoid (s t : E → V) : Setoid V where
  r := Relation.EqvGen (fun v w => ∃ e, s e = v ∧ t e = w)
  iseqv := Relation.EqvGen.equivalence _

/-- Connected components of `(V, E, s, t)`. -/
abbrev Comp (s t : E → V) := Quotient (compSetoid s t)

/-- Vertices in component `c`. -/
abbrev CompVerts (s t : E → V) (c : Comp s t) := {v : V // Quotient.mk (compSetoid s t) v = c}

/-- Edges in component `c`. -/
abbrev CompEdges (s t : E → V) (c : Comp s t) := {e : E // Quotient.mk (compSetoid s t) (s e) = c}

theorem comp_edge_target {s t : E → V} (e : E) :
    Quotient.mk (compSetoid s t) (t e) = Quotient.mk (compSetoid s t) (s e) :=
  (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩)).symm

/-- Source map restricted to component `c`. -/
def compS (s t : E → V) (c : Comp s t) (e : CompEdges s t c) : CompVerts s t c :=
  ⟨s e.1, e.2⟩

/-- Target map restricted to component `c`. -/
def compT (s t : E → V) (c : Comp s t) (e : CompEdges s t c) : CompVerts s t c :=
  ⟨t e.1, (comp_edge_target e.1).trans e.2⟩

theorem comp_nonempty {s t : E → V} (c : Comp s t) : Nonempty (CompVerts s t c) := by
  obtain ⟨v, rfl⟩ := Quotient.exists_rep c
  exact ⟨⟨v, rfl⟩⟩

theorem comp_linked {s t : E → V} (c : Comp s t) : Linked (compS s t c) (compT s t c) := by
  intro ⟨v, hv⟩ ⟨w, hw⟩
  have hrel : Relation.EqvGen (fun a b => ∃ e, s e = a ∧ t e = b) v w :=
    Quotient.exact (hv.trans hw.symm)
  have hlift : ∀ a b, Relation.EqvGen (fun a b => ∃ e, s e = a ∧ t e = b) a b →
      ∀ (ha : Quotient.mk (compSetoid s t) a = c) (hb : Quotient.mk (compSetoid s t) b = c),
        Relation.EqvGen (fun x y : CompVerts s t c => ∃ e, compS s t c e = x ∧ compT s t c e = y)
          ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b h
    induction h with
    | rel x y h =>
      obtain ⟨e, rfl, rfl⟩ := h
      intro ha hb
      exact .rel _ _ ⟨⟨e, ha⟩, rfl, rfl⟩
    | refl x =>
      intro ha hb
      exact .refl _
    | symm x y h ih =>
      intro ha hb
      exact .symm _ _ (ih hb ha)
    | trans x y z h1 h2 ih1 ih2 =>
      intro ha hc
      have hy : Quotient.mk (compSetoid s t) y = c :=
        (Quotient.sound h1).symm.trans ha
      exact .trans _ _ _ (ih1 ha hy) (ih2 hy hc)
  exact hlift v w hrel hv hw

section ComponentOrbits

variable [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Betti number `|E_c| + 1 - |V_c|` of connected component `c`. -/
def compBetti (s t : E → V) (c : Comp s t) [Fintype (CompVerts s t c)] [Fintype (CompEdges s t c)] : ℕ :=
  Fintype.card (CompEdges s t c) + 1 - Fintype.card (CompVerts s t c)

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem compBetti_spec (s t : E → V) (c : Comp s t)
    [Fintype (CompVerts s t c)] [Fintype (CompEdges s t c)] :
    Fintype.card (CompEdges s t c) + 1 = Fintype.card (CompVerts s t c) + compBetti s t c := by
  classical
  have : Nonempty (CompVerts s t c) := comp_nonempty c
  obtain ⟨b, hb⟩ := edges_ge (comp_linked (s := s) (t := t) c)
  rw [compBetti]
  omega

/-- Product equivalence splitting `(E → G)` across connected components. -/
def configCompEquiv (s t : E → V) :
    (E → G) ≃ ∀ c : Comp s t, CompEdges s t c → G where
  toFun x c e := x e.1
  invFun f e := f (Quotient.mk (compSetoid s t) (s e)) ⟨e, rfl⟩
  left_inv x := by funext e; rfl
  right_inv f := by funext c ⟨e, he⟩; subst he; rfl

/-- Product equivalence splitting `(V → G)` across connected components. -/
def gaugeCompEquiv (s t : E → V) :
    (V → G) ≃* ∀ c : Comp s t, CompVerts s t c → G where
  toFun g c v := g v.1
  invFun f v := f (Quotient.mk (compSetoid s t) v) ⟨v, rfl⟩
  left_inv g := by funext v; rfl
  right_inv f := by funext c ⟨v, hv⟩; subst hv; rfl
  map_mul' _ _ := rfl

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem configCompEquiv_linkAction (s t : E → V) (g : V → G) (x : E → G) (c : Comp s t) :
    configCompEquiv s t (linkAction s t g x) c =
      linkAction (compS s t c) (compT s t c) (gaugeCompEquiv s t g c) (configCompEquiv s t x c) := by
  funext ⟨e, he⟩
  rfl

/-- Orbit count of a product action is the product of component orbit counts. -/
theorem orbitCount_pi {ι : Type*} [Fintype ι] {Ki Xi : ι → Type*}
    [∀ i, Group (Ki i)] (Ai : ∀ i, Ki i →* Equiv.Perm (Xi i)) :
    let A : (∀ i, Ki i) →* Equiv.Perm (∀ i, Xi i) := {
      toFun := fun g => Equiv.piCongrRight fun i => Ai i (g i)
      map_one' := by ext f i; simp
      map_mul' := fun g h => by ext f i; simp
    }
    orbitCount A = ∏ i, orbitCount (Ai i) := by
  classical
  intro A
  have e : Quotient (orbitSetoid A) ≃ ∀ i, Quotient (orbitSetoid (Ai i)) := {
    toFun := Quotient.lift (fun f i => Quotient.mk (orbitSetoid (Ai i)) (f i)) fun f₁ f₂ ⟨g, hg⟩ => by
      funext i
      exact Quotient.sound ⟨g i, congrFun hg i⟩
    invFun := fun q => Quotient.mk (orbitSetoid A) fun i => (q i).out
    left_inv := fun q => by
      induction q using Quotient.ind with
      | _ f =>
        refine Quotient.sound ?_
        have h (i : ι) : ∃ g, Ai i g (Quotient.mk (orbitSetoid (Ai i)) (f i)).out = f i :=
          Quotient.exact (Quotient.out_eq (Quotient.mk (orbitSetoid (Ai i)) (f i)))
        exact ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec⟩
    right_inv := fun q => by
      funext i
      exact Quotient.out_eq (q i)
  }
  rw [orbitCount, Nat.card_congr e, Nat.card_pi]
  rfl

omit [Fintype V] [Fintype E] in
/-- On an arbitrary (possibly disconnected or empty) finite graph, the full orbit count factors
over connected components. -/
theorem disconnected_full_orbits (s t : E → V) [DecidableEq (Comp s t)] [Fintype (Comp s t)]
    [∀ c : Comp s t, Fintype (CompVerts s t c)] [∀ c : Comp s t, Fintype (CompEdges s t c)] :
    orbitCount (linkAction (G := G) s t) * Fintype.card G ^ Fintype.card (Comp s t) =
      ∏ c : Comp s t, ∑ a : G, centralizerCard a ^ compBetti s t c := by
  classical
  let Acomp : (∀ c : Comp s t, CompVerts s t c → G) →* Equiv.Perm (∀ c : Comp s t, CompEdges s t c → G) := {
    toFun := fun g => Equiv.piCongrRight fun c => linkAction (compS s t c) (compT s t c) (g c)
    map_one' := by ext f c e; simp
    map_mul' := fun g h => by ext f c e; simp
  }
  have heq : orbitCount (linkAction (G := G) s t) = orbitCount Acomp := by
    refine Nat.card_congr (Quotient.congr (configCompEquiv s t) fun x y => ?_)
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨gaugeCompEquiv s t g, ?_⟩
      funext c
      change linkAction (compS s t c) (compT s t c) (gaugeCompEquiv s t g c) (configCompEquiv s t x c) = _
      rw [← configCompEquiv_linkAction, hg]
    · rintro ⟨g, hg⟩
      refine ⟨(gaugeCompEquiv s t).symm g, ?_⟩
      apply (configCompEquiv s t).injective
      funext c
      rw [configCompEquiv_linkAction, MulEquiv.apply_symm_apply]
      exact congrFun hg c
  have hpow_prod : Fintype.card G ^ Fintype.card (Comp s t) = ∏ _c : Comp s t, Fintype.card G := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [heq, orbitCount_pi fun c => linkAction (G := G) (compS s t c) (compT s t c),
    hpow_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  have : Nonempty (CompVerts s t c) := comp_nonempty c
  exact full_orbits (comp_linked c) (compBetti_spec s t c)

/-- Boundary subset restricted to connected component `c`. -/
def compBoundary (s t : E → V) (B : Finset V) (c : Comp s t)
    [Fintype (CompVerts s t c)] [DecidablePred fun v : CompVerts s t c => v.1 ∈ B] :
    Finset (CompVerts s t c) :=
  Finset.univ.filter fun v => v.1 ∈ B

omit [Fintype E] in
/-- On an arbitrary (possibly disconnected or empty) finite graph, the interior orbit count factors
over connected components. -/
theorem disconnected_interior_orbits (s t : E → V) (B : Finset V)
    [DecidableEq (Comp s t)] [Fintype (Comp s t)]
    [∀ c : Comp s t, Fintype (CompVerts s t c)] [∀ c : Comp s t, Fintype (CompEdges s t c)]
    [∀ c : Comp s t, DecidablePred fun v : CompVerts s t c => v.1 ∈ B] :
    orbitCount (interiorAction (G := G) s t B) * Fintype.card G ^ Fintype.card (Comp s t) =
      ∏ c : Comp s t,
        if (compBoundary s t B c).Nonempty then
          Fintype.card G ^ (compBetti s t c + (compBoundary s t B c).card)
        else
          ∑ a : G, centralizerCard a ^ compBetti s t c := by
  classical
  let Kcomp (c : Comp s t) := interiorGroup (G := G) ((compBoundary s t B c : Finset (CompVerts s t c)) : Set (CompVerts s t c))
  let geq : interiorGroup (G := G) (B : Set V) ≃* ∀ c : Comp s t, Kcomp c := {
    toFun := fun g c => ⟨fun v => g.1 v.1, fun v hv => g.2 v.1 (by
      simpa [compBoundary] using hv)⟩
    invFun := fun f => ⟨fun v => (f (Quotient.mk (compSetoid s t) v)).1 ⟨v, rfl⟩, fun v hv =>
      (f (Quotient.mk (compSetoid s t) v)).2 ⟨v, rfl⟩ (by simpa [compBoundary] using hv)⟩
    left_inv := fun g => Subtype.ext (funext fun v => rfl)
    right_inv := fun f => funext fun c => Subtype.ext (funext fun ⟨v, hv⟩ => by subst hv; rfl)
    map_mul' := fun _ _ => rfl
  }
  let Acomp : (∀ c : Comp s t, Kcomp c) →* Equiv.Perm (∀ c : Comp s t, CompEdges s t c → G) := {
    toFun := fun g => Equiv.piCongrRight fun c =>
      interiorAction (compS s t c) (compT s t c) ((compBoundary s t B c : Finset _) : Set _) (g c)
    map_one' := by ext f c e; simp
    map_mul' := fun g h => by ext f c e; simp
  }
  have heq : orbitCount (interiorAction (G := G) s t B) = orbitCount Acomp := by
    refine Nat.card_congr (Quotient.congr (configCompEquiv s t) fun x y => ?_)
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨geq g, ?_⟩
      funext c
      exact (configCompEquiv_linkAction s t g.1 x c).symm.trans (congrArg (fun z => configCompEquiv s t z c) hg)
    · rintro ⟨g, hg⟩
      refine ⟨geq.symm g, ?_⟩
      apply (configCompEquiv s t).injective
      funext c
      change configCompEquiv s t (linkAction s t (geq.symm g).1 x) c = _
      have h1 := configCompEquiv_linkAction s t (geq.symm g).1 x c
      have h2 : gaugeCompEquiv s t (geq.symm g).1 c = (g c).1 := by
        funext ⟨v, hv⟩; subst hv; rfl
      rw [h1, h2]
      exact congrFun hg c
  have hpow_prod : Fintype.card G ^ Fintype.card (Comp s t) = ∏ _c : Comp s t, Fintype.card G := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [heq, orbitCount_pi fun c =>
    interiorAction (G := G) (compS s t c) (compT s t c) ((compBoundary s t B c : Finset _) : Set _),
    hpow_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  have : Nonempty (CompVerts s t c) := comp_nonempty c
  split_ifs with hB
  · exact interior_orbits (comp_linked c) (compBetti_spec s t c) hB
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hempty : orbitCount (interiorAction (G := G) (compS s t c) (compT s t c)
        ((compBoundary s t B c : Finset _) : Set _)) =
        orbitCount (linkAction (G := G) (compS s t c) (compT s t c)) := by
      have hproj := interiorProj_empty (G := G) (compS s t c) (compT s t c)
      rw [hB, Finset.coe_empty]
      exact (proj_eq_iff (linkAction (G := G) (compS s t c) (compT s t c)) (interiorGroup ∅)).mp hproj
    rw [hempty]
    exact full_orbits (comp_linked c) (compBetti_spec s t c)

/-- Rank difference between `interiorProj` and `fullProj` on an arbitrary finite graph. -/
theorem disconnected_rank_difference (s t : E → V) (B : Finset V)
    [DecidableEq (Comp s t)] [Fintype (Comp s t)]
    [∀ c : Comp s t, Fintype (CompVerts s t c)] [∀ c : Comp s t, Fintype (CompEdges s t c)]
    [∀ c : Comp s t, DecidablePred fun v : CompVerts s t c => v.1 ∈ B] :
    (((interiorProj G s t B).rank : ℚ) - (fullProj G s t).rank) *
        (Fintype.card G : ℚ) ^ Fintype.card (Comp s t) =
      (∏ c : Comp s t,
        if (compBoundary s t B c).Nonempty then
          (Fintype.card G : ℚ) ^ (compBetti s t c + (compBoundary s t B c).card)
        else
          ∑ a : G, (centralizerCard a : ℚ) ^ compBetti s t c) -
      ∏ c : Comp s t, ∑ a : G, (centralizerCard a : ℚ) ^ compBetti s t c := by
  rw [(rank_orbits s t _).1, (rank_orbits s t (B : Set V)).2, sub_mul]
  have h1 := disconnected_interior_orbits (G := G) s t B
  have h2 := disconnected_full_orbits (G := G) s t
  congr 1
  · have h1q : ((orbitCount (interiorAction (G := G) s t B) *
        Fintype.card G ^ Fintype.card (Comp s t) : ℕ) : ℚ) =
      ((∏ c : Comp s t,
        if (compBoundary s t B c).Nonempty then
          Fintype.card G ^ (compBetti s t c + (compBoundary s t B c).card)
        else
          ∑ a : G, centralizerCard a ^ compBetti s t c : ℕ) : ℚ) := by exact_mod_cast h1
    simpa [Nat.cast_prod, apply_ite Nat.cast] using h1q
  · exact_mod_cast h2

/-- Exact agreement criterion for `interiorProj` and `fullProj` on an arbitrary (possibly
disconnected or empty) finite graph: they agree iff `|G| = 1`, or on every connected component `c`
either `B_c = ∅` or (`|B_c| = 1` and either `G` is abelian or `c` is a tree). -/
theorem disconnected_projectors_agree_iff (s t : E → V) (B : Finset V)
    [DecidableEq (Comp s t)] [Fintype (Comp s t)]
    [∀ c : Comp s t, Fintype (CompVerts s t c)] [∀ c : Comp s t, Fintype (CompEdges s t c)]
    [∀ c : Comp s t, DecidablePred fun v : CompVerts s t c => v.1 ∈ B] :
    interiorProj G s t B = fullProj G s t ↔
      Fintype.card G = 1 ∨
        ∀ c : Comp s t,
          compBoundary s t B c = ∅ ∨
            ((compBoundary s t B c).card = 1 ∧
              ((∀ x y : G, x * y = y * x) ∨ compBetti s t c = 0)) := by
  classical
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hGp : 0 < Fintype.card G ^ Fintype.card (Comp s t) := pow_pos hG _
  have h1 := disconnected_interior_orbits (G := G) s t B
  have h2 := disconnected_full_orbits (G := G) s t
  let f : Comp s t → ℕ := fun c => ∑ a : G, centralizerCard a ^ compBetti s t c
  let g : Comp s t → ℕ := fun c =>
    if (compBoundary s t B c).Nonempty then
      Fintype.card G ^ (compBetti s t c + (compBoundary s t B c).card)
    else f c
  have hfg_le (c : Comp s t) : f c ≤ g c := by
    dsimp only [f, g]
    split_ifs with hB
    · calc ∑ a : G, centralizerCard a ^ compBetti s t c
          ≤ Fintype.card G ^ (compBetti s t c + 1) := centralizer_sum_le _
        _ ≤ Fintype.card G ^ (compBetti s t c + (compBoundary s t B c).card) :=
            Nat.pow_le_pow_right hG (Nat.add_le_add_left hB.card_pos _)
    · exact le_rfl
  have hf_pos (c : Comp s t) : 0 < f c := by
    dsimp only [f]
    exact Finset.sum_pos (fun a _ => pow_pos (centralizerCard_pos a) _) Finset.univ_nonempty
  have hiff : interiorProj G s t B = fullProj G s t ↔ ∏ c : Comp s t, g c = ∏ c : Comp s t, f c := by
    rw [← h1, ← h2]
    refine (proj_eq_iff (linkAction (G := G) s t) (interiorGroup (B : Set V))).trans ?_
    exact ⟨fun h => congrArg (· * Fintype.card G ^ Fintype.card (Comp s t)) h,
      Nat.eq_of_mul_eq_mul_right hGp⟩
  have hprod_eq : ∏ c : Comp s t, g c = ∏ c : Comp s t, f c ↔ ∀ c : Comp s t, g c = f c := by
    constructor
    · intro h c
      by_contra hne
      have hlt : f c < g c := lt_of_le_of_ne (hfg_le c) (Ne.symm hne)
      have hprod_pos : 0 < ∏ c' ∈ Finset.univ.erase c, f c' :=
        Finset.prod_pos fun c' _ => hf_pos c'
      have hrest : ∏ c' ∈ Finset.univ.erase c, f c' ≤ ∏ c' ∈ Finset.univ.erase c, g c' :=
        Finset.prod_le_prod fun c' _ => hfg_le c'
      have hstrict : ∏ c' : Comp s t, f c' < ∏ c' : Comp s t, g c' := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hprod_pos)
          (Nat.mul_le_mul_left _ hrest)
      exact hstrict.ne' h
    · intro h; exact Finset.prod_congr rfl fun c _ => h c
  rw [hiff, hprod_eq]
  constructor
  · intro h
    by_cases hG1 : Fintype.card G = 1
    · exact Or.inl hG1
    right
    intro c
    have hc := h c
    dsimp only [f, g] at hc
    split_ifs at hc with hB
    · right
      have hle : Fintype.card G ^ (compBetti s t c + (compBoundary s t B c).card) ≤
          Fintype.card G ^ (compBetti s t c + 1) := hc.trans_le (centralizer_sum_le _)
      have hcard_le := (Nat.pow_le_pow_iff_right (by omega)).mp hle
      have hcard1 : (compBoundary s t B c).card = 1 := by
        have := hB.card_pos; omega
      rw [hcard1] at hc
      exact ⟨hcard1, ((centralizer_sum_eq_iff (compBetti s t c)).mp hc.symm).symm⟩
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hB)
  · rintro (hG1 | h) c
    · have hs : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hG1.le
      have hcs := (centralizer_sum_eq_iff (G := G) (compBetti s t c)).mpr
        (Or.inr fun x y => Subsingleton.elim _ _)
      dsimp only [f, g]
      split_ifs with hB
      · rw [hcs, hG1, one_pow, one_pow]
      · rfl
    · dsimp only [f, g]
      rcases h c with h0 | ⟨h1, hcomm_or_tree⟩
      · simp [h0]
      · have hne : (compBoundary s t B c).Nonempty := Finset.card_pos.mp (by omega)
        simp only [hne, ite_true, h1]
        exact ((centralizer_sum_eq_iff (compBetti s t c)).mpr hcomm_or_tree.symm).symm

end ComponentOrbits

section ConnectedTriviality

variable [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq G] [Fintype E] [DecidableEq E] in
/-- On a connected graph with at least one vertex, the interior group `interiorGroup B` acts
trivially on all link configurations `E → G` iff `|G| = 1`, or `B = univ`, or `E` is empty, or
`|V| = 1` and `G` is commutative. -/
theorem connected_interior_trivial_iff {s t : E → V} (hc : Linked s t) [Nonempty V] (B : Set V) :
    (∀ g ∈ interiorGroup (G := G) B, ∀ x : E → G, linkAction s t g x = x) ↔
      Fintype.card G = 1 ∨ B = Set.univ ∨ IsEmpty E ∨
        (Fintype.card V = 1 ∧ ∀ x y : G, x * y = y * x) := by
  constructor
  · intro htriv
    by_cases hG1 : Fintype.card G = 1
    · exact Or.inl hG1
    by_cases hB : B = Set.univ
    · exact Or.inr (Or.inl hB)
    by_cases hE : IsEmpty E
    · exact Or.inr (Or.inr (Or.inl hE))
    refine Or.inr (Or.inr (Or.inr ?_))
    rw [not_isEmpty_iff] at hE
    obtain ⟨e₀⟩ := hE
    have hG_nt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by have := Fintype.card_pos (α := G); omega)
    obtain ⟨h₀, hh₀⟩ := exists_ne (1 : G)
    -- Show `|V| = 1`; otherwise there exists `w ∉ B` and another vertex, allowing a non-constant `g ∈ interiorGroup B`.
    have hV1 : Fintype.card V = 1 := by
      by_contra hVne
      have hV_gt : 1 < Fintype.card V := by have := Fintype.card_pos (α := V); omega
      obtain ⟨w, hwB⟩ : ∃ w : V, w ∉ B := by
        by_contra hall; push Not at hall; exact hB (Set.eq_univ_iff_forall.mpr hall)
      let g : V → G := fun v => if v = w then h₀ else 1
      have hgB : g ∈ interiorGroup (G := G) B := fun v hv => by
        have hvw : v ≠ w := fun h => hwB (h ▸ hv)
        simp [g, hvw]
      have hfix := htriv g hgB 1
      -- Connectivity forces `g` to be constant (`g v = g w` for all `v`)
      have hconst : ∀ v : V, g v = g w := fun v =>
        hc.propagate (R := fun a b => g a = g b) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
          (fun e => by
            have := fixed_edge hfix e
            simpa using this) v w
      obtain ⟨u, huw⟩ := Fintype.exists_ne_of_one_lt_card hV_gt w
      have := hconst u
      simp [g, huw] at this
      exact hh₀ this.symm
    have hVsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1.le
    refine ⟨hV1, fun a b => ?_⟩
    -- Since `B ≠ univ` and `|V| = 1`, `B = ∅`, so constant `a` is in `interiorGroup B`.
    have hBempty : B = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      exact hB (Set.eq_univ_iff_forall.mpr fun u => Subsingleton.elim v u ▸ hv)
    let g : V → G := fun _ => a
    have hgB : g ∈ interiorGroup (G := G) B := fun v hv => by rw [hBempty] at hv; exact hv.elim
    have hfix := fixed_edge (htriv g hgB (fun _ => b)) e₀
    exact hfix
  · rintro (hG1 | rfl | hE | ⟨hV1, hcomm⟩) g hg x
    · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hG1.le
      funext e; exact Subsingleton.elim _ _
    · have hg1 : g = 1 := funext fun v => hg v trivial
      rw [hg1, map_one]; rfl
    · funext e; exact hE.elim e
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1.le
      funext e
      rw [linkAction_apply, Subsingleton.elim (t e) (s e), hcomm (g (s e)) (x e),
        mul_inv_cancel_right]

omit [DecidableEq G] [Fintype E] [DecidableEq E] in
/-- Specialization of `connected_interior_trivial_iff` to `B = ∅` (the full gauge group). -/
theorem connected_full_trivial_iff {s t : E → V} (hc : Linked s t) [Nonempty V] :
    (∀ g : V → G, ∀ x : E → G, linkAction s t g x = x) ↔
      Fintype.card G = 1 ∨ IsEmpty E ∨ (Fintype.card V = 1 ∧ ∀ x y : G, x * y = y * x) := by
  have h := connected_interior_trivial_iff (G := G) hc (∅ : Set V)
  have hempty : (∅ : Set V) ≠ Set.univ := by
    obtain ⟨v⟩ := ‹Nonempty V›
    intro h0; exact absurd (h0.symm ▸ Set.mem_univ v) (Set.notMem_empty v)
  have hlhs : (∀ g ∈ interiorGroup (G := G) (∅ : Set V), ∀ x : E → G, linkAction s t g x = x) ↔
      (∀ g : V → G, ∀ x : E → G, linkAction s t g x = x) :=
    ⟨fun h g => h g fun _ hv => hv.elim, fun h g _ => h g⟩
  rw [hlhs] at h
  simpa [hempty] using h

omit [DecidableEq V] in
/-- Simplifies `T001_136.graph_trace_eq_iff` on a connected graph with at least one vertex. -/
theorem connected_graph_trace_eq_iff {s t : E → V} (hc : Linked s t) [Nonempty V] (B : Set V)
    {S : Matrix (E → G) (E → G) ℂ} (hp : S.PosDef) {N : ℕ} (hN : N ≠ 0) :
    (interiorProj G s t B * S ^ N).trace = (S ^ N).trace ↔
      Fintype.card G = 1 ∨ B = Set.univ ∨ IsEmpty E ∨
        (Fintype.card V = 1 ∧ ∀ x y : G, x * y = y * x) := by
  classical
  exact (graph_trace_eq_iff s t B hp hN).trans (connected_interior_trivial_iff hc B)

end ConnectedTriviality

end DisconnectedGraphs

/-! ## Provenance Records -/

def wick_converges_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.wick_converges"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def wick_small_N_zero_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.wick_small_N_zero" }

def unitary_genuine_converges_iff_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.unitary_genuine_converges_iff" }

def unitary_constant_spectrum_converges_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.unitary_constant_spectrum_converges" }

def unitary_zero_den_alternates_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.unitary_zero_den_alternates" }

def unitary_nonvanishing_oscillates_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.unitary_nonvanishing_oscillates" }

def unitary_identity_fails_at_zeros_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.unitary_identity_fails_at_zeros" }

def eventually_trace_ne_zero_iff_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.eventually_trace_ne_zero_iff" }

def genuine_converges_iff_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.genuine_converges_iff" }

def symmetric_no_genuine_convergence_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.symmetric_no_genuine_convergence" }

def symmetric_junk_witness_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.symmetric_junk_witness" }

def spectral_gap_rate_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.spectral_gap_rate" }

def nested_spectral_gap_rate_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.nested_spectral_gap_rate" }

def ratio_tendsto_one_genuine_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.ratio_tendsto_one_genuine" }

def graph_spectral_gap_rate_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.graph_spectral_gap_rate" }

def simple_top_eigenvector_character_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.simple_top_eigenvector_character" }

def simple_top_char_proj_limit_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.simple_top_char_proj_limit" }

def positive_power_char_proj_limit_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.positive_power_char_proj_limit" }

def unitary_sign_character_witness_provenance : ProvenanceRecord :=
  { wick_converges_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.unitary_sign_character_witness" }

def disconnected_full_orbits_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.disconnected_full_orbits"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def disconnected_interior_orbits_provenance : ProvenanceRecord :=
  { disconnected_full_orbits_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.disconnected_interior_orbits" }

def disconnected_rank_difference_provenance : ProvenanceRecord :=
  { disconnected_full_orbits_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.disconnected_rank_difference" }

def disconnected_projectors_agree_iff_provenance : ProvenanceRecord :=
  { disconnected_full_orbits_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.disconnected_projectors_agree_iff" }

def disconnected_projectors_agree_iff_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.disconnected_projectors_agree_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 164
    lineEnd := 166
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def connected_interior_trivial_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.connected_interior_trivial_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def connected_full_trivial_iff_provenance : ProvenanceRecord :=
  { connected_interior_trivial_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.connected_full_trivial_iff" }

def connected_graph_trace_eq_iff_provenance : ProvenanceRecord :=
  { connected_interior_trivial_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_144.connected_graph_trace_eq_iff" }

end LeanHEP.Topics.StrongCP.Extensions.T001_144
