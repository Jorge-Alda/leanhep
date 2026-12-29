import LeanHEP.Topics.StrongCP.Extensions.T001_188

/-!
# Adversarial Audit Witness for `T001-188` (`R001-188`)

Independent witness file for the blind adversarial review `R001-188` of
`LeanHEP.Topics.StrongCP.Extensions.T001_188`.

We verify concrete, non-vacuous witnesses and boundary probes across all
sections of `T001_188`:
1. Interchange criteria (`nonneg_escaping_bump_fails_interchange`,
   `complex_geometric_majorant_witness`): an escaping unit bump on `ℤ`
   (`a n k = if k = (n : ℤ) then 1 else 0`) fails sum-limit interchange and
   hence fails `SmallSectorTails atTop a` via
   `nonneg_interchange_iff_smallSectorTails`, while a complex phase-modulated
   geometric series (`(1/2)^|k| * exp(I * k / (n + 1))`) satisfies
   `complex_interchange_of_majorant` with a nonzero limiting sum.
2. Dilute-gas cutoff scaling and phase dichotomy
   (`gas_cutoff_and_phase_dichotomy_witness`): along `x(n) = n + 1`,
   `gasWindow (x n) 2 → 0`, `gasWindow 0 2 = 1`, `gasWindow (x n) (n + 1) → 1`,
   while for `q = 1` the `gasAngleTerm` normalized by its phased total diverges
   in norm to `+∞` at `θ = π/2` and tends to `0` at `θ = 0`.
3. Principal plaquette weights (`principal_wilson_weight_witness`): for the
   non-constant Wilson weight `wilsonWeight 1`, `principalWindow (wilsonWeight 1) P 1 → 0`,
   `principalWindow (wilsonWeight 1) P P → 1`,
   `principalAngleTotal (wilsonWeight 1) 2 (1 / 2) ≠ 0`, and along the even
   subsequence `P(n) = 2 * (n + 1)` at `u = 1/2, q = 0` the partition-normalized
   modulus diverges to `+∞` via `principalAngle_sector_diverges` and
   `principalAngleTotal_even_ne`.
4. Shifted Villain weights (`villain_scaling_and_phase_witness`,
   `villain_zero_volume_junk_witness`): at `β = 1`, `villainWindowMass P 1 1 → 0`,
   `villainWindowMass P P 1 → 1`, the critical-scale Gaussian fraction at `r = 1`
   lies strictly in `(0, 1)`, the phased ratio at `θ = π/2, q = 1` diverges in
   norm to `+∞` while at `θ = 0, q = 1` it tends to `0`; at the excluded boundary
   `P = 0`, totalized division by `√0 = 0` (nonzero prefactor
   `(2 * Real.pi) ^ (1 / 2)` over `0`, with `2 * Real.pi ^ 2 / 0 = 0` in the
   exponent) sends every `gVillainPer 0 1 q` to `0`, and totalized `0 / 0 = 0`
   in the normalized ratio then yields `villainWindowMass 0 1 1 = 0`.
5. Free circle rotor spectral vs lifted image sums
   (`rotor_spectral_vs_lifted_witness`, `liftedHeatImage_zero_time_junk_witness`):
   `compactImageMode 1 (1 / 2) 3 2 = (heatMode 1 2 : ℂ)`, compact spectral
   partial sums converge uniformly on `{p | 1 ≤ p.1}` while the duplicated outer
   series diverges at `a = 1`, the lifted sum equals the spectral sum at `a = 1`,
   converges uniformly on `[1, 2]`, tends to `1` as `a → +∞` while individual
   images tend uniformly to `0`, and fails uniform convergence on `[1, ∞)`; at
   the excluded boundary `a = 0`, `liftedHeatImage 0 0 = 0` while
   `heatMode 0 0 = 1`.
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_188

open Filter MeasureTheory Set Topology
open scoped BigOperators
open LeanHEP.Topics.StrongCP.Extensions.T001_188
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_184
open LeanHEP.Topics.StrongCP.Extensions.T001_190

/-- Escaping unit bump `a n k = 1_{k = n}` on `ℤ`. -/
def escapingBump (n : ℕ) (k : ℤ) : ℝ := if k = (n : ℤ) then 1 else 0

/-- Concrete negative-case witness for `nonneg_interchange_iff_smallSectorTails`:
`escapingBump` has nonnegative summable rows converging pointwise to `0`, yet
each row sums to `1`, so `SmallSectorTails atTop escapingBump` fails. -/
theorem nonneg_escaping_bump_fails_interchange :
    (∀ n, Summable (escapingBump n)) ∧
    (∀ n k, 0 ≤ escapingBump n k) ∧
    (∀ k, Tendsto (fun n => escapingBump n k) atTop (𝓝 (0 : ℝ))) ∧
    (∀ n, (∑' k, escapingBump n k) = 1) ∧
    ¬ SmallSectorTails atTop escapingBump := by
  have hsum : ∀ n, Summable (escapingBump n) := fun n =>
    summable_of_ne_finset_zero (s := {(n : ℤ)}) fun k hk => by
      simp [escapingBump, Finset.mem_singleton.not.mp hk]
  have hnn : ∀ n k, 0 ≤ escapingBump n k := fun n k => by
    unfold escapingBump
    split_ifs <;> norm_num
  have hpt : ∀ k : ℤ, Tendsto (fun n : ℕ => escapingBump n k) atTop (𝓝 (0 : ℝ)) := by
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k.toNat] with n hn
    have hne : k ≠ (n : ℤ) := by omega
    simp [escapingBump, hne]
  have htsum : ∀ n, (∑' k, escapingBump n k) = 1 := fun n => by
    simp [escapingBump, tsum_ite_eq]
  refine ⟨hsum, hnn, hpt, htsum, ?_⟩
  intro hsmall
  have hlim := ((nonneg_interchange_iff_smallSectorTails hsum hnn hpt).mpr hsmall).2
  have hlim1 : Tendsto (fun n => ∑' k, escapingBump n k) atTop (𝓝 (1 : ℝ)) := by
    simp_rw [htsum]
    exact tendsto_const_nhds
  have hzero : (∑' _k : ℤ, (0 : ℝ)) = 0 := by simp
  rw [hzero] at hlim
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique hlim1 hlim
  norm_num at heq

/-- Phase-modulated two-sided geometric row `((1/2)^|k|) * exp(I * k / (n + 1))`. -/
def complexGeomRow (n : ℕ) (k : ℤ) : ℂ :=
  (((1 / 2 : ℝ) ^ k.natAbs : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((k : ℂ) / ((n : ℂ) + 1)))

/-- Geometric majorant `(1/2)^|k|` on `ℤ`. -/
def geomMajorant (k : ℤ) : ℝ := (1 / 2 : ℝ) ^ k.natAbs

lemma summable_geomMajorant : Summable geomMajorant := by
  have hnat : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa [geomMajorant] using hnat
  · simpa [geomMajorant, Int.natAbs_neg] using hnat

/-- Concrete positive-case witness for `complex_interchange_of_majorant`:
the oscillating complex rows `complexGeomRow` converge pointwise to
`(geomMajorant · : ℂ)` with summable majorant `geomMajorant`, so their sums
converge to the nonzero limit `∑' k, (geomMajorant k : ℂ)`. -/
theorem complex_geometric_majorant_witness :
    Tendsto (fun n => ∑' k, complexGeomRow n k) atTop
      (𝓝 (∑' k, (geomMajorant k : ℂ))) ∧
    (∑' k, (geomMajorant k : ℂ)) ≠ 0 := by
  have hp : ∀ k : ℤ, Tendsto (fun n : ℕ => complexGeomRow n k) atTop (𝓝 (geomMajorant k : ℂ)) := by
    intro k
    have hdiv : Tendsto (fun n : ℕ => ((k : ℂ) / ((n : ℂ) + 1))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ => (k : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_div_atTop (k : ℝ)
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
      simpa [Function.comp_def] using hcomp
    have him : Tendsto (fun n : ℕ => Complex.I * ((k : ℂ) / ((n : ℂ) + 1))) atTop (𝓝 0) := by
      simpa using hdiv.const_mul Complex.I
    have hexp : Tendsto (fun n : ℕ => Complex.exp (Complex.I * ((k : ℂ) / ((n : ℂ) + 1))))
        atTop (𝓝 1) := by
      simpa [Function.comp_def, Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp him
    simpa [complexGeomRow, geomMajorant, mul_one] using
      hexp.const_mul (((1 / 2 : ℝ) ^ k.natAbs : ℝ) : ℂ)
  have hdom : ∀ᶠ n in atTop, ∀ k : ℤ, ‖complexGeomRow n k‖ ≤ geomMajorant k := by
    refine .of_forall fun n k => ?_
    unfold complexGeomRow geomMajorant
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hphase : ‖Complex.exp (Complex.I * ((k : ℂ) / ((n : ℂ) + 1)))‖ = 1 := by
      have hr : Complex.I * ((k : ℂ) / ((n : ℂ) + 1)) =
          (((k : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hr, Complex.norm_exp_ofReal_mul_I]
    rw [hphase, mul_one]
  have hint := complex_interchange_of_majorant summable_geomMajorant hp hdom
  refine ⟨hint.2.2, ?_⟩
  rw [← Complex.ofReal_tsum, Complex.ofReal_ne_zero]
  have hpos : 0 < ∑' k, geomMajorant k :=
    lt_of_lt_of_le (by norm_num [geomMajorant] : (0 : ℝ) < geomMajorant 0)
      (summable_geomMajorant.le_tsum 0 fun k _ => by unfold geomMajorant; positivity)
  exact hpos.ne'

/-- Concrete witness for the dilute-gas cutoff scaling (`gasWindow_fixed`,
`gasWindow_zero_intensity`, `gasWindow_fast`) and phase dichotomy
(`gasAngle_total_normalized_norm_atTop` at `θ = π/2`,
`gasAngle_total_normalized_zero` at `θ = 0`). -/
theorem gas_cutoff_and_phase_dichotomy_witness :
    Tendsto (fun n : ℕ => gasWindow ((n : ℝ) + 1) 2) atTop (𝓝 0) ∧
    gasWindow 0 2 = 1 ∧
    Tendsto (fun n : ℕ => gasWindow ((n : ℝ) + 1) (n + 1)) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => ‖gasAngleTerm x (Real.pi / 2) 1 / ∑' k, gasAngleTerm x (Real.pi / 2) k‖)
      atTop atTop ∧
    Tendsto (fun x : ℝ => gasAngleTerm x 0 1 / ∑' k, gasAngleTerm x 0 k) atTop (𝓝 0) := by
  have hx : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hxTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hfast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop atTop := by
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hxTop
    refine hsqrt.congr fun n => ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := hx n
    rw [Nat.cast_add, Nat.cast_one, eq_div_iff (Real.sqrt_pos.mpr hpos).ne',
      Real.mul_self_sqrt hpos.le]
  have hcos_lt : Real.cos (Real.pi / 2) < 1 := by
    rw [Real.cos_pi_div_two]
    norm_num
  exact ⟨gasWindow_fixed hx hxTop 2,
    gasWindow_zero_intensity 2,
    gasWindow_fast hx hxTop (fun n => n + 1) hfast,
    gasAngle_total_normalized_norm_atTop hcos_lt 1,
    gasAngle_total_normalized_zero Real.cos_zero 1⟩

/-- Concrete witness for the principal-plaquette family using the non-constant
Wilson weight `wilsonWeight 1`: fixed cutoff tends to `0`, linear cutoff
`N(P) = P` tends to `1`, even-volume phased sum at `P = 2, u = 1/2` is nonzero,
and along even volumes `P(n) = 2 * (n + 1)` the partition-normalized `q = 0`
modulus diverges to `+∞`. -/
theorem principal_wilson_weight_witness :
    let W := wilsonWeight 1
    Tendsto (fun P => principalWindow W P 1) atTop (𝓝 0) ∧
    Tendsto (fun P => principalWindow W P P) atTop (𝓝 1) ∧
    principalAngleTotal W 2 (1 / 2) ≠ 0 ∧
    Tendsto (fun n : ℕ =>
      ‖chargePhase (1 / 2) 0 * (principalMass W (2 * (n + 1)) 0 : ℂ) /
        principalAngleTotal W (2 * (n + 1)) (1 / 2)‖) atTop atTop := by
  intro W
  have hrad : Tendsto (fun P : ℕ => principalRadius W P P) atTop atTop := by
    have hcoef : 0 < 2 * Real.pi / sigmaW W := div_pos (by positivity) (sigmaW_pos W)
    have htop : Tendsto (fun P : ℕ => (2 * Real.pi / sigmaW W) * Real.sqrt (P : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hcoef
    refine htop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with P hP
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
    have hsq : Real.sqrt (P : ℝ) * Real.sqrt (P : ℝ) = (P : ℝ) := Real.mul_self_sqrt hPpos.le
    unfold principalRadius principalScale
    have hsig : sigmaW W ≠ 0 := (sigmaW_pos W).ne'
    have hrt : Real.sqrt (P : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
    field_simp [hsig, hrt]
    linarith [mul_comm (2 * Real.pi) (P : ℝ), hsq]
  have hu : ∀ k : ℤ, (1 / 2 : ℝ) ≠ (k : ℝ) := by
    intro k hk
    have h2 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
    have h2z : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega
  have heven_top : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have heven_ne : ∀ᶠ n in atTop, principalAngleTotal W (2 * (n + 1)) (1 / 2) ≠ 0 :=
    .of_forall fun n => principalAngleTotal_even_ne W (Nat.succ_pos n) (1 / 2)
  exact ⟨principalWindow_fixed W 1,
    principalWindow_fast W id hrad,
    principalAngleTotal_even_ne W le_rfl (1 / 2),
    principalAngle_sector_diverges W (1 / 2) hu 0 heven_top heven_ne⟩

/-- Concrete witness for the shifted Villain model at `β = 1`: fixed cutoff
tends to `0`, linear cutoff `N(P) = P` tends to `1`, the critical-scale Gaussian
fraction at `r = 1` lies strictly in `(0, 1)`, the phased ratio at `θ = π/2, q = 1`
diverges in norm to `+∞`, and at `θ = 0, q = 1` it tends to `0`. -/
theorem villain_scaling_and_phase_witness :
    Tendsto (fun P : ℕ => villainWindowMass P 1 1) atTop (𝓝 0) ∧
    Tendsto (fun P : ℕ => villainWindowMass P P 1) atTop (𝓝 1) ∧
    (0 < villainGaussIntegral (2 * Real.pi ^ 2) 1 / Real.sqrt (Real.pi / (2 * Real.pi ^ 2)) ∧
      villainGaussIntegral (2 * Real.pi ^ 2) 1 / Real.sqrt (Real.pi / (2 * Real.pi ^ 2)) < 1) ∧
    Tendsto (fun P : ℕ => ‖ZVillainSector P 1 (Real.pi / 2) 1 /
      (ZVillainPer P 1 (Real.pi / 2) : ℂ)‖) atTop atTop ∧
    Tendsto (fun P : ℕ => ZVillainSector P 1 0 1 / (ZVillainPer P 1 0 : ℂ)) atTop (𝓝 0) := by
  have hfast : Tendsto (fun P : ℕ => (P : ℝ) / Real.sqrt (P : ℝ)) atTop atTop := by
    refine (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with P hP
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
    dsimp only [Function.comp_def]
    rw [eq_div_iff (Real.sqrt_pos.mpr hPpos).ne', Real.mul_self_sqrt hPpos.le]
  have hθ : ∀ k : ℤ, (Real.pi / 2) / (2 * Real.pi) ≠ (k : ℝ) := by
    intro k hk
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hq : (1 / 4 : ℝ) = (k : ℝ) := by
      have : (Real.pi / 2) / (2 * Real.pi) = 1 / 4 := by field_simp [hpi]; ring
      linarith
    have h4 : (1 : ℝ) = 4 * (k : ℝ) := by linarith
    have h4z : (1 : ℤ) = 4 * k := by exact_mod_cast h4
    omega
  have htriv : Tendsto (fun P : ℕ => ZVillainSector P 1 0 1 / (ZVillainPer P 1 0 : ℂ)) atTop (𝓝 0) := by
    simpa using villain_trivial_phased_limit zero_lt_one 0 1
  exact ⟨villain_window_fixed zero_lt_one 1,
    villain_window_fast zero_lt_one id hfast,
    villain_gaussian_fraction_bounds (by positivity) zero_lt_one,
    villain_phased_total_diverges zero_lt_one hθ 1,
    htriv⟩

/-- Boundary junk-value witness for `villainWindowMass`: at the excluded volume
`P = 0`, Lean's totalized division by `Real.sqrt 0 = 0` (nonzero prefactor
`(2 * Real.pi) ^ (1 / 2) / 0 = 0`, with `2 * Real.pi ^ 2 / 0 = 0` in the
exponent) sends every `gVillainPer 0 1 q` to `0`, and totalized `0 / 0 = 0` in
the normalized ratio then yields `villainWindowMass 0 1 1 = 0`. -/
theorem villain_zero_volume_junk_witness :
    villainWindowMass 0 1 1 = 0 := by
  simp [villainWindowMass, gVillainPer]

/-- Concrete witness for the free circle rotor spectral and lifted image sums at
`a₀ = 1, x = 1/2, l = 1, u = 2, A = 1`. -/
theorem rotor_spectral_vs_lifted_witness :
    compactImageMode 1 (1 / 2) 3 2 = (heatMode 1 2 : ℂ) ∧
    TendstoUniformlyOn
      (fun S : Finset ℤ => fun p : ℝ × ℤ => ∑ n ∈ S, compactImageMode p.1 (1 / 2) p.2 n)
      (fun p => ∑' n, compactImageMode p.1 (1 / 2) p.2 n) atTop {p | (1 : ℝ) ≤ p.1} ∧
    ¬ Summable (fun q : ℤ => ∑' n : ℤ, compactImageMode 1 (1 / 2) q n) ∧
    (∑' q, liftedHeatImage 1 q) = ∑' n, heatMode 1 n ∧
    TendstoUniformlyOn
      (fun S : Finset ℤ => fun a => ∑ q ∈ S, liftedHeatImage a q)
      (fun a => ∑' q, liftedHeatImage a q) atTop (Set.Icc (1 : ℝ) 2) ∧
    Tendsto (fun a : ℝ => ∑' q, liftedHeatImage a q) atTop (𝓝 1) ∧
    TendstoUniformly (fun a : ℝ => fun q : ℤ => liftedHeatImage a q) (fun _ => 0) atTop ∧
    ¬ TendstoUniformlyOn
      (fun S : Finset ℤ => fun a => ∑ q ∈ S, liftedHeatImage a q)
      (fun a => ∑' q, liftedHeatImage a q) atTop (Set.Ici (1 : ℝ)) :=
  ⟨compactImageMode_eq 1 (1 / 2) 3 2,
    compactImage_spectral_uniform zero_lt_one (1 / 2),
    compactImage_outer_not_summable zero_lt_one (1 / 2),
    liftedHeatImage_sum_eq_spectral zero_lt_one,
    liftedHeatImage_uniform_on_compact zero_lt_one (by norm_num),
    tendsto_liftedHeatImage_sum,
    liftedHeatImage_zero_uniform,
    liftedHeatImage_not_uniform_on_time_tail 1⟩

/-- Boundary junk-value witness for `liftedHeatImage`: at the excluded time
`a = 0`, Lean's `1 / Real.sqrt 0 = 0` yields `liftedHeatImage 0 0 = 0`, while
`heatMode 0 0 = 1`. -/
theorem liftedHeatImage_zero_time_junk_witness :
    liftedHeatImage 0 0 = 0 ∧ heatMode 0 0 = 1 := by
  simp [liftedHeatImage, heatMode]

end LeanHEP.Topics.StrongCP.Audits.R001_188
