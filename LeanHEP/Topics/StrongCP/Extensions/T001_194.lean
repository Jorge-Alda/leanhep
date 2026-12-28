import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_102

/-!
# Signed sector weights and the two-point function

We use the one-flavour dilute-gas weights of Ai:2024cnp, arXiv:2404.16026v2.
The two phases χ and φ obey χ + φ = α + θ. For positive activity κ and volume Ω,
the argument of the Bessel functions is x = 2κΩ. We evaluate each complex matrix
element of the correlator with the two one-event coefficients of
`reply_to_recents.tex` L197–199 and the signed weights at L226–244.
We take m > 0 when interpreting κ/m as a physical coefficient.

For either neighbouring sector at χ = 0 the ratio tends to −1, in disagreement with
L248. At fixed charge the two one-event terms consequently enter with plus signs.
The regular volume-first result has the sign at `cpconservation.tex` L551–552.
At cutoffs where the leading finite sum vanishes one must retain the first
correction before forming the quotient. A nontrivial phase of odd order admits
infinitely many such cutoffs. The outer limit then exists for a matrix element
exactly when its two phased coefficients coincide.

The ordinary sector sum and the sum with the extra alternating factor at L279
have opposite exponents. We evaluate both the consistently normalized two-point
function and the quotient obtained by inserting the extra factor in its
denominator alone. For the latter the sign of cos(χ+φ) and the possible
cancellation of the numerator control the large-volume limit. Finally, for
m approaching zero from above, κ(m)/m tends to c exactly when κ(m)=cm+o(m).
This tests the inverse-mass dependence printed at L305 within the gas.
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_194

open Filter Topology
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.Extensions.T001_97 (besselIC besselIC_ofReal besselIC_ratio_tendsto_one)
open LeanHEP.Topics.StrongCP.Extensions.T001_102 (hasSum_genFun)

def phase (a : ℝ) : ℂ := Complex.exp (Complex.I * (a : ℂ))

theorem phase_ne_zero (a : ℝ) : phase a ≠ 0 := Complex.exp_ne_zero _

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp [phase, mul_add, Complex.exp_add]

theorem signed_phase_pow (χ φ : ℝ) (d : ℤ) :
    (-phase (χ+φ))^d = (-phase χ)^d * phase φ^d := by
  rw [phase_add, ← neg_mul, mul_zpow]

theorem phase_neg (a : ℝ) : phase (-a) = (phase a)⁻¹ := by
  simp [phase, Complex.exp_neg]

/-- Sector weight at Bessel argument x, with the phase χ inside the weight. -/
def sectorWeight (χ : ℝ) (d : ℤ) (x : ℝ) : ℂ :=
  (-phase χ)^d * (besselI d x : ℂ)

theorem sectorWeight_printed (χ : ℝ) (d : ℤ) (x : ℝ) :
    sectorWeight χ d x = (-1 : ℂ)^d * Complex.exp (Complex.I*d*χ) * (besselI d x : ℂ) := by
  unfold sectorWeight phase
  rw [neg_eq_neg_one_mul, mul_zpow, ← Complex.exp_intCast_mul]
  congr 3
  ring

theorem sectorWeight_ne_zero (χ : ℝ) (d : ℤ) {x : ℝ} (hx : 0 < x) :
    sectorWeight χ d x ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr (phase_ne_zero χ)))
    (Complex.ofReal_ne_zero.mpr (T001_92.besselI_pos d hx).ne')

/-- The shift may be any integer. In particular at χ = 0 either adjacent sector has ratio −1 in the large-x limit. -/
theorem sectorWeight_ratio (χ : ℝ) (d s : ℤ) :
    Tendsto (fun x => sectorWeight χ (d+s) x / sectorWeight χ d x) atTop (𝓝 ((-phase χ)^s)) := by
  have H := (besselIC_ratio_tendsto_one (φ := 0) (by simpa using Real.pi_div_two_pos) d s).2
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, besselIC_ofReal] at H
  have nz := zpow_ne_zero d (neg_ne_zero.mpr (phase_ne_zero χ))
  simpa only [mul_one] using ((H.const_mul ((-phase χ)^s)).congr (fun x => by
    dsimp [sectorWeight]
    rw [zpow_add₀ (neg_ne_zero.mpr (phase_ne_zero χ))]
    field_simp [nz]))

theorem both_neighbors_at_zero (d : ℤ) :
    Tendsto (fun x => sectorWeight 0 (d+1) x / sectorWeight 0 d x) atTop (𝓝 (-1)) ∧
    Tendsto (fun x => sectorWeight 0 (d-1) x / sectorWeight 0 d x) atTop (𝓝 (-1)) := by
  constructor
  · simpa [phase] using sectorWeight_ratio 0 d 1
  · simpa [phase, sub_eq_add_neg] using sectorWeight_ratio 0 d (-1)

/-- The ordinary and extra-alternating prescriptions give opposite exponents. The sums
coincide when x cos(χ+φ) = 0. -/
theorem sector_sums (χ φ x : ℝ) :
    HasSum (fun d : ℤ => phase φ ^ d * sectorWeight χ d x)
      (Complex.exp (-(x * (Real.cos (χ+φ) : ℂ)))) ∧
    HasSum (fun d : ℤ => (-1 : ℂ)^d * phase φ ^ d * sectorWeight χ d x)
      (Complex.exp (x * (Real.cos (χ+φ) : ℂ))) := by
  let e := phase (χ+φ)
  have he : e ≠ 0 := phase_ne_zero _
  have cs : e + e⁻¹ = 2 * (Real.cos (χ+φ) : ℂ) := by
    simp only [e, phase, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    rw [mul_comm Complex.I]; ring
  have gen (q : ℂ) (hq : q ≠ 0) :
      HasSum (fun d : ℤ => q^d * (besselI d x : ℂ)) (Complex.exp (((x:ℂ)/2)*(q+q⁻¹))) := by
    simpa [show 2*((x:ℂ)/2) = x by ring, besselIC_ofReal] using
      (hasSum_genFun ((x:ℂ)/2) hq)
  constructor
  · have H := gen (-e) (neg_ne_zero.mpr he)
    rw [inv_neg, ← neg_add, cs, show (x:ℂ)/2 * -(2*(Real.cos (χ+φ):ℂ)) = -(x*(Real.cos (χ+φ):ℂ)) by ring] at H
    exact H.congr_fun fun d => by
      simp only [e, signed_phase_pow, sectorWeight]; ring
  · have H := gen e he
    rw [cs, show (x:ℂ)/2 * (2*(Real.cos (χ+φ):ℂ)) = x*(Real.cos (χ+φ):ℂ) by ring] at H
    exact H.congr_fun fun d => by
      have h : e = ((-1 : ℂ)*phase φ)*(-phase χ) := by dsimp [e]; rw [phase_add]; ring
      rw [h]; simp only [mul_zpow, sectorWeight]; ring

/-- The two one-event coefficients p and q and the free coefficient b may be any complex matrix elements. -/
def sectorPoint (χ φ : ℝ) (b p q : ℂ) (d : ℤ) (x : ℝ) : ℂ :=
  phase φ ^ d * (-p * sectorWeight χ (d+1) x - q * sectorWeight χ (d-1) x + b * sectorWeight χ d x)

theorem sectorPoint_expansion (χ φ : ℝ) (b p q : ℂ) (d : ℤ) (x : ℝ) :
    sectorPoint χ φ b p q d x = (-phase (χ+φ))^d *
      (b * besselI d x + (p*phase χ) * besselI (d+1) x + (q / phase χ) * besselI (d-1) x) := by
  have ne := phase_ne_zero χ
  simp only [sectorPoint, sectorWeight, signed_phase_pow,
    zpow_add₀ (neg_ne_zero.mpr ne), zpow_sub₀ (neg_ne_zero.mpr ne), zpow_one, inv_neg, div_eq_mul_inv]
  ring

theorem fixed_point_limit (χ φ : ℝ) (b p q : ℂ) (d : ℤ) :
    Tendsto (fun x => sectorPoint χ φ b p q d x / (phase φ ^ d * sectorWeight χ d x)) atTop
      (𝓝 (b + p * phase χ + q / phase χ)) := by
  have H := (((sectorWeight_ratio χ d 1).const_mul (-p)).sub ((sectorWeight_ratio χ d (-1)).const_mul q)).add
    (tendsto_const_nhds (x := b) (f := (atTop : Filter ℝ)))
  convert H.congr' ?_ using 1
  · simp [div_eq_mul_inv]; ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp [sectorPoint, sub_eq_add_neg]
    field_simp [sectorWeight_ne_zero χ d hx, zpow_ne_zero d (phase_ne_zero φ)]
    ring

/-- A finite one-sided mass limit c is equivalent to κ(m) = c m + o(m). -/
theorem mass_ratio_limit_iff (κ : ℝ → ℝ) (c : ℝ) :
    Tendsto (fun m => κ m / m) (𝓝[>] (0:ℝ)) (𝓝 c) ↔
      (fun m => κ m - c*m) =o[𝓝[>] (0:ℝ)] (fun m => m) := by
  have hp : ∀ᶠ m : ℝ in 𝓝[>] 0, 0 < m := self_mem_nhdsWithin
  rw [Asymptotics.isLittleO_iff_tendsto' (by filter_upwards [hp] with m hm using fun h => False.elim (hm.ne' h))]
  have e : (fun m : ℝ => (κ m - c*m)/m) =ᶠ[𝓝[>] 0] fun m => κ m/m - c := by
    filter_upwards [hp] with m hm
    field_simp [hm.ne']
  rw [tendsto_congr' e]
  constructor
  · intro h
    simpa using h.sub_const c
  · intro h
    simpa using h.add_const c

/-- Positive inverse-mass activity makes the density κ(m)/m diverge as m decreases to zero. -/
theorem inverse_mass_ratio_diverges {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℝ => (c/m)/m) (𝓝[>] 0) atTop := by
  have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).atTop_mul_atTop₀ tendsto_inv_nhdsGT_zero
  simpa [div_eq_mul_inv, mul_assoc] using h.const_mul_atTop hc

end LeanHEP.Topics.StrongCP.Extensions.T001_194
end

namespace LeanHEP.Topics.StrongCP.Extensions.T001_194

open Filter Topology
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_97
open LeanHEP.Topics.StrongCP.Extensions.T001_102

noncomputable section

/-- Symmetric finite partition sum with phase weight `w^d`. -/
def cutoffDen (N : ℕ) (w : ℂ) (x : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w ^ d * (besselI d x : ℂ)

/-- Finite numerator including both neighboring sectors. -/
def cutoffNum (N : ℕ) (w b h j : ℂ) (x : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w ^ d *
    (b * (besselI d x : ℂ) + h * (besselI (d+1) x : ℂ) + j * (besselI (d-1) x : ℂ))

/-- The finite normalized sum, with Lean's totalized division. -/
def cutoffRatio (N : ℕ) (w b h j : ℂ) (x : ℝ) : ℂ := cutoffNum N w b h j x / cutoffDen N w x

theorem cutoffRatio_of_den_zero {N : ℕ} {w : ℂ} {x : ℝ} (hd : cutoffDen N w x = 0)
    (b h j : ℂ) : cutoffRatio N w b h j x = 0 := by simp [cutoffRatio, hd]

/-- At a zero of the finite Dirichlet sum the first correction contributes to the limit. -/
def cutoffValue (N : ℕ) (w b h j : ℂ) : ℂ :=
  if dirichletSum N w = 0 then b + h + j - 2 * (h - j) * (w - 1) / (w + 1)
  else b + h + j

theorem cutoffDen_eq_shiftSum (N : ℕ) (w : ℂ) (x : ℝ) :
    cutoffDen N w x = shiftSum N w 0 (x : ℂ) := by
  simp [cutoffDen, shiftSum, besselIC_ofReal]

theorem cutoffNum_eq_shiftSum (N : ℕ) (w b h j : ℂ) (x : ℝ) :
    cutoffNum N w b h j x = b * shiftSum N w 0 x +
      h * shiftSum N w 1 x + j * shiftSum N w (-1) x := by
  unfold cutoffNum shiftSum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [add_zero, besselIC_ofReal, sub_eq_add_neg]; ring

/-- For every cutoff the finite partition sum is eventually nonzero, including when
its leading Dirichlet coefficient vanishes. -/
theorem cutoffDen_eventually_ne (N : ℕ) {w : ℂ} (hw : w ≠ 0) :
    ∀ᶠ x in atTop, cutoffDen N w x ≠ 0 := by
  have hφ : |(0 : ℝ)| < Real.pi / 2 := by rw [abs_zero]; positivity
  simpa [cutoffDen_eq_shiftSum, ray] using (shiftSum_ratio_tendsto hφ N hw 0).1

/-- Volume limit of the actual finite ratio for each cutoff, including Dirichlet zeros. -/
theorem cutoffRatio_tendsto (N : ℕ) {w : ℂ} (hw : w ≠ 0) (b h j : ℂ) :
    Tendsto (cutoffRatio N w b h j) atTop (𝓝 (cutoffValue N w b h j)) := by
  have hφ : |(0 : ℝ)| < Real.pi / 2 := by rw [abs_zero]; positivity
  have hp := (shiftSum_ratio_tendsto hφ N hw 1).2
  have hm := (shiftSum_ratio_tendsto hφ N hw (-1)).2
  simp only [ray, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Int.cast_one, Int.cast_neg] at hp hm
  have hl := (((hp.const_mul h).const_add b).add (hm.const_mul j))
  have he : (fun x : ℝ => b + h * (shiftSum N w 1 x / shiftSum N w 0 x) +
      j * (shiftSum N w (-1) x / shiftSum N w 0 x)) =ᶠ[atTop] cutoffRatio N w b h j := by
    filter_upwards [cutoffDen_eventually_ne N hw] with x hx
    rw [cutoffDen_eq_shiftSum] at hx
    change _ = cutoffNum N w b h j x / cutoffDen N w x
    rw [cutoffNum_eq_shiftSum, cutoffDen_eq_shiftSum]
    field_simp [hx]
  have hlim := hl.congr' he
  convert hlim using 2
  unfold cutoffValue
  split_ifs with hz
  · rw [add_comm 1 w]
    ring
  · ring

/-- Exact cutoff classification in terms of the multiplicative order. It also covers
infinite order (represented by `orderOf w = 0`). -/
theorem cutoff_exceptional_iff (N : ℕ) {w : ℂ} (hw : w ≠ 0) :
    dirichletSum N w = 0 ↔ orderOf w ∣ 2*N+1 ∧ w ≠ 1 := by
  rw [dirichletSum_eq_zero_iff N hw, orderOf_dvd_iff_pow_eq_one]

/-- For a nontrivial root of odd order `2r+1`, precisely the cutoffs
`N ≡ r mod (2r+1)` are exceptional. -/
theorem cutoff_exceptional_iff_residue (N r : ℕ) {w : ℂ} (hw : w ≠ 0) (hn : w ≠ 1)
    (ho : orderOf w = 2*r+1) :
    dirichletSum N w = 0 ↔ N % (2*r+1) = r := by
  rw [cutoff_exceptional_iff N hw, ho, and_iff_left hn]
  constructor
  · rintro ⟨k, hk⟩
    have hkodd : k % 2 = 1 := by
      have hh := congrArg (fun n : ℕ => n % 2) hk
      simpa [Nat.mul_mod, Nat.add_mod] using hh.symm
    obtain ⟨l, hl⟩ : ∃ l, k = 2*l+1 := ⟨k/2, by omega⟩
    rw [hl] at hk
    have he : N = r + l*(2*r+1) := by nlinarith
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · intro hm
    refine ⟨2*(N/(2*r+1))+1, ?_⟩
    have he := Nat.mod_add_div N (2*r+1)
    rw [hm] at he
    nlinarith

/-- The outer cutoff limit, with all scalar coefficient degeneracies included. -/
theorem cutoffValue_tendsto_iff {w : ℂ} (hw : w ≠ 0) (b h j L : ℂ) :
    Tendsto (fun N => cutoffValue N w b h j) atTop (𝓝 L) ↔
      L = b + h + j ∧ (h = j ∨ ∀ N, dirichletSum N w ≠ 0) := by
  by_cases hN : ∀ N, dirichletSum N w ≠ 0
  · have hc : (fun N => cutoffValue N w b h j) = fun _ : ℕ => b + h + j := by
      funext N; simp [cutoffValue, hN]
    rw [hc]
    constructor
    · intro hL
      exact ⟨tendsto_nhds_unique hL tendsto_const_nhds, Or.inr hN⟩
    · rintro ⟨rfl, -⟩; exact tendsto_const_nhds
  · obtain ⟨N, hz⟩ : ∃ N, dirichletSum N w = 0 := by simpa using hN
    have ha : Tendsto (fun k : ℕ => N + k * (2 * N + 1)) atTop atTop :=
      tendsto_atTop_mono (fun k => by simp only [id]; nlinarith [Nat.zero_le (k*N)]) tendsto_id
    constructor
    · intro hL
      have e1 : L = b + h + j - 2 * (h-j) * (w-1) / (w+1) := by
        refine tendsto_nhds_unique (hL.comp ha) (tendsto_const_nhds.congr fun k => ?_)
        simp [cutoffValue, (exceptional_recur hw hz k).1]
      have e2 : L = b + h + j := by
        refine tendsto_nhds_unique (hL.comp ((tendsto_add_atTop_nat 1).comp ha))
          (tendsto_const_nhds.congr fun k => ?_)
        simp [cutoffValue, (exceptional_recur hw hz k).2]
      refine ⟨e2, Or.inl ?_⟩
      rw [e2] at e1
      have hp := (moments_of_root hw hz).1
      have hn := sub_ne_zero.mpr ((dirichletSum_eq_zero_iff N hw).mp hz).2
      have ez : 2 * (h-j) * (w-1) / (w+1) = 0 := by linear_combination e1
      by_contra he
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr he)) hn) hp ez
    · rintro ⟨rfl, he | hreg⟩
      · subst j
        refine tendsto_const_nhds.congr fun N => ?_
        simp [cutoffValue]
      · exact (hN hreg).elim

/-- A phase has an exceptional cutoff precisely when it is a nontrivial root of odd order. -/
theorem exists_cutoff_exceptional_iff_odd_order {w : ℂ} (hw : w ≠ 0) :
    (∃ N, dirichletSum N w = 0) ↔ w ≠ 1 ∧ Odd (orderOf w) := by
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨hd, hn⟩ := (cutoff_exceptional_iff N hw).mp hN
    exact ⟨hn, Odd.of_dvd_nat (show Odd (2*N+1) from ⟨N, rfl⟩) hd⟩
  · rintro ⟨hn, r, hr⟩
    exact ⟨r, (cutoff_exceptional_iff r hw).mpr ⟨hr ▸ dvd_refl _, hn⟩⟩

/-- Angle classification for the signed weight and arbitrary scalar coefficients. -/
theorem cutoffValue_tendsto_iff_angle (α θ : ℝ) (b h j L : ℂ) :
    Tendsto (fun N => cutoffValue N (twist α θ) b h j) atTop (𝓝 L) ↔
      L = b + h + j ∧ (h = j ∨ ¬∃ (p : ℤ) (r : ℕ),
        Odd p ∧ Odd r ∧ ¬ (r : ℤ) ∣ p ∧ α + θ = Real.pi * p / r) := by
  rw [cutoffValue_tendsto_iff (twist_ne_zero α θ), ← exists_exceptional_iff]
  simp

/-- Equality of the regular volume-first and bilateral sum-first values, including
vanishing or aligned coefficients. -/
theorem cutoff_values_agree_iff {w : ℂ} (hw : w ≠ 0) (b h j : ℂ) :
    b + h + j = b + h / w + j * w ↔ w = 1 ∨ h = j * w := by
  constructor
  · intro he
    field_simp [hw] at he
    have hz : (w-1) * (h-j*w) = 0 := by linear_combination he
    simpa only [mul_eq_zero, sub_eq_zero] using hz
  · rintro (rfl | rfl)
    · simp
    · field_simp [hw]
      ring

end
end LeanHEP.Topics.StrongCP.Extensions.T001_194

namespace LeanHEP.Topics.StrongCP.Extensions.T001_194

open Filter Topology
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.Extensions.T001_97 (dirichletSum)

noncomputable section

/-- Symmetric ratio of the two sums in the reply, with the same signed sector weight
in numerator and denominator. Each coefficient represents one complex matrix element. -/
def sourceRatio (N : ℕ) (χ φ : ℝ) (b p q : ℂ) (x : ℝ) : ℂ :=
  (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sectorPoint χ φ b p q d x) /
  (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), phase φ ^ d * sectorWeight χ d x)

theorem sourceRatio_eq (N : ℕ) (χ φ : ℝ) (b p q : ℂ) (x : ℝ) :
    sourceRatio N χ φ b p q x =
      cutoffRatio N (-phase (χ+φ)) b (p*phase χ) (q / phase χ) x := by
  unfold sourceRatio cutoffRatio cutoffNum cutoffDen
  congr 1
  · exact Finset.sum_congr rfl fun d _ => sectorPoint_expansion χ φ b p q d x
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [signed_phase_pow, sectorWeight]; ring

/-- For κ > 0, sending Ω to infinity sends the Bessel argument 2κΩ to infinity. -/
theorem source_volume_first (N : ℕ) (χ φ : ℝ) (b p q : ℂ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun Ω => sourceRatio N χ φ b p q (2*κ*Ω)) atTop
      (𝓝 (cutoffValue N (-phase (χ+φ)) b (p*phase χ) (q/phase χ))) := by
  simp_rw [sourceRatio_eq]
  exact (cutoffRatio_tendsto N (neg_ne_zero.mpr (phase_ne_zero _)) _ _ _).comp
    ((tendsto_id (α := ℝ)).const_mul_atTop (by positivity : 0 < 2*κ))

/-- The factors L and R include the common kernel and the chosen matrix elements
of the two chiral projectors. These are the two one-event terms from L197–198. -/
def leftEvent (L : ℂ) (κ m α χ : ℝ) : ℂ := (κ/m : ℝ) * L * phase (α-χ)

def rightEvent (R : ℂ) (κ m α χ : ℝ) : ℂ := (κ/m : ℝ) * R * phase (χ-α)

theorem event_coefficients (L R : ℂ) (κ m α χ : ℝ) :
    leftEvent L κ m α χ * phase χ = (κ/m : ℝ) * L * phase α ∧
    rightEvent R κ m α χ / phase χ = (κ/m : ℝ) * R * phase (-α) := by
  have H := phase_ne_zero χ
  simp only [leftEvent, rightEvent, sub_eq_add_neg, phase_add, phase_neg]
  constructor <;> field_simp [H]

/-- At fixed charge the two chiral terms enter with plus signs. The free coefficient
and the two projector coefficients may be evaluated entry by entry. -/
theorem fixed_physical_value (b L R : ℂ) (κ m α χ φ : ℝ) (d : ℤ) :
    Tendsto (fun x => sectorPoint χ φ b (leftEvent L κ m α χ) (rightEvent R κ m α χ) d x /
      (phase φ ^ d * sectorWeight χ d x)) atTop
      (𝓝 (b + (κ/m : ℝ)*L*phase α + (κ/m : ℝ)*R*phase (-α))) := by
  simpa only [(event_coefficients L R κ m α χ).1,(event_coefficients L R κ m α χ).2] using
    fixed_point_limit χ φ b (leftEvent L κ m α χ) (rightEvent R κ m α χ) d

/-- Classifies the volume-first limit of a matrix element for a given left and right
coefficient, including the case in which its exceptional correction cancels. -/
theorem physical_outer_limit_iff (b L R value : ℂ) (κ m α χ φ : ℝ) :
    Tendsto (fun N => cutoffValue N (-phase (χ+φ)) b
      (leftEvent L κ m α χ * phase χ) (rightEvent R κ m α χ / phase χ)) atTop (𝓝 value) ↔
      value = b + (κ/m : ℝ)*L*phase α + (κ/m : ℝ)*R*phase (-α) ∧
      ((κ/m : ℝ)*L*phase α = (κ/m : ℝ)*R*phase (-α) ∨
        ∀ N, dirichletSum N (-phase (χ+φ)) ≠ 0) := by
  rw [cutoffValue_tendsto_iff (neg_ne_zero.mpr (phase_ne_zero _)),
      (event_coefficients L R κ m α χ).1,(event_coefficients L R κ m α χ).2]

theorem sum_first_coefficients (b L R : ℂ) (κ m α θ χ φ : ℝ) (hphase : χ+φ = α+θ) :
    b + (leftEvent L κ m α χ * phase χ) / (-phase (χ+φ)) +
      (rightEvent R κ m α χ / phase χ) * (-phase (χ+φ)) =
        b - (κ/m : ℝ) * L * phase (-θ) - (κ/m : ℝ) * R * phase θ := by
  rw [(event_coefficients L R κ m α χ).1, (event_coefficients L R κ m α χ).2, hphase]
  simp only [phase_add, phase_neg]
  field_simp [phase_ne_zero α, phase_ne_zero θ]
  ring

/-- Relative to the regular volume-first left and right coefficients, summing sectors
first multiplies them by −exp(∓i(α+θ)). -/
theorem relative_factors (α θ : ℝ) :
    phase α * (-phase (-(α+θ))) = -phase (-θ) ∧
    phase (-α) * (-phase (α+θ)) = -phase θ := by
  simp only [phase_neg, phase_add]
  constructor <;> field_simp [phase_ne_zero α, phase_ne_zero θ]

theorem relative_factors_at_zero_or_pi (α θ : ℝ) :
    (α+θ = 0 → -phase (-(α+θ)) = -1 ∧ -phase (α+θ) = -1) ∧
    (α+θ = Real.pi → -phase (-(α+θ)) = 1 ∧ -phase (α+θ) = 1) := by
  have hp : phase Real.pi = -1 := by rw [phase, mul_comm, Complex.exp_pi_mul_I]
  constructor
  · intro h; simp [h, phase]
  · intro h; simp [h, phase_neg, hp]

end
end LeanHEP.Topics.StrongCP.Extensions.T001_194

namespace LeanHEP.Topics.StrongCP.Extensions.T001_194

open Filter Topology
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)

noncomputable section

theorem bilateral_windows :
    Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun a b hab => ?_) fun z => ⟨z.natAbs, ?_⟩
  · exact Finset.Icc_subset_Icc (by omega) (by omega)
  · rw [Finset.mem_Icc]; omega

theorem signed_bilateral_sums (t x : ℝ) :
    HasSum (fun d : ℤ => (-phase t)^d * (besselI d x : ℂ))
      (Complex.exp (-(x * (Real.cos t : ℂ)))) ∧
    HasSum (fun d : ℤ => (phase t)^d * (besselI d x : ℂ))
      (Complex.exp (x * (Real.cos t : ℂ))) := by
  have ep : phase 0 = 1 := by simp [phase]
  have H := sector_sums t 0 x
  simp only [ep, one_zpow, mul_one, one_mul, add_zero, sectorWeight] at H
  refine ⟨H.1, H.2.congr_fun fun d => ?_⟩
  have e : phase t = (-1 : ℂ) * (-phase t) := by ring
  conv_lhs => rw [e, mul_zpow]
  ring

theorem cutoff_sums_of_hasSum (x : ℝ) {w Z : ℂ} (hw : w ≠ 0) (b h j : ℂ)
    (H : HasSum (fun d : ℤ => w^d * (besselI d x : ℂ)) Z) :
    Tendsto (fun N => cutoffDen N w x) atTop (𝓝 Z) ∧
    Tendsto (fun N => cutoffNum N w b h j x) atTop (𝓝 ((b+h/w+j*w)*Z)) := by
  have hshift (s : ℤ) : HasSum (fun d : ℤ => w^d * (besselI (d+s) x : ℂ))
      (w^(-s)*Z) := by
    have Hs := ((Equiv.addRight s).hasSum_iff.2 H).mul_left (w^(-s))
    refine Hs.congr_fun fun d => ?_
    simp only [Function.comp_apply, Equiv.coe_addRight]
    have e : w^d = w^(-s)*w^(d+s) := by rw [← zpow_add₀ hw]; congr 1; ring
    rw [e]; ring
  have hn := (((H.mul_left b).add ((hshift 1).mul_left h)).add ((hshift (-1)).mul_left j))
  simp only [zpow_neg_one, neg_neg, zpow_one] at hn
  rw [show b*Z + h*(w⁻¹*Z) + j*(w*Z) = (b+h/w+j*w)*Z by rw [div_eq_mul_inv]; ring] at hn
  have hn' := hn.congr_fun (g := fun d : ℤ => w^d *
    (b*(besselI d x : ℂ) + h*(besselI (d+1) x : ℂ) + j*(besselI (d-1) x : ℂ)))
    (fun d => by rw [sub_eq_add_neg]; ring)
  exact ⟨H.comp bilateral_windows, hn'.comp bilateral_windows⟩

/-- At fixed argument, removing the symmetric cutoff gives a nonvanishing partition
sum and a normalized insertion independent of the argument. -/
theorem signed_cutoff_sum_first (t x : ℝ) (b h j : ℂ) :
    (∀ᶠ N in atTop, cutoffDen N (-phase t) x ≠ 0) ∧
    Tendsto (fun N => cutoffRatio N (-phase t) b h j x) atTop
      (𝓝 (b+h/(-phase t)+j*(-phase t))) := by
  obtain ⟨hd, hn⟩ := cutoff_sums_of_hasSum x (neg_ne_zero.mpr (phase_ne_zero t)) b h j
    (signed_bilateral_sums t x).1
  refine ⟨hd.eventually_ne (Complex.exp_ne_zero _), ?_⟩
  have lim := hn.div hd (Complex.exp_ne_zero _)
  rw [mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)] at lim
  exact lim.congr fun N => rfl

/-- Limiting value when only the denominator receives an additional alternating sign. -/
def mixedValue (t : ℝ) (b h j : ℂ) (x : ℝ) : ℂ :=
  (b+h/(-phase t)+j*(-phase t)) * (Real.exp ((-2 * Real.cos t)*x) : ℂ)

theorem mixed_cutoff_sum_first (t x : ℝ) (b h j : ℂ) :
    (∀ᶠ N in atTop, cutoffDen N (phase t) x ≠ 0) ∧
    Tendsto (fun N => cutoffNum N (-phase t) b h j x / cutoffDen N (phase t) x) atTop
      (𝓝 (mixedValue t b h j x)) := by
  have hn := (cutoff_sums_of_hasSum x (neg_ne_zero.mpr (phase_ne_zero t)) b h j
    (signed_bilateral_sums t x).1).2
  have hd : Tendsto (fun N => cutoffDen N (phase t) x) atTop
      (𝓝 (Complex.exp (x * (Real.cos t : ℂ)))) :=
    (signed_bilateral_sums t x).2.comp bilateral_windows
  refine ⟨hd.eventually_ne (Complex.exp_ne_zero _), ?_⟩
  have he : Complex.exp (-(x*(Real.cos t:ℂ))) / Complex.exp (x*(Real.cos t:ℂ)) =
      (Real.exp ((-2 * Real.cos t)*x) : ℂ) := by
    rw [← Complex.exp_sub, Complex.ofReal_exp]
    congr 1
    push_cast; ring
  have lim := hn.div hd (Complex.exp_ne_zero _)
  rw [mul_div_assoc, he] at lim
  exact lim.congr fun N => rfl

/-- Vanishing insertion coefficient cancels every exponential factor. -/
theorem mixedValue_of_zero (t : ℝ) (b h j : ℂ) (hA : b+h/(-phase t)+j*(-phase t)=0) (x : ℝ) :
    mixedValue t b h j x = 0 := by rw [mixedValue, hA, zero_mul]

/-- The cancellation phases are the unit phases satisfying a quadratic equation;
this includes linear, constant and identically zero coefficient choices. -/
theorem signed_cancellation_iff (t : ℝ) (b h j : ℂ) :
    b+h/(-phase t)+j*(-phase t) = 0 ↔ j*(phase t)^2 - b*phase t + h = 0 := by
  have hn := neg_ne_zero.mpr (phase_ne_zero t)
  have e : (b+h/(-phase t)+j*(-phase t))*(-phase t) = j*(phase t)^2 - b*phase t + h := by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hn]
    ring
  rw [← e, mul_eq_zero, or_iff_left hn]

theorem mixedValue_tendsto_zero {t : ℝ} (ht : 0 < Real.cos t) (b h j : ℂ) :
    Tendsto (mixedValue t b h j) atTop (𝓝 0) := by
  have hr := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show -2 * Real.cos t < 0 by linarith))
  have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
  have lim := hc.const_mul (b+h/(-phase t)+j*(-phase t))
  rw [Complex.ofReal_zero, mul_zero] at lim
  exact lim.congr fun x => rfl

theorem mixedValue_of_cos_zero {t : ℝ} (ht : Real.cos t = 0) (b h j : ℂ) (x : ℝ) :
    mixedValue t b h j x = b+h/(-phase t)+j*(-phase t) := by simp [mixedValue, ht]

theorem mixedValue_norm_diverges {t : ℝ} (ht : Real.cos t < 0) (b h j : ℂ)
    (hA : b+h/(-phase t)+j*(-phase t) ≠ 0) :
    Tendsto (fun x => ‖mixedValue t b h j x‖) atTop atTop := by
  have hr := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < -2 * Real.cos t by linarith))
  simp only [mixedValue, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (hr.const_mul_atTop (norm_pos_iff.mpr hA)).congr fun x => rfl

end
end LeanHEP.Topics.StrongCP.Extensions.T001_194

namespace LeanHEP.Topics.StrongCP.Extensions.T001_194

open Filter Topology

/-- At fixed Bessel argument the symmetric cutoff converges to the same value for every
volume. In the gas χ + φ = α + θ and the physical interpretation takes m > 0. -/
theorem physical_sum_first (b L R : ℂ) (κ m α θ χ φ x : ℝ) (hp : χ+φ = α+θ) :
    Tendsto (fun N => sourceRatio N χ φ b (leftEvent L κ m α χ) (rightEvent R κ m α χ) x) atTop
      (𝓝 (b - (κ/m : ℝ)*L*phase (-θ) - (κ/m : ℝ)*R*phase θ)) := by
  simp_rw [sourceRatio_eq]
  rw [← sum_first_coefficients b L R κ m α θ χ φ hp]
  exact (signed_cutoff_sum_first _ _ _ _ _).2

def signed_weights_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_194.sectorWeight_printed"
  kind := .equation
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 539, lineEnd := 542, latexLabel := some "Z:Bessel" }
  assumptions := ["Ai:2024cnp#ASSUMP-01"]
  validityLimits := ["Ai:2024cnp#LIMIT-01", "Ai:2024cnp#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def correlator_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_194.physical_outer_limit_iff"
  kind := .equation
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 545, lineEnd := 553, latexLabel := some "correlation:function" }
  assumptions := ["Ai:2024cnp#ASSUMP-01", "Ai:2024cnp#ASSUMP-02"]
  validityLimits := ["Ai:2024cnp#LIMIT-01", "Ai:2024cnp#LIMIT-02", "Ai:2024cnp#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_194
