import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_38
import LeanHEP.Topics.StrongCP.Extensions.T001_121

/-!
# Products of circle characters and phase differences

Ai:2024vfa, arXiv:2403.00747v1, torus.tex L526–531, L546 and L379–386.
We test the multiplicative phase law on a fixed orbit. Products below
are full function groups with pointwise operations. Continuity uses the
product topology. No smoothness or boundary constraints are imposed.

On finite domains, individual restrictions determine a character. On
infinite domains continuous characters still depend on finitely many
sites. If the factor has a nontrivial character, an ultrafilter produces
a discontinuous character invisible at every individual site.

Density of the commutator suffices for triviality of continuous characters
by T001-114. The converse fails even for Hausdorff abelian groups. The
discrete case is unconditional. The general locally compact and compact
reductions explicitly assume LCASeparation, the point-separation part of
Pontryagin duality. See reports/T001-124.md for the external theorem and
a working-copy correction to L530–531.

Signed by @philip-soerensen-physics | GPT-6.3-Astra | ultra
-/

open Filter Topology LeanHEP
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_124

section FiniteCoordinates

open T001_121 Matrix
open scoped Matrix.Norms.L2Operator

variable {X H : Type*} [Group H]

/-- Compose a character of the factor with evaluation at one site. -/
def evalPhase (i : X) (ψ : H →* Circle) : (X → H) →* Circle :=
  ψ.comp (Pi.evalMonoidHom (fun _ : X => H) i)

theorem evalPhase_nontrivial (i : X) {ψ : H →* Circle} (hψ : ψ ≠ 1) :
    evalPhase i ψ ≠ 1 := by
  intro he
  exact hψ (MonoidHom.ext fun h => DFunLike.congr_fun he (fun _ => h))

theorem evalPhase_continuous [TopologicalSpace H] (i : X) {ψ : H →* Circle}
    (hc : Continuous ψ) : Continuous (evalPhase i ψ) :=
  hc.comp (continuous_apply i)

variable [DecidableEq X]

/-- Restrict to functions that equal the identity away from i. -/
def coord (χ : (X → H) →* Circle) (i : X) : H →* Circle :=
  χ.comp (MonoidHom.mulSingle (fun _ : X => H) i)

theorem coord_continuous [TopologicalSpace H] (χ : (X → H) →* Circle)
    (hc : Continuous χ) (i : X) : Continuous (coord χ i) := by
  apply hc.comp
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · subst j
    simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
    exact continuous_id
  · simpa [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj] using
      (continuous_const : Continuous (fun _ : H => (1 : H)))

theorem mask_factor (χ : (X → H) →* Circle) (f : X → H) (s : Finset X) :
    χ (fun i => if i ∈ s then f i else 1) = ∏ i ∈ s, coord χ i (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [← Pi.one_def]
  | @insert i s hi ih =>
    have he : (fun j => if j ∈ insert i s then f j else 1) =
        (Pi.mulSingle i (f i) : X → H) * (fun j => if j ∈ s then f j else 1) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [hi]
      · simp [hj]
    rw [he, map_mul, ih, Finset.prod_insert hi]
    rfl

theorem prod_coord (ψ : X → H →* Circle) {s : Finset X} {i : X} (hi : i ∈ s) (h : H) :
    (∏ j ∈ s, ψ j ((Pi.mulSingle i h : X → H) j)) = ψ i h := by
  rw [Finset.prod_eq_single_of_mem i hi, Pi.mulSingle_eq_same]
  intro j _ hj
  rw [Pi.mulSingle_eq_of_ne hj, map_one]

variable [Fintype X]

theorem finite_factor (χ : (X → H) →* Circle) (f : X → H) :
    χ f = ∏ i, coord χ i (f i) := by
  simpa using mask_factor χ f Finset.univ

theorem finite_recover (χ : (X → H) →* Circle) (ψ : X → H →* Circle)
    (hp : ∀ f, χ f = ∏ i, ψ i (f i)) (i : X) : coord χ i = ψ i := by
  refine MonoidHom.ext fun h => ?_
  exact (hp (Pi.mulSingle i h)).trans (prod_coord ψ (Finset.mem_univ i) h)

/-- Classify a product character by any family of unique single-site parameters. -/
theorem finite_parameters (χ : (X → H) →* Circle) {P : Type*} (ρ : P → H →* Circle)
    (h : ∀ i, ∃! p, coord χ i = ρ p) :
    ∃! p : X → P, ∀ f, χ f = ∏ i, ρ (p i) (f i) := by
  choose p hp using fun i => (h i).exists
  refine ⟨p, fun f => ?_, fun q hq => funext fun i => ?_⟩
  · rw [finite_factor χ f]
    exact Finset.prod_congr rfl fun i _ => DFunLike.congr_fun (hp i) _
  · exact (h i).unique (finite_recover χ (fun j => ρ (q j)) hq i) (hp i)

theorem finite_character (χ : (X → H) →* Circle) :
    ∃! ψ : X → H →* Circle, ∀ f, χ f = ∏ i, ψ i (f i) := by
  refine ⟨coord χ, finite_factor χ, fun ψ hp => ?_⟩
  exact funext fun i => (finite_recover χ ψ hp i).symm

theorem finite_continuous_iff [TopologicalSpace H] (χ : (X → H) →* Circle) :
    Continuous χ ↔ ∀ i, Continuous (coord χ i) := by
  refine ⟨coord_continuous χ, fun h => ?_⟩
  rw [show (χ : (X → H) → Circle) = _ from funext (finite_factor χ)]
  exact continuous_finsetProd _ fun i _ => (h i).comp (continuous_apply i)

/-- Powers of a chosen character have exactly the ambiguity given by its order.
When its order is infinite, the modulus in Lean is zero and this means equality. -/
theorem finite_powers_iff (ψ : H →* Circle) (a b : X → ℤ) :
    (∀ f : X → H, (∏ i, ψ (f i) ^ a i) = ∏ i, ψ (f i) ^ b i) ↔
      ∀ i, a i ≡ b i [ZMOD (orderOf ψ : ℤ)] := by
  constructor
  · intro h i
    apply zpow_eq_zpow_iff_modEq.mp
    refine MonoidHom.ext fun x => ?_
    have he := h (Pi.mulSingle i x)
    simpa only [← MonoidHom.zpow_apply, prod_coord (fun j => ψ ^ a j) (Finset.mem_univ i),
      prod_coord (fun j => ψ ^ b j) (Finset.mem_univ i)] using he
  · intro h f
    apply Finset.prod_congr rfl
    intro i _
    exact DFunLike.congr_fun (zpow_eq_zpow_iff_modEq.mpr (h i) : ψ ^ a i = ψ ^ b i) _

theorem finite_unitary_character {n : ℕ} (hn : 2 ≤ n)
    (χ : (X → unitaryGroup (Fin n) ℂ) →* Circle) :
    ∃! ψ : X → Circle →* Circle, ∀ f, χ f = ∏ i, ψ i (unitaryDet (Fin n) (f i)) := by
  exact finite_parameters χ (fun ψ : Circle →* Circle => ψ.comp (unitaryDet (Fin n)))
    fun i => unitary_character hn (coord χ i)

theorem finite_unitary_continuous_iff {n : ℕ} (hn : 2 ≤ n)
    (χ : (X → unitaryGroup (Fin n) ℂ) →* Circle) :
    Continuous χ ↔ ∃! k : X → ℤ, ∀ f, χ f = ∏ i, unitaryDet (Fin n) (f i) ^ k i := by
  constructor
  · intro hc
    apply finite_parameters χ (fun k : ℤ => unitaryDet (Fin n) ^ k)
    intro i
    obtain ⟨k, hk, hu⟩ := (unitary_character_continuous_iff hn _).mp (coord_continuous χ hc i)
    exact ⟨k, MonoidHom.ext hk, fun l hl => hu l fun A => DFunLike.congr_fun hl A⟩
  · rintro ⟨k, hk, _⟩
    rw [show (χ : _ → _) = _ from funext hk]
    exact continuous_finsetProd _ fun i _ =>
      ((unitaryDet_continuous _).comp (continuous_apply i)).zpow (k i)

theorem finite_s3_character (χ : (X → Equiv.Perm (Fin 3)) →* Circle) :
    ∃! b : X → Bool, ∀ f, χ f = ∏ i, s3SignChoice (b i) (f i) := by
  apply finite_parameters χ s3SignChoice
  intro i
  have hex : ∃ b, coord χ i = s3SignChoice b := by
    rcases s3_character_classification (coord χ i) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨b, hb⟩ := hex
  exact ⟨b, hb, fun c hc => s3SignChoice_injective (hc.symm.trans hb)⟩

omit [DecidableEq X] in
theorem finite_s3_continuous :
    letI : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    ∀ χ : (X → Equiv.Perm (Fin 3)) →* Circle, Continuous χ := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  intro χ
  exact continuous_of_discreteTopology

end FiniteCoordinates

section Assembly

open T001_121 Matrix
open scoped Matrix.Norms.L2Operator

variable {X H : Type*} [Group H]

/-- Every finite product of evaluation characters is a character. -/
def assemble (s : Finset X) (ψ : X → H →* Circle) : (X → H) →* Circle :=
  ∏ i ∈ s, evalPhase i (ψ i)

theorem assemble_apply (s : Finset X) (ψ : X → H →* Circle) (f : X → H) :
    assemble s ψ f = ∏ i ∈ s, ψ i (f i) := by
  rw [assemble, MonoidHom.finsetProd_apply]
  rfl

theorem assemble_continuous [TopologicalSpace H] (s : Finset X) (ψ : X → H →* Circle)
    (hc : ∀ i ∈ s, Continuous (ψ i)) : Continuous (assemble s ψ) := by
  rw [show (assemble s ψ : (X → H) → Circle) = _ from funext (assemble_apply s ψ)]
  exact continuous_finsetProd _ fun i hi => (hc i hi).comp (continuous_apply i)

theorem assemble_bijective [Fintype X] :
    Function.Bijective (assemble (H := H) (Finset.univ : Finset X)) := by
  classical
  constructor
  · intro ψ φ he
    exact (finite_character (assemble Finset.univ ψ)).unique (assemble_apply _ _)
      (by rw [he]; exact assemble_apply _ _)
  · intro χ
    obtain ⟨ψ, hp, _⟩ := finite_character χ
    exact ⟨ψ, MonoidHom.ext fun f => (assemble_apply _ _ f).trans (hp f).symm⟩

theorem evalPhase_injective {ψ : H →* Circle} (hψ : ψ ≠ 1) :
    Function.Injective (fun i : X => evalPhase i ψ) := by
  classical
  intro i j he
  by_contra h
  apply hψ
  refine MonoidHom.ext fun x => ?_
  have e := DFunLike.congr_fun he (Pi.mulSingle i x)
  change ψ ((Pi.mulSingle i x : X → H) i) = ψ ((Pi.mulSingle i x : X → H) j) at e
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm h), map_one] at e
  exact e

theorem unitary_eval_nontrivial {n : ℕ} (hn : 2 ≤ n) (i : X) :
    Continuous (evalPhase i (unitaryDet (Fin n))) ∧ evalPhase i (unitaryDet (Fin n)) ≠ 1 := by
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨evalPhase_continuous _ (unitaryDet_continuous _), evalPhase_nontrivial _ ?_⟩
  intro he
  obtain ⟨A, hA⟩ := unitaryDet_surjective (Fin n) (-1)
  exact Circle.neg_ne_self _ (hA.symm.trans (DFunLike.congr_fun he A))

theorem s3_eval_nontrivial (i : X) : evalPhase i T001_114.s3Phase ≠ 1 := by
  apply evalPhase_nontrivial
  intro he
  have h : s3SignChoice true = s3SignChoice false := he
  exact Bool.noConfusion (s3SignChoice_injective h)

end Assembly

section Products
variable {X H : Type*} [Group H]

/-- A basic neighborhood restricts finitely many coordinates. All powers of a
function trivial there still lie in that neighborhood. -/
theorem finite_dependence [TopologicalSpace H] (χ : (X → H) →* Circle)
    (hc : Continuous χ) :
    ∃ s : Finset X, ∀ f g : X → H, (∀ i ∈ s, f i = g i) → χ f = χ g := by
  have h : χ ⁻¹' Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : X → H) := by
    apply hc.continuousAt.preimage_mem_nhds
    rw [map_one]
    apply (Circle.isOpen_centeredArc _).mem_nhds
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨s,t,ht,hsub⟩ := h
  refine ⟨s, fun f g hfg => ?_⟩
  rw [← div_eq_one, ← map_div]
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro n _
  rw [← map_pow]
  apply hsub
  intro i hi
  simpa only [Pi.pow_apply, Pi.div_apply, hfg i hi, div_self', one_pow, Pi.one_apply]
    using mem_of_mem_nhds (ht i)

def limitChar (p : Ultrafilter X) (ψ : H →* Circle) : (X → H) →* Circle where
  toFun f := (p.map fun i => ψ (f i)).lim
  map_one' := by
    have ht : Tendsto (fun i => ψ ((1 : X → H) i)) p (𝓝 1) := by
      simp only [Pi.one_apply, map_one]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (p.map _).le_nhds_lim ht
  map_mul' f g := by
    have hf : Tendsto (fun i => ψ (f i)) p (𝓝 (p.map fun i => ψ (f i)).lim) :=
      (p.map _).le_nhds_lim
    have hg : Tendsto (fun i => ψ (g i)) p (𝓝 (p.map fun i => ψ (g i)).lim) :=
      (p.map _).le_nhds_lim
    have he : Tendsto (fun i => ψ ((f*g) i)) p (𝓝 (p.map fun i => ψ ((f*g) i)).lim) :=
      (p.map _).le_nhds_lim
    exact tendsto_nhds_unique he (by simpa only [Pi.mul_apply, map_mul] using hf.mul hg)

theorem limitChar_eventually (p : Ultrafilter X) (ψ : H →* Circle) (f : X → H)
    (h : H) (he : ∀ᶠ i in (p : Filter X), f i = h) : limitChar p ψ f = ψ h := by
  have hf : Tendsto (fun i => ψ (f i)) p (𝓝 (limitChar p ψ f)) :=
    (p.map fun i => ψ (f i)).le_nhds_lim
  exact tendsto_nhds_unique hf (tendsto_const_nhds.congr' (he.mono fun i hi => congrArg ψ hi.symm))

variable [DecidableEq X]

theorem continuous_product [TopologicalSpace H] (χ : (X → H) →* Circle) :
    Continuous χ ↔ (∀ i, Continuous (coord χ i)) ∧
      ∃ s : Finset X, ∀ f : X → H, χ f = ∏ i ∈ s, coord χ i (f i) := by
  constructor
  · intro hc
    obtain ⟨s,hs⟩ := finite_dependence χ hc
    refine ⟨coord_continuous χ hc, s, fun f => ?_⟩
    rw [← mask_factor]
    exact hs _ _ (by intro i hi; simp [hi])
  · rintro ⟨hc,s,hs⟩
    rw [show (χ : (X → H) → Circle) = _ from funext hs]
    exact continuous_finsetProd s (fun i _ => (hc i).comp (continuous_apply i))

/-- The family of restrictions need not determine an abstract character. -/
theorem invisible_character [Infinite X] [TopologicalSpace H] {ψ : H →* Circle} (hψ : ψ ≠ 1) :
    ∃ χ : (X → H) →* Circle, χ ≠ 1 ∧ (∀ i, coord χ i = 1) ∧
      (∀ h, χ (fun _ => h) = ψ h) ∧ ¬Continuous χ := by
  let p := Ultrafilter.of (cofinite : Filter X)
  let χ := limitChar p ψ
  have hc (h : H) : χ (fun _ => h) = ψ h :=
    limitChar_eventually p ψ _ h (Eventually.of_forall fun _ => rfl)
  have hn : χ ≠ 1 := fun e => hψ (MonoidHom.ext fun h => (hc h).symm.trans
    (DFunLike.congr_fun e (fun _ => h)))
  have he (i : X) : coord χ i = 1 := by
    apply MonoidHom.ext
    intro h
    change χ (Pi.mulSingle i h) = 1
    have ho : ∀ᶠ j in (cofinite : Filter X), (Pi.mulSingle i h : X → H) j = (1:H) := by
      apply eventually_cofinite.mpr
      exact (Set.finite_singleton i).subset (fun j hj => by
        by_contra hji
        apply hj
        exact Pi.mulSingle_eq_of_ne (M := fun _ : X => H) (show j ≠ i from hji) h)
    exact (limitChar_eventually p ψ _ 1 (ho.filter_mono (Ultrafilter.of_le _))).trans (map_one ψ)
  refine ⟨χ,hn,he,hc,fun h => hn ?_⟩
  obtain ⟨s,hs⟩ := ((continuous_product χ).mp h).2
  exact MonoidHom.ext fun f => by simp [hs, he]

end Products

section Supported

open T001_121 Matrix
open scoped Matrix.Norms.L2Operator

variable {X H : Type*} [Group H] [DecidableEq X]

theorem supported_recover (χ : (X → H) →* Circle) (ψ : X → H →* Circle)
    (s : Finset X) (hp : ∀ f, χ f = ∏ i ∈ s, ψ i (f i)) (i : X) :
    coord χ i = if i ∈ s then ψ i else 1 := by
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    refine MonoidHom.ext fun x => ?_
    exact (hp (Pi.mulSingle i x)).trans (prod_coord ψ hi x)
  · rw [ite_eq_right hi]
    refine MonoidHom.ext fun x => ?_
    change χ (Pi.mulSingle i x) = 1
    rw [hp]
    apply Finset.prod_eq_one
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    rw [Pi.mulSingle_eq_of_ne hji, map_one]

/-- The parameter function is unique, even though its finite support bound need not be. -/
theorem supported_parameters [TopologicalSpace H] (χ : (X → H) →* Circle)
    {P : Type*} (ρ : P → H →* Circle) (z : P) (hz : ρ z = 1)
    (h : ∀ ψ : H →* Circle, Continuous ψ → ∃! p, ψ = ρ p)
    (hc : ∀ p, Continuous (ρ p)) :
    Continuous χ ↔ ∃! p : X → P, ∃ s : Finset X, (∀ i ∉ s, p i = z) ∧
      ∀ f, χ f = ∏ i ∈ s, ρ (p i) (f i) := by
  constructor
  · intro hχ
    obtain ⟨hd, s, hs⟩ := (continuous_product χ).mp hχ
    choose p hp using fun i => (h _ (hd i)).exists
    refine ⟨p, ⟨s, ?_, ?_⟩, ?_⟩
    · intro i hi
      apply (h _ (hd i)).unique (hp i)
      rw [supported_recover χ (coord χ) s hs i, ite_eq_right hi, hz]
    · intro f
      rw [hs]
      exact Finset.prod_congr rfl fun i _ => DFunLike.congr_fun (hp i) _
    · rintro q ⟨t, hq, ht⟩
      funext i
      refine (h _ (hd i)).unique ?_ (hp i)
      rw [supported_recover χ (fun j => ρ (q j)) t ht i]
      by_cases hi : i ∈ t
      · rw [ite_eq_left hi]
      · rw [ite_eq_right hi, hq i hi, hz]
  · rintro ⟨p, ⟨s, _, hp⟩, _⟩
    rw [show (χ : _ → Circle) = _ from funext hp]
    exact continuous_finsetProd _ fun i _ => (hc (p i)).comp (continuous_apply i)

theorem unitary_supported_iff {n : ℕ} (hn : 2 ≤ n)
    (χ : (X → unitaryGroup (Fin n) ℂ) →* Circle) :
    Continuous χ ↔ ∃! k : X → ℤ, ∃ s : Finset X, (∀ i ∉ s, k i = 0) ∧
      ∀ f, χ f = ∏ i ∈ s, unitaryDet (Fin n) (f i) ^ k i := by
  apply supported_parameters χ (fun k : ℤ => unitaryDet (Fin n) ^ k) 0 (by simp)
  · intro ψ hc
    obtain ⟨k, hk, hu⟩ := (unitary_character_continuous_iff hn ψ).mp hc
    exact ⟨k, MonoidHom.ext hk, fun l hl => hu l fun A => DFunLike.congr_fun hl A⟩
  · intro k
    exact (unitaryDet_continuous _).zpow k

theorem s3_supported_iff (χ : (X → Equiv.Perm (Fin 3)) →* Circle) :
    letI : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    (Continuous χ ↔ ∃! b : X → Bool, ∃ s : Finset X, (∀ i ∉ s, b i = false) ∧
      ∀ f, χ f = ∏ i ∈ s, s3SignChoice (b i) (f i)) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  apply supported_parameters χ s3SignChoice false rfl
  · intro ψ _
    have hex : ∃ b, ψ = s3SignChoice b := by
      rcases s3_character_classification ψ with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨b, hb⟩ := hex
    exact ⟨b, hb, fun c hc => s3SignChoice_injective (hc.symm.trans hb)⟩
  · intro b
    exact continuous_of_discreteTopology

end Supported

section AbstractProducts

open T001_121 Matrix
open scoped commutatorElement

variable {X H K : Type*} [Group H] [Group K]

/-- Postcomposition with a homomorphism on the value group. -/
def sitewise (X : Type*) (q : H →* K) : (X → H) →* (X → K) :=
  MonoidHom.pi fun i => q.comp (Pi.evalMonoidHom (fun _ : X => H) i)

/-- A single commutator at each site gives one commutator in the full product,
with no bound on the number of sites. -/
theorem sitewise_factor (q : H →* K) (hs : Function.Surjective q)
    (hk : ∀ a, q a = 1 → ∃ b c : H, a = ⁅b,c⁆) (χ : (X → H) →* Circle) :
    ∃! ψ : (X → K) →* Circle, χ = ψ.comp (sitewise X q) := by
  have hq : Function.Surjective (sitewise X q) := by
    intro g
    choose f hf using fun i => hs (g i)
    exact ⟨f, funext hf⟩
  have hker : (sitewise X q).ker ≤ χ.ker := by
    intro f hf
    have h : ∀ i, q (f i) = 1 := fun i => congrFun (MonoidHom.mem_ker.mp hf) i
    choose b c he using fun i => hk (f i) (h i)
    have he' : f = ⁅b,c⁆ := funext he
    rw [MonoidHom.mem_ker, he']
    exact T001_114.phase_commutator χ b c
  obtain ⟨v, hv⟩ := hq.hasRightInverse
  let ψ := (sitewise X q).liftOfRightInverse v hv ⟨χ, hker⟩
  have he : ψ.comp (sitewise X q) = χ :=
    MonoidHom.liftOfRightInverse_comp _ v hv ⟨χ, hker⟩
  exact ⟨ψ, he.symm, fun φ hφ => (MonoidHom.cancel_right hq).mp (hφ.symm.trans he.symm)⟩

theorem pointwise_unitary_factor {n : ℕ} (hn : 2 ≤ n)
    (χ : (X → unitaryGroup (Fin n) ℂ) →* Circle) :
    ∃! ψ : (X → Circle) →* Circle, χ = ψ.comp (sitewise X (unitaryDet (Fin n))) := by
  let _ : NeZero n := ⟨by omega⟩
  apply sitewise_factor _ (unitaryDet_surjective (Fin n)) _ χ
  intro A hA
  have hd : A.val.det = 1 := congrArg (fun z : Circle => (z : ℂ)) hA
  let S : specialUnitaryGroup (Fin n) ℂ := ⟨A.val, A.property, hd⟩
  obtain ⟨B, C, he⟩ := special_unitary_single_commutator hn S
  refine ⟨specialUnitaryInclusion _ B, specialUnitaryInclusion _ C, ?_⟩
  rw [← map_commutatorElement, ← he]
  rfl

theorem s3_even_commutator :
    ∀ g : Equiv.Perm (Fin 3), Equiv.Perm.sign g = 1 →
      ∃ a b : Equiv.Perm (Fin 3), g = ⁅a,b⁆ := by
  decide

theorem pointwise_s3_factor (χ : (X → Equiv.Perm (Fin 3)) →* Circle) :
    ∃! ψ : (X → ℤˣ) →* Circle, χ = ψ.comp (sitewise X Equiv.Perm.sign) :=
  sitewise_factor _ (Equiv.Perm.sign_surjective (Fin 3)) s3_even_commutator χ

end AbstractProducts

section Converse
open scoped commutatorElement
universe u

/-- The point-separation part of Pontryagin duality, isolated as external input. -/
def LCASeparation : Prop :=
  ∀ (A : Type u) [Group A] [IsMulCommutative A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A],
    ∀ a : A, a ≠ 1 → ∃ χ : A →* Circle, Continuous χ ∧ χ a ≠ 1

variable (G : Type u) [Group G] [TopologicalSpace G]

theorem discrete_iff [DiscreteTopology G] :
    (∀ χ : G →* Circle, Continuous χ → χ = 1) ↔ Dense (commutator G : Set G) := by
  constructor
  · intro h
    rw [(T001_114.abstract_phase_iff_perfect G).mp (fun χ => h χ continuous_of_discreteTopology)]
    exact dense_univ
  · exact fun hd χ hc => T001_114.continuous_phase_of_dense hd χ hc

variable [IsTopologicalGroup G]

theorem closed_derived_abelian : IsMulCommutative (G ⧸ (commutator G).topologicalClosure) := by
  let N := (commutator G).topologicalClosure
  apply isMulCommutative_iff.mpr
  intro a b
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N b
  rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr ((commutator G).le_topologicalClosure
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)))

/-- The ambient group need not be abelian. Separation is used only on the
locally compact Hausdorff abelian quotient by the closed derived subgroup. -/
theorem locallyCompact_iff [LocallyCompactSpace G] (sep : LCASeparation.{u}) :
    (∀ χ : G →* Circle, Continuous χ → χ = 1) ↔ Dense (commutator G : Set G) := by
  constructor
  · intro h g
    let N := (commutator G).topologicalClosure
    let _ : IsClosed (N : Set G) := (commutator G).isClosed_topologicalClosure
    let _ := closed_derived_abelian G
    change g ∈ N
    by_contra hg
    obtain ⟨χ,hc,hn⟩ := sep (G ⧸ N) (g : G ⧸ N) (mt (QuotientGroup.eq_one_iff g).mp hg)
    exact hn (DFunLike.congr_fun (h (χ.comp (QuotientGroup.mk' N))
      (hc.comp QuotientGroup.continuous_mk)) g)
  · exact fun hd χ hc => T001_114.continuous_phase_of_dense hd χ hc

theorem compact_iff [CompactSpace G] (sep : LCASeparation.{u}) :
    (∀ χ : G →* Circle, Continuous χ → χ = 1) ↔ Dense (commutator G : Set G) :=
  locallyCompact_iff G sep

theorem lca_iff [LocallyCompactSpace G] [T2Space G] [IsMulCommutative G]
    (sep : LCASeparation.{u}) :
    (∀ χ : G →* Circle, Continuous χ → χ = 1) ↔ Subsingleton G := by
  constructor
  · intro h
    have H (a : G) : a = 1 := by
      by_contra ha
      obtain ⟨χ,hc,hn⟩ := sep G a ha
      exact hn (DFunLike.congr_fun (h χ hc) a)
    exact ⟨fun a b => (H a).trans (H b).symm⟩
  · intro hs χ _
    exact MonoidHom.ext fun a => by rw [hs.elim a 1]; exact map_one χ

/-- A direct compact test, independent of the separation premise. -/
theorem compact_circle :
    CompactSpace Circle ∧ ¬ Dense (commutator Circle : Set Circle) ∧
    ∃ χ : Circle →* Circle, Continuous χ ∧ χ ≠ 1 := by
  have hn : MonoidHom.id Circle ≠ 1 :=
    fun h => Circle.exp_pi_ne_one (DFunLike.congr_fun h (Circle.exp Real.pi))
  exact ⟨inferInstance,fun h => hn (T001_114.continuous_phase_of_dense h _ continuous_id),
    MonoidHom.id Circle, continuous_id, hn⟩

def realCharacter : Multiplicative ℝ →* Circle where
  toFun x := Circle.exp x.toAdd
  map_one' := Circle.exp_zero
  map_mul' x y := Circle.exp_add x.toAdd y.toAdd

theorem real_lca :
    LocallyCompactSpace (Multiplicative ℝ) ∧
    ¬ Dense (commutator (Multiplicative ℝ) : Set (Multiplicative ℝ)) ∧
    Continuous realCharacter ∧ realCharacter ≠ 1 := by
  have hn : realCharacter ≠ 1 :=
    fun h => Circle.exp_pi_ne_one (DFunLike.congr_fun h (Multiplicative.ofAdd Real.pi))
  have hc : Continuous realCharacter := by
    change Continuous (fun x : ℝ => Circle.exp x)
    fun_prop
  exact ⟨inferInstance,fun h => hn (T001_114.continuous_phase_of_dense h _ hc),hc,hn⟩

end Converse

section Signs
open MeasureTheory Set

/-- All sign functions, with the disagreement pseudometric on (0,1].
Using outer measure avoids a measurability condition on representatives. -/
def SignField := ℝ → ℤˣ

instance signFieldGroup : CommGroup SignField := inferInstanceAs (CommGroup (ℝ → ℤˣ))

def disagree (f g : SignField) : Set ℝ :=
  {x | 0 < x ∧ x ≤ 1 ∧ (show ℝ → ℤˣ from f) x ≠ (show ℝ → ℤˣ from g) x}

theorem disagree_bound {f g h k l m : SignField}
    (hs : disagree f g ⊆ disagree h k ∪ disagree l m) :
    volume.real (disagree f g) ≤ volume.real (disagree h k) + volume.real (disagree l m) := by
  have hw : disagree h k ∪ disagree l m ⊆ Ioc (0:ℝ) 1 := by
    rintro x (hx|hx) <;> exact ⟨hx.1, hx.2.1⟩
  apply le_trans _ (measureReal_union_le _ _)
  exact measureReal_mono hs ((measure_mono hw).trans_lt (by simp [Real.volume_Ioc])).ne

instance signFieldMetric : PseudoMetricSpace SignField where
  dist f g := volume.real (disagree f g)
  dist_self f := by simp [disagree]
  dist_comm f g := by simp only [disagree, ne_comm]
  dist_triangle f g h := by
    apply disagree_bound
    rintro x ⟨h₀,h₁,hne⟩
    by_cases hfg : (show ℝ → ℤˣ from f) x = (show ℝ → ℤˣ from g) x
    · exact .inr ⟨h₀, h₁, fun hgh => hne (hfg.trans hgh)⟩
    · exact .inl ⟨h₀, h₁, hfg⟩

instance signFieldTopGroup : IsTopologicalGroup SignField where
  continuous_mul := by
    apply Metric.continuous_iff.mpr
    intro b ε hε
    refine ⟨ε/2, by positivity, ?_⟩
    intro a ha
    rw [Prod.dist_eq, max_lt_iff] at ha
    apply lt_of_le_of_lt (b := dist a.1 b.1 + dist a.2 b.2) _ (by linarith [ha.1, ha.2])
    apply disagree_bound
    rintro x ⟨h₀,h₁,hne⟩
    by_cases h : (show ℝ → ℤˣ from a.1) x = (show ℝ → ℤˣ from b.1) x
    · exact .inr ⟨h₀,h₁,fun h' => hne (congrArg₂ (· * ·) h h')⟩
    · exact .inl ⟨h₀,h₁,h⟩
  continuous_inv := by
    apply Metric.continuous_iff.mpr
    intro b ε hε
    refine ⟨ε, hε, fun a ha => ?_⟩
    have e : disagree a⁻¹ b⁻¹ = disagree a b := by
      ext x
      change (_ ∧ _ ∧ ((show ℝ → ℤˣ from a) x)⁻¹ ≠ ((show ℝ → ℤˣ from b) x)⁻¹) ↔ _
      simp [disagree]
    change volume.real (disagree a⁻¹ b⁻¹) < ε
    rw [e]
    exact ha

def switchOn (f : SignField) (t : ℝ) : SignField :=
  fun x => if 1 ≤ t ∨ (0 < x ∧ x ≤ t) then (show ℝ → ℤˣ from f) x else 1

theorem switchOn_dist (f : SignField) {s t : ℝ} (hst : s ≤ t) :
    dist (switchOn f s) (switchOn f t) ≤ dist s t := by
  have hs : disagree (switchOn f s) (switchOn f t) ⊆ Ioc s t := by
    rintro x ⟨h₀,h₁,hne⟩
    simp only [switchOn, h₀, true_and] at hne
    constructor
    · by_contra! h
      exact hne (by rw [ite_eq_left (.inr h), ite_eq_left (.inr (h.trans hst))])
    · by_contra! h
      have h' := h.trans_le h₁
      exact hne (by simp [h'.not_ge, (hst.trans_lt h').not_ge, h.not_ge, (hst.trans_lt h).not_ge])
  change volume.real (disagree _ _) ≤ dist s t
  apply le_trans (measureReal_mono hs (by simp [Real.volume_Ioc]))
  rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hst), Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)]
  linarith

theorem switchOn_continuous (f : SignField) : Continuous (switchOn f) := by
  apply Metric.continuous_iff.mpr
  intro b ε hε
  refine ⟨ε, hε, fun a ha => lt_of_le_of_lt ?_ ha⟩
  rcases le_total a b with h | h
  · exact switchOn_dist f h
  · rw [dist_comm, dist_comm a b]
    exact switchOn_dist f h

theorem signField_square (f : SignField) : f ^ 2 = 1 := by
  change (show ℝ → ℤˣ from f) ^ 2 = 1
  funext x
  exact Int.units_sq _

theorem signField_trivial (χ : SignField →* Circle) (hc : Continuous χ) : χ = 1 := by
  ext f
  let c : ℝ → ℂ := fun t => χ (switchOn f t)
  have hc' : Continuous c := (continuous_subtypeVal.comp hc).comp (switchOn_continuous f)
  have hf : (range c).Finite := by
    apply (show ({1,-1} : Set ℂ).Finite by simp).subset
    rintro _ ⟨t,rfl⟩
    have hs : c t ^ 2 = 1 := by
      unfold c
      rw [← Circle.coe_pow, ← map_pow, signField_square, map_one, Circle.coe_one]
    exact sq_eq_one_iff.mp hs
  have hs := (isPreconnected_range hc').isDiscrete_iff_subsingleton.mp hf.isDiscrete
  have he := hs (mem_range_self (f := c) 1) (mem_range_self (f := c) 0)
  have h₀ : switchOn f 0 = 1 := by
    funext x
    have hn : ¬(0 < x ∧ x ≤ 0) := fun h => h.1.not_ge h.2
    simp [switchOn, hn, (zero_lt_one : (0:ℝ) < 1).not_ge]
    rfl
  have h₁ : switchOn f 1 = f := by
    funext x
    simp [switchOn]
  simpa only [c, h₀, h₁, map_one, MonoidHom.one_apply] using he

/-- Even in a Hausdorff abelian topological group, vanishing of every
continuous circle character need not imply density of the commutator. -/
theorem continuous_converse_counterexample :
    let G := SeparationQuotient SignField
    T2Space G ∧ IsTopologicalGroup G ∧
    (∀ χ : G →* Circle, Continuous χ → χ = 1) ∧ ¬ Dense (commutator G : Set G) := by
  intro G
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro χ hc
    have he := signField_trivial (χ.comp SeparationQuotient.mkMonoidHom)
      (hc.comp SeparationQuotient.continuous_mk)
    apply MonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := SeparationQuotient.surjective_mk x
    exact DFunLike.congr_fun he f
  · intro hd
    let a : SignField := fun _ => -1
    have h := hd (SeparationQuotient.mk a)
    rw [commutator_eq_bot, Subgroup.coe_bot, closure_singleton, mem_singleton_iff,
      ← SeparationQuotient.mk_one, SeparationQuotient.mk_eq_mk, Metric.inseparable_iff] at h
    have he : disagree a 1 = Ioc (0:ℝ) 1 := by
      ext x
      change (0 < x ∧ x ≤ 1 ∧ (-1:ℤˣ) ≠ 1) ↔ _
      simp [mem_Ioc, show (-1:ℤˣ) ≠ 1 by decide]
    change volume.real (disagree a 1) = 0 at h
    rw [he, Real.volume_real_Ioc] at h
    norm_num at h

end Signs

section PhaseDifferences
open T001_121

/-- Under the phase product law the two product angles agree modulo 2π.
For the functional on their configuration difference to vanish modulo 2π,
it is necessary and sufficient to respect subtraction modulo 2π on this pair. -/
theorem difference_mod_iff {G X : Type*} [Group G] [AddGroup X]
    (orbit : G → X) (φ : X → ℝ)
    (hm : ∀ g k, Circle.exp (φ (orbit (g*k))) =
      Circle.exp (φ (orbit g)) * Circle.exp (φ (orbit k)))
    (g k : G) :
    φ (orbit (g*k)) ≡ φ (orbit (k*g)) [PMOD 2 * Real.pi] ∧
    (φ (orbit (g*k) - orbit (k*g)) ≡ 0 [PMOD 2 * Real.pi] ↔
      φ (orbit (g*k) - orbit (k*g)) ≡
        φ (orbit (g*k)) - φ (orbit (k*g)) [PMOD 2 * Real.pi]) := by
  have he : Circle.exp (φ (orbit (g*k))) = Circle.exp (φ (orbit (k*g))) := by
    rw [hm, hm, mul_comm]
  refine ⟨Circle.exp_inj.mp he, ?_⟩
  rw [← Circle.exp_inj, ← Circle.exp_inj, Circle.exp_zero, Circle.exp_sub, he]
  simp

/-- The multiplicative orbit phase of T001-121 fails even the congruence
conclusion about the difference of configurations. -/
theorem permutation_mod_failure :
    ∃ g k : Permutation3, g*k ≠ k*g ∧
      permutationAngle (permutationAct (g*k) 1) ≡
        permutationAngle (permutationAct (k*g) 1) [PMOD 2 * Real.pi] ∧
      ¬ permutationAngle (permutationAct (g*k) 1 - permutationAct (k*g) 1) ≡
        0 [PMOD 2 * Real.pi] := by
  obtain ⟨g, k, h, _, he, _, hne⟩ := permutation_difference_counterexample
  refine ⟨g, k, h, Circle.exp_inj.mp he, ?_⟩
  rwa [← Circle.exp_inj, Circle.exp_zero]

/-- Keep the same angles on permutation matrices and assign 2π on the
singular matrices, including differences of orbit points. -/
def liftedAngle (A : Configuration3) : ℝ :=
  if A.det = 0 then 2 * Real.pi else permutationAngle A

theorem liftedAngle_orbit (g : Permutation3) :
    Circle.exp (liftedAngle (permutationAct g 1)) = T001_114.s3Phase g := by
  have h : (permutationAct g 1).det ≠ 0 := by
    rw [permutationAct_identity]
    change ((g⁻¹).permMatrix ℝ).det ≠ 0
    rw [Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g⁻¹) with hs | hs <;> simp [hs]
  rw [liftedAngle, ite_eq_right h, permutationAngle_on_orbit]

/-- Even with subtraction modulo 2π the value on the configuration
difference need not be zero as a real number. -/
theorem liftedAngle_strict (g k : Permutation3) :
    let A := permutationAct (g*k) 1
    let B := permutationAct (k*g) 1
    liftedAngle (A-B) ≡ liftedAngle A - liftedAngle B [PMOD 2 * Real.pi] ∧
      liftedAngle (A-B) = 2 * Real.pi ∧ liftedAngle (A-B) ≠ 0 := by
  have hm (a b : Permutation3) : Circle.exp (liftedAngle (permutationAct (a*b) 1)) =
      Circle.exp (liftedAngle (permutationAct a 1)) *
        Circle.exp (liftedAngle (permutationAct b 1)) := by
    simp only [liftedAngle_orbit, map_mul]
  have h := (difference_mod_iff (fun a => permutationAct a 1) liftedAngle hm g k).2
  have he : liftedAngle (permutationAct (g*k) 1 - permutationAct (k*g) 1) = 2 * Real.pi := by
    rw [liftedAngle, permutationDifference_det, ite_eq_left rfl]
  refine ⟨h.mp ?_, he, he.trans_ne (by positivity)⟩
  rw [he, ← Circle.exp_inj, Circle.exp_two_pi, Circle.exp_zero]

end PhaseDifferences

section PhaseWinding
open T001_114 LeanHEP.Topics.StrongCP.MomentumShift

/-- A unit-winding element determines the character if the winding kernel acts trivially. -/
theorem factor_at_unit {G : Type*} [Group G] (n : G → ℤ)
    (hn : ∀ g h, n (g*h) = n g + n h) (u : G) (hu : n u = 1) (χ : G →* Circle)
    (hk : ∀ g, n g = 0 → χ g = 1) :
    χ = windingPhase n hn (χ u) := by
  have hs : Function.Surjective n := fun j => ⟨u^j, by rw [winding_pow n hn, hu, mul_one]⟩
  obtain ⟨z, hz⟩ := (factor_iff n hn hs χ).mpr hk
  have he : χ u = z ^ n u := DFunLike.congr_fun hz u
  rw [hu, zpow_one] at he
  rw [he, hz]

/-- Use the unit-shift Bloch equivalence of T001-38. To extend the law
from powers of u to all of G one must also impose invariance of Ψ under
the winding kernel. Only u needs to shift W by one. -/
theorem winding_bloch_iff {G X : Type*} [Group G] [MulAction G X]
    (n : G → ℤ) (hn : ∀ g h, n (g*h) = n g + n h) (u : G) (hu : n u = 1)
    (χ : G →* Circle) (hk : ∀ g, n g = 0 → χ g = 1)
    (W : X → ℝ) (hw : ∀ x, W (u • x) = W x + 1) (Ψ : X → ℂ) :
    (∀ g x, Ψ (g • x) = (χ g : ℂ) * Ψ x) ↔
      (∀ g, n g = 0 → ∀ x, Ψ (g • x) = Ψ x) ∧
      ∀ x, Complex.exp (-(Complex.I * (χ u : ℂ).arg * W (u • x))) * Ψ (u • x) =
        Complex.exp (-(Complex.I * (χ u : ℂ).arg * W x)) * Ψ x := by
  let U := MulAction.toPermHom G X u
  have hpow (j : ℤ) (x : X) : (U ^ j) x = u ^ j • x := by
    rw [show U ^ j = MulAction.toPermHom G X (u ^ j) from (map_zpow _ _ _).symm]
    rfl
  have he (g : G) : (χ g : ℂ) = Complex.exp (Complex.I * (n g : ℂ) * (χ u : ℂ).arg) :=
    (congrArg (fun z : Circle => (z : ℂ))
      (DFunLike.congr_fun (factor_at_unit n hn u hu χ hk) g)).trans (bloch_factor n hn _ g)
  have heq := bloch_iff U W hw (χ u : ℂ).arg Ψ
  constructor
  · intro h
    refine ⟨fun g hg x => by rw [h, hk g hg, Circle.coe_one, one_mul], heq.mp ?_⟩
    intro j x
    rw [hpow, h, he, winding_pow n hn, hu, mul_one]
  · rintro ⟨hkΨ, huΨ⟩ g x
    have hg : n (g * (u ^ n g)⁻¹) = 0 := by
      rw [hn, winding_inv n hn, winding_pow n hn, hu, mul_one, add_neg_cancel]
    have h := hkΨ _ hg ((u ^ n g) • x)
    rw [mul_smul, inv_smul_smul] at h
    rw [h, he, ← hpow]
    exact heq.mpr huΨ (n g) x

end PhaseWinding

def finite_character_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.finite_character"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 526, lineEnd := 531 }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def finite_powers_iff_provenance : ProvenanceRecord :=
  { finite_character_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.finite_powers_iff" }

def finite_unitary_character_provenance : ProvenanceRecord :=
  { finite_character_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.finite_unitary_character" }

def finite_s3_character_provenance : ProvenanceRecord :=
  { finite_character_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.finite_s3_character" }

def assemble_bijective_provenance : ProvenanceRecord :=
  { finite_character_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.assemble_bijective" }

def pointwise_unitary_factor_provenance : ProvenanceRecord :=
  { finite_character_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.pointwise_unitary_factor" }

def pointwise_s3_factor_provenance : ProvenanceRecord :=
  { finite_character_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.pointwise_s3_factor" }

def difference_mod_iff_provenance : ProvenanceRecord :=
  { finite_character_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.difference_mod_iff" }

def permutation_mod_failure_provenance : ProvenanceRecord :=
  { finite_character_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.permutation_mod_failure" }

def liftedAngle_orbit_provenance : ProvenanceRecord :=
  { finite_character_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.liftedAngle_orbit" }

def liftedAngle_strict_provenance : ProvenanceRecord :=
  { finite_character_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.liftedAngle_strict" }

def finite_unitary_continuous_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.finite_unitary_continuous_iff"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 546, lineEnd := 546 }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def continuous_product_provenance : ProvenanceRecord :=
  { finite_unitary_continuous_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.continuous_product" }

def unitary_supported_iff_provenance : ProvenanceRecord :=
  { finite_unitary_continuous_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.unitary_supported_iff" }

def s3_supported_iff_provenance : ProvenanceRecord :=
  { finite_unitary_continuous_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.s3_supported_iff" }

def invisible_character_provenance : ProvenanceRecord :=
  { finite_unitary_continuous_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.invisible_character" }

def discrete_iff_provenance : ProvenanceRecord :=
  { finite_unitary_continuous_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.discrete_iff" }

def locallyCompact_iff_provenance : ProvenanceRecord :=
  { finite_unitary_continuous_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.locallyCompact_iff" }

def compact_iff_provenance : ProvenanceRecord :=
  { finite_unitary_continuous_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.compact_iff" }

def lca_iff_provenance : ProvenanceRecord :=
  { finite_unitary_continuous_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.lca_iff" }

def compact_circle_provenance : ProvenanceRecord :=
  { finite_unitary_continuous_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.compact_circle" }

def real_lca_provenance : ProvenanceRecord :=
  { finite_unitary_continuous_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.real_lca" }

def continuous_converse_counterexample_provenance : ProvenanceRecord :=
  { finite_unitary_continuous_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.continuous_converse_counterexample" }

def factor_at_unit_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.factor_at_unit"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 379, lineEnd := 386,
              latexLabel := some "Psi:EV:U4" }
  validityLimits := ["Ai:2024vfa#LIMIT-01"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def winding_bloch_iff_provenance : ProvenanceRecord :=
  { factor_at_unit_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_124.winding_bloch_iff" }

end LeanHEP.Topics.StrongCP.Extensions.T001_124
