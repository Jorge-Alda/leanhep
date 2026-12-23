import LeanHEP.Topics.StrongCP.Extensions.T001_113

/-!
# Closed paths, boundary projectors and characters on finite graphs

Ai:2024cnp, reply_to_recents.tex L131–134, L144–151 and L164–166. This continues T001-113
with finite groups and finite configuration spaces.

* `path_covariance`: if `S` is invariant under the simultaneous action on both arguments,
  slice transformations, moving the endpoints too, multiply a path weight by `χ(h₀) χ(hₙ)⁻¹`.
  `closed_invariance` treats `hₙ = h₀`, and `closed_opens` treats ends that move apart.
* `edgeProj_eq_fixed_iff`, `loop_smallest`: projectors on one link, built from `linkAction`
  and `interiorGroup`.
* `trace_zero`, `trace_positive`: repeated, single and no insertion of a projector.
* `sum_proj`, `residual_eq_zero_iff`: the one-dimensional characters of a finite group give
  the average over the commutator subgroup. The regular-character expansion is not assumed.
* `circle_factor`, `finite_boundary_factor`: characters trivial on `interiorGroup B`.

No continuum gauge group, functional integral or limit is constructed.

@Jorge-Alda | claude-opus-5-6 | medium
-/

open Matrix LeanHEP LeanHEP.Topics.StrongCP.Extensions.T001_113
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_123

section ClosedPaths

variable {K X : Type*} [Group K] [DecidableEq X]

/-- The one-step factor in `T001_113.projected_trace`. -/
def linkFactor [Fintype K] (A : K →* Equiv.Perm X) (χ : K →* ℂ) (S : Matrix X X ℂ)
    (g : K) (y z : X) : ℂ :=
  ((Fintype.card K : ℂ)⁻¹ * (χ g)⁻¹) * S y (A g z)

/-- Change frame by `h i` at slice `i`. The link from slice `i` to slice `i+1`
becomes `h (i+1) * g * (h i)⁻¹`. Only `h 0, …, h n` are used. -/
def gaugePath (A : K →* Equiv.Perm X) (h : ℕ → K) {n : ℕ} (w : Fin n → X × K) :
    Fin n → X × K :=
  fun i => (A (h (i + 1)) (w i).1, h (i + 1) * (w i).2 * (h i)⁻¹)

omit [DecidableEq X] in
theorem linkFactor_gauge [Fintype K] (A : K →* Equiv.Perm X) (χ : K →* ℂ) (S : Matrix X X ℂ)
    (hS : ∀ k y x, S (A k y) (A k x) = S y x) (h h' g : K) (y z : X) :
    linkFactor A χ S (h' * g * h⁻¹) (A h' y) (A h z) =
      χ h * (χ h')⁻¹ * linkFactor A χ S g y z := by
  have e : A (h' * g * h⁻¹) (A h z) = A h' (A g z) := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Equiv.Perm.mul_apply]
  have hi : χ h⁻¹ = (χ h)⁻¹ := map_inv χ h
  unfold linkFactor
  rw [e, hS, map_mul, map_mul, hi, mul_inv, mul_inv, inv_inv]
  ring

/-- If `S` is invariant under the simultaneous action, then for every multiplicative character
the interior factors telescope, leaving the factor `χ(h₀) χ(hₙ)⁻¹` from the two ends, which
are moved by `h n` and `h 0`. This includes `n = 0`. -/
theorem path_covariance [Fintype K] (A : K →* Equiv.Perm X) (χ : K →* ℂ) (S : Matrix X X ℂ)
    (hS : ∀ k y x, S (A k y) (A k x) = S y x) (n : ℕ) (h : ℕ → K) (y x : X)
    (w : Fin n → X × K) :
    pathWeight (linkFactor A χ S) n (A (h n) y) (A (h 0) x) (gaugePath A h w) =
      χ (h 0) * (χ (h n))⁻¹ * pathWeight (linkFactor A χ S) n y x w := by
  induction n generalizing h x with
  | zero =>
    simp only [pathWeight, (A (h 0)).injective.eq_iff, mul_inv_cancel₀ (character_ne χ (h 0)),
      one_mul]
  | succ n ih =>
    have ht : Fin.tail (gaugePath A h w) = gaugePath A (fun i => h (i + 1)) (Fin.tail w) := rfl
    have h0 : gaugePath A h w 0 = (A (h 1) (w 0).1, h 1 * (w 0).2 * (h 0)⁻¹) := rfl
    have hi := ih (fun i => h (i + 1)) (w 0).1 (Fin.tail w)
    simp only [pathWeight, ht, h0]
    simp only [zero_add] at hi
    rw [hi, linkFactor_gauge A χ S hS]
    have hc := character_ne χ (h 1)
    field_simp

/-- For `S` invariant under the simultaneous action, periodic slice transformations
(`h n = h 0`) preserve every closed-path weight, for every character. -/
theorem closed_invariance [Fintype K] (A : K →* Equiv.Perm X) (χ : K →* ℂ) (S : Matrix X X ℂ)
    (hS : ∀ k y x, S (A k y) (A k x) = S y x) (n : ℕ) (h : ℕ → K) (hp : h n = h 0) (x : X)
    (w : Fin n → X × K) :
    pathWeight (linkFactor A χ S) n (A (h 0) x) (A (h 0) x) (gaugePath A h w) =
      pathWeight (linkFactor A χ S) n x x w := by
  have e := path_covariance A χ S hS n h x x w
  rwa [hp, mul_inv_cancel₀ (character_ne χ _), one_mul] at e

/-- If the two end transformations agree on the base point, the path stays closed, but
the weight can acquire a character of the stabilizer. -/
theorem closed_stabilizer [Fintype K] (A : K →* Equiv.Perm X) (χ : K →* ℂ) (S : Matrix X X ℂ)
    (hS : ∀ k y x, S (A k y) (A k x) = S y x) (n : ℕ) (h : ℕ → K) (x : X)
    (hx : A (h n) x = A (h 0) x) (w : Fin n → X × K) :
    pathWeight (linkFactor A χ S) n (A (h 0) x) (A (h 0) x) (gaugePath A h w) =
      χ (h 0) * (χ (h n))⁻¹ * pathWeight (linkFactor A χ S) n x x w := by
  rw [← path_covariance A χ S hS n h x x w, hx]

/-- A labelled path has nonzero weight for at most one final configuration. -/
theorem pathWeight_endpoint {L : Type*} (F : L → X → X → ℂ) (n : ℕ) (y y' x : X)
    (w : Fin n → X × L) (h : pathWeight F n y x w ≠ 0) (h' : pathWeight F n y' x w ≠ 0) :
    y = y' := by
  induction n generalizing x with
  | zero =>
    simp only [pathWeight, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h h'
    exact h.trans h'.symm
  | succ n ih => exact ih _ _ (left_ne_zero_of_mul h) (left_ne_zero_of_mul h')

/-- If the end transformations move the base point differently, a closed path of
nonzero weight opens and its closed weight becomes zero, even for `χ = 1`. -/
theorem closed_opens [Fintype K] (A : K →* Equiv.Perm X) (χ : K →* ℂ) (S : Matrix X X ℂ)
    (hS : ∀ k y x, S (A k y) (A k x) = S y x) (n : ℕ) (h : ℕ → K) (x : X)
    (hx : A (h n) x ≠ A (h 0) x) (w : Fin n → X × K)
    (hw : pathWeight (linkFactor A χ S) n x x w ≠ 0) :
    pathWeight (linkFactor A χ S) n (A (h 0) x) (A (h 0) x) (gaugePath A h w) = 0 := by
  by_contra hn
  refine hx (pathWeight_endpoint _ n _ _ _ _ ?_ hn)
  rw [path_covariance A χ S hS]
  exact mul_ne_zero (mul_ne_zero (character_ne χ _) (inv_ne_zero (character_ne χ _))) hw

/-- For `S` invariant under the simultaneous action and a path of positive length and nonzero
weight, the weight is invariant under all slice transformations, with its endpoints moved
accordingly, exactly when `χ = 1`. -/
theorem invariant_iff_trivial [Fintype K] (A : K →* Equiv.Perm X) (χ : K →* ℂ)
    (S : Matrix X X ℂ) (hS : ∀ k y x, S (A k y) (A k x) = S y x) (n : ℕ) (y x : X)
    (w : Fin (n + 1) → X × K) (hw : pathWeight (linkFactor A χ S) (n + 1) y x w ≠ 0) :
    (∀ h : ℕ → K, pathWeight (linkFactor A χ S) (n + 1) (A (h (n + 1)) y) (A (h 0) x)
      (gaugePath A h w) = pathWeight (linkFactor A χ S) (n + 1) y x w) ↔ χ = 1 := by
  constructor
  · intro hi
    ext k
    have e := (path_covariance A χ S hS (n + 1) (fun i => if i = 0 then k else 1) y x w).symm.trans
      (hi (fun i => if i = 0 then k else 1))
    simpa [hw] using e
  · rintro rfl h
    rw [path_covariance A 1 S hS]
    simp

/-- `projected_trace` written with `linkFactor`. -/
theorem factor_trace [Fintype K] [Fintype X] (A : K →* Equiv.Perm X) (χ : K →* ℂ)
    (S : Matrix X X ℂ) (hS : ∀ g, Commute (induced A g) S) (n : ℕ) :
    ((proj (induced A) χ * S) ^ n).trace =
      ∑ x, ∑ w, pathWeight (linkFactor A χ S) n x x w :=
  projected_trace A χ S hS n

variable {V E G : Type*} [Group G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype G] [DecidableEq G]

/-- `projected_trace` for vertex transformations acting on the links of a finite graph. -/
theorem graph_trace (s t : E → V) (χ : (V → G) →* ℂ) (S : Matrix (E → G) (E → G) ℂ)
    (hS : ∀ g : V → G, Commute (induced (linkAction s t) g) S) (n : ℕ) :
    ((proj (induced (linkAction s t)) χ * S) ^ n).trace =
      ∑ x, ∑ w, pathWeight (linkFactor (linkAction s t) χ S) n x x w :=
  by
  have h := factor_trace (K := V → G) (X := E → G) (linkAction s t) χ S hS n
  exact h

/-- Every closed-path term in `graph_trace` is invariant under periodic slice transformations. -/
theorem graph_closed_invariance (s t : E → V) (χ : (V → G) →* ℂ)
    (S : Matrix (E → G) (E → G) ℂ) (hS : ∀ g : V → G, Commute (induced (linkAction s t) g) S)
    (n : ℕ) (h : ℕ → V → G) (hp : h n = h 0) (x : E → G) (w : Fin n → (E → G) × (V → G)) :
    pathWeight (linkFactor (linkAction s t) χ S) n (linkAction s t (h 0) x)
        (linkAction s t (h 0) x) (gaugePath (linkAction s t) h w) =
      pathWeight (linkFactor (linkAction s t) χ S) n x x w :=
  closed_invariance _ χ S (invariant_kernel _ S hS) n h hp x w

end ClosedPaths

section EdgeProjectors

variable {K X : Type*} [Group K] [Fintype K] [Fintype X] [DecidableEq X]

/-- For a transitive action every entry of the invariant projector is `1/|X|`. -/
theorem proj_transitive (A : K →* Equiv.Perm X) (ht : ∀ x y, ∃ g, A g x = y) (y x : X) :
    proj (induced A) 1 y x = (Fintype.card X : ℂ)⁻¹ := by
  have hc : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs (z : X) : proj (induced A) 1 z x = proj (induced A) 1 y x := by
    obtain ⟨g, rfl⟩ := ht y z
    have e := congrFun (congrFun (mul_proj (induced A) 1 g) (A g y)) x
    rw [MonoidHom.one_apply, one_smul] at e
    rw [← e]
    simp [Matrix.mul_apply, induced_apply]
  have hsum : ∑ z, proj (induced A) 1 z x = 1 := by
    simp only [proj, MonoidHom.one_apply, inv_one, one_smul, Matrix.smul_apply,
      Matrix.sum_apply, induced_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [hc]
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

theorem proj_eq_one_iff (A : K →* Equiv.Perm X) :
    proj (induced A) 1 = 1 ↔ ∀ g x, A g x = x := by
  constructor
  · intro h g x
    have e := mul_proj (induced A) 1 g
    rw [h, Matrix.mul_one, MonoidHom.one_apply, one_smul] at e
    have e' := congrFun (congrFun e x) x
    by_contra hn
    simp [induced_apply, hn] at e'
  · intro h
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [Matrix.one_mulVec]
    refine proj_fixed _ _ _ fun g => ?_
    ext y
    rw [act_function, h, MonoidHom.one_apply, one_smul]

variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

instance interiorFintype {V : Type*} [Finite V] (B : Set V) :
    Fintype (interiorGroup (G := G) B) := Fintype.ofFinite _

/-- One oriented link from `false` to `true`, averaging over the vertex
transformations that equal the identity on `B`. -/
def edgeProj (B : Set Bool) : Matrix (Unit → G) (Unit → G) ℂ :=
  proj (induced ((linkAction (fun _ : Unit => false) (fun _ => true)).comp
    (interiorGroup (G := G) B).subtype)) 1

/-- One link whose source and target are the same vertex. -/
def loopProj : Matrix (Unit → G) (Unit → G) ℂ :=
  proj (induced (linkAction (fun _ : Unit => ()) (fun _ => ()))) 1

/-- `edgeProj G B` is the projector onto invariants of the full vertex representation
restricted to `interiorGroup B`. -/
theorem edgeProj_restrict (B : Set Bool) : edgeProj G B =
    proj ((induced (linkAction (G := G) (fun _ : Unit => false) (fun _ => true))).comp
      (interiorGroup (G := G) B).subtype) 1 := rfl

/-- With at least one free endpoint the average is uniform. -/
theorem edgeProj_free {B : Set Bool} (hB : B ≠ Set.univ) (y x : Unit → G) :
    edgeProj G B y x = (Fintype.card G : ℂ)⁻¹ := by
  rw [edgeProj, proj_transitive _ _ y x, Fintype.card_fun]
  · simp
  intro x y
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem B).mp hB
  cases v
  · refine ⟨⟨Function.update 1 false (y () * (x ())⁻¹), fun v hvB => ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by rintro rfl; exact hv hvB), Pi.one_apply]
    · ext u
      simp [linkAction_apply]
  · refine ⟨⟨Function.update 1 true ((y ())⁻¹ * x ()), fun v hvB => ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by rintro rfl; exact hv hvB), Pi.one_apply]
    · ext u
      simp [linkAction_apply]

/-- Fixing both endpoints leaves only the identity transformation. -/
theorem edgeProj_fixed : edgeProj G Set.univ = 1 := by
  rw [edgeProj, proj_eq_one_iff]
  rintro ⟨g, hg⟩ x
  have : g = 1 := funext fun v => hg v (Set.mem_univ v)
  subst this
  simp

/-- The explicit matrices of T001-113 agree with the graph projectors. -/
theorem edgeProj_matches (y x : Unit → G) :
    edgeProj G ∅ y x = fullEdge G (y ()) (x ()) ∧
    edgeProj G {false} y x = sourceFixed G (y ()) (x ()) := by
  have h : sourceFixed G (y ()) (x ()) = (Fintype.card G : ℂ)⁻¹ := by
    simp only [sourceFixed, Matrix.of_apply, edge_sum, mul_one]
  rw [fullEdge_eq, h]
  exact ⟨edgeProj_free G Set.empty_ne_univ _ _,
    edgeProj_free G (fun e => by simpa using (e ▸ Set.mem_univ true : true ∈ ({false} : Set Bool))) _ _⟩

/-- Fixing no endpoint, the source or the target gives the same projector for every finite group. -/
theorem edgeProj_agree {B B' : Set Bool} (hB : B ≠ Set.univ) (hB' : B' ≠ Set.univ) :
    edgeProj G B = edgeProj G B' := by
  ext y x
  rw [edgeProj_free G hB, edgeProj_free G hB']

/-- Fixing one endpoint and fixing both agree only for the group with one element.
The smallest order at which they differ is therefore two. -/
theorem edgeProj_eq_fixed_iff {B : Set Bool} (hB : B ≠ Set.univ) :
    edgeProj G B = edgeProj G Set.univ ↔ Fintype.card G = 1 := by
  rw [edgeProj_fixed]
  constructor
  · intro h
    have e := congrFun (congrFun h 1) 1
    rw [edgeProj_free G hB, Matrix.one_apply_eq, inv_eq_one] at e
    exact_mod_cast e
  · intro h
    have : Subsingleton G := (Fintype.card_le_one_iff_subsingleton).mp h.le
    ext y x
    rw [edgeProj_free G hB, h, Subsingleton.elim y x, Matrix.one_apply_eq]
    simp

/-- On a loop the full average equals the identity exactly for commutative groups. -/
theorem loopProj_eq_one_iff : loopProj G = 1 ↔ ∀ a b : G, a * b = b * a := by
  rw [loopProj, proj_eq_one_iff]
  constructor
  · intro h a b
    have e := congrFun (h (fun _ => a) (fun _ => b)) ()
    rw [linkAction_apply] at e
    exact mul_inv_eq_iff_eq_mul.mp e
  · intro h g x
    ext u
    rw [linkAction_apply, h, inv_mul_cancel_left]

omit [DecidableEq G] in
/-- Every group with fewer than six elements is commutative. -/
theorem comm_of_card_lt_six (h : Fintype.card G < 6) (a b : G) : a * b = b * a := by
  have hp : 0 < Fintype.card G := Fintype.card_pos
  have hn : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  have prime (p : ℕ) (hp : p.Prime) (e : Fintype.card G = p) : a * b = b * a := by
    have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic G := isCyclic_of_prime_card (hn.trans e)
    exact (IsCyclic.commGroup (α := G)).mul_comm a b
  interval_cases hc : Fintype.card G
  · have := (Fintype.card_le_one_iff_subsingleton).mp hc.le
    exact Subsingleton.elim _ _
  · exact prime 2 (by norm_num) rfl
  · exact prime 3 (by norm_num) rfl
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (hn.trans (by norm_num))).mul_comm a b
  · exact prime 5 (by norm_num) rfl

/-- On a loop the smallest order with a nontrivial average is six, attained by `S₃`. -/
theorem loop_smallest :
    (Fintype.card G < 6 → loopProj G = 1) ∧
    Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧ loopProj (Equiv.Perm (Fin 3)) ≠ 1 := by
  refine ⟨fun h => (loopProj_eq_one_iff G).mpr (comm_of_card_lt_six G h), by decide, ?_⟩
  rw [Ne, loopProj_eq_one_iff]
  decide

end EdgeProjectors

section Traces

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- At zero steps the inserted-every-step trace is the dimension, while a single
insertion gives the trace of the projector. -/
theorem trace_zero (P S : Matrix X X ℂ) :
    ((P * S) ^ 0).trace = Fintype.card X ∧ (P * S ^ 0).trace = P.trace ∧
      (S ^ 0).trace = Fintype.card X := by
  simp [Matrix.trace_one]

open scoped ComplexOrder in
/-- For a Hermitian idempotent the zero-step values agree only when it is the identity. -/
theorem trace_eq_card_iff (P : Matrix X X ℂ) (hi : P * P = P) (hh : P.IsHermitian) :
    P.trace = Fintype.card X ↔ P = 1 := by
  constructor
  · intro h
    have e : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hh.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, hi]
      simp
    have z : ((1 - P)ᴴ * (1 - P)).trace = 0 := by
      rw [e, trace_sub, Matrix.trace_one, h, sub_self]
    exact (sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp z)).symm
  · rintro rfl
    exact Matrix.trace_one

/-- For an idempotent `P` commuting with `S` and positive step number, repeated and single
insertions have equal traces. The unprojected trace equals this trace plus the trace of
`(1 - P) * S ^ (n + 1)`, which can vanish without `P = 1` (`trace_equal_nontrivial`). -/
theorem trace_positive (P S : Matrix X X ℂ) (hi : P * P = P) (hc : Commute P S) (n : ℕ) :
    ((P * S) ^ (n + 1)).trace = (P * S ^ (n + 1)).trace ∧
    (S ^ (n + 1)).trace = (P * S ^ (n + 1)).trace + ((1 - P) * S ^ (n + 1)).trace ∧
    ((P * S ^ (n + 1)).trace = (S ^ (n + 1)).trace ↔ ((1 - P) * S ^ (n + 1)).trace = 0) := by
  have e : (S ^ (n + 1)).trace =
      (P * S ^ (n + 1)).trace + ((1 - P) * S ^ (n + 1)).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub]
    ring
  refine ⟨by rw [hc.mul_pow, IsIdempotentElem.pow_succ_eq n hi], e, ?_⟩
  rw [e]
  exact left_eq_add

/-- Without commutation the three traces at two steps can all differ. -/
theorem trace_noncommuting :
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    P * P = P ∧ ((P * S) ^ 2).trace = 0 ∧ (P * S ^ 2).trace = 1 ∧ (S ^ 2).trace = 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num [pow_two, Matrix.mul_fin_two, Matrix.trace_fin_two]

/-- Equality of all positive-step traces does not force `P = 1`. -/
theorem trace_equal_nontrivial :
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    P ≠ 1 ∧ P * P = P ∧ ∀ n : ℕ, (P * P ^ (n + 1)).trace = (P ^ (n + 1)).trace := by
  dsimp only
  have hi : !![(1 : ℂ), 0; 0, 0] * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨fun h => ?_, hi, fun n => ?_⟩
  · have := congrFun (congrFun h 1) 1
    simp at this
  · rw [IsIdempotentElem.pow_succ_eq n hi, hi]

/-- On one edge with at least one free endpoint and identity transfer: at zero steps repeated
insertion gives `|G|` and a single insertion gives one; at positive steps both give one, against `|G|` unprojected. -/
theorem edge_traces (G : Type*) [Group G] [Fintype G] [DecidableEq G] {B : Set Bool}
    (hB : B ≠ Set.univ) (n : ℕ) :
    ((edgeProj G B * 1) ^ 0).trace = (Fintype.card G : ℂ) ∧
    (edgeProj G B * 1 ^ n).trace = 1 ∧
    ((edgeProj G B * 1) ^ (n + 1)).trace = 1 ∧
    ((1 : Matrix (Unit → G) (Unit → G) ℂ) ^ n).trace = (Fintype.card G : ℂ) := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : (edgeProj G B).trace = 1 := by
    simp [Matrix.trace, edgeProj_free G hB, hc]
  refine ⟨by simp [Matrix.trace_one], by simp [ht], ?_, by simp [Matrix.trace_one]⟩
  have hi : edgeProj G B * edgeProj G B = edgeProj G B := proj_idem _ _
  rw [Matrix.mul_one, IsIdempotentElem.pow_succ_eq n hi, ht]

end Traces

section Completeness

variable {K X : Type*} [Group K] [Fintype K] [Fintype X] [DecidableEq X]

omit [Fintype K] in
theorem character_commutator (χ : K →* ℂ) {g : K} (hg : g ∈ commutator K) : χ g = 1 := by
  have h := Group.Abelianization.commutator_le_ker χ.toHomUnits hg
  have e := congrArg Units.val (MonoidHom.mem_ker.mp h)
  simpa using e

/-- One-dimensional characters separate the commutator subgroup from its complement. -/
theorem exists_character_ne {g : K} (hg : g ∉ commutator K) : ∃ χ : K →* ℂ, χ g ≠ 1 := by
  have hn : Group.Abelianization.of g ≠ 1 := fun h => hg ((QuotientGroup.eq_one_iff g).mp h)
  obtain ⟨φ, hφ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Group.Abelianization K) ℂ hn
  exact ⟨(Units.coeHom ℂ).comp (φ.comp Group.Abelianization.of), fun h => hφ (Units.ext h)⟩

instance characterFintype : Fintype (K →* ℂ) := by
  haveI : Finite (K →* ℂ) :=
    Finite.of_injective (fun χ : K →* ℂ => χ.toHomUnits) fun χ ψ h => by
      ext g
      exact congrArg Units.val (DFunLike.congr_fun h g)
  exact Fintype.ofFinite _

/-- Pointwise product of a character with another one, as a permutation of characters. -/
def characterShift (ψ : K →* ℂ) : Equiv.Perm (K →* ℂ) where
  toFun χ := ψ * χ
  invFun χ := { toFun := fun g => (ψ g)⁻¹ * χ g
                map_one' := by simp
                map_mul' := fun a b => by rw [map_mul, map_mul, mul_inv]; ring }
  left_inv χ := by ext g; simp [character_ne ψ g]
  right_inv χ := by ext g; simp [character_ne ψ g]

theorem character_sum (g : K) [Decidable (g ∈ commutator K)] : ∑ χ : K →* ℂ, (χ g)⁻¹ =
    if g ∈ commutator K then (Fintype.card (K →* ℂ) : ℂ) else 0 := by
  split_ifs with hg
  · simp [character_commutator _ hg]
  · obtain ⟨ψ, hψ⟩ := exists_character_ne hg
    have e := Equiv.sum_comp (characterShift ψ) (fun χ : K →* ℂ => (χ g)⁻¹)
    simp only [characterShift, Equiv.coe_fn_mk, MonoidHom.mul_apply, mul_inv,
      ← Finset.mul_sum] at e
    by_contra hn
    exact hψ (inv_eq_one.mp (mul_right_cancel₀ hn (e.trans (one_mul _).symm)))

theorem group_sum [DecidableEq (K →* ℂ)] (χ : K →* ℂ) :
    ∑ g, (χ g)⁻¹ = if χ = 1 then (Fintype.card K : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, χ k ≠ 1 := by
      by_contra hn
      push Not at hn
      exact h (MonoidHom.ext hn)
    have e := Equiv.sum_comp (Equiv.mulLeft k) (fun g => (χ g)⁻¹)
    simp only [Equiv.coe_mulLeft, map_mul, mul_inv, ← Finset.mul_sum] at e
    by_contra hn
    exact hk (inv_eq_one.mp (mul_right_cancel₀ hn (e.trans (one_mul _).symm)))

instance commutatorFintype : Fintype (commutator K) := Fintype.ofFinite _

theorem character_count :
    (Fintype.card (K →* ℂ) : ℂ) * Fintype.card (commutator K) = Fintype.card K := by
  classical
  have h : ∑ g : K, ∑ χ : K →* ℂ, (χ g)⁻¹ = ∑ χ : K →* ℂ, ∑ g : K, (χ g)⁻¹ := Finset.sum_comm
  simp only [character_sum, group_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [← h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  exact Fintype.card_of_subtype _ (by simp)

variable (U : K →* Matrix X X ℂ)

/-- The average over the commutator subgroup. -/
def abelianProj : Matrix X X ℂ := proj (U.comp (commutator K).subtype) 1

/-- The projections onto all one-dimensional characters sum to the average over the
commutator subgroup. No character-expansion identity is assumed. -/
theorem sum_proj : ∑ χ : K →* ℂ, proj U χ = abelianProj U := by
  classical
  have hK : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hC : (Fintype.card (commutator K) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : (Fintype.card K : ℂ)⁻¹ * Fintype.card (K →* ℂ) =
      (Fintype.card (commutator K) : ℂ)⁻¹ := by
    rw [← character_count (K := K)] at hK ⊢
    have := left_ne_zero_of_mul hK
    field_simp
  simp only [proj, abelianProj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, character_sum, ite_smul, zero_smul]
  rw [← Finset.sum_filter, ← Finset.smul_sum, smul_smul, hm]
  congr 1
  simp only [MonoidHom.one_apply, inv_one, one_smul, MonoidHom.comp_apply]
  exact Finset.sum_subtype _ (by simp) (fun g => U g)

theorem residual_univ : T001_113.residual U Finset.univ = 1 - abelianProj U := by
  rw [T001_113.residual, sum_proj]

/-- The remainder vanishes exactly when the commutator subgroup acts trivially. -/
theorem residual_eq_zero_iff :
    T001_113.residual U Finset.univ = 0 ↔ ∀ g ∈ commutator K, U g = 1 := by
  rw [residual_univ, sub_eq_zero]
  constructor
  · intro h g hg
    have e := mul_proj (U.comp (commutator K).subtype) 1 ⟨g, hg⟩
    change U g * abelianProj U = _ • abelianProj U at e
    rwa [← h, Matrix.mul_one, MonoidHom.one_apply, one_smul] at e
  · intro h
    refine (Matrix.ext_of_mulVec_single fun i => ?_).symm
    rw [Matrix.one_mulVec]
    refine proj_fixed _ _ _ fun g => ?_
    change U g *ᵥ _ = _
    rw [h g g.2, Matrix.one_mulVec, MonoidHom.one_apply, one_smul]

/-- Equivalently, all matrices `U g` commute. The group itself need not be commutative. -/
theorem residual_eq_zero_iff_commute :
    T001_113.residual U Finset.univ = 0 ↔ ∀ g h, Commute (U g) (U h) := by
  rw [residual_eq_zero_iff]
  have inv (g : K) : U g * U g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  constructor
  · intro H g h
    have hc : g * h * g⁻¹ * h⁻¹ ∈ commutator K :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
    have e : U (g * h * g⁻¹ * h⁻¹ * (h * g)) = U (h * g) := by
      rw [map_mul, H _ hc, Matrix.one_mul]
    rw [show g * h * g⁻¹ * h⁻¹ * (h * g) = g * h by group, map_mul, map_mul] at e
    exact e
  · intro H g hg
    have hle : commutator K ≤ U.toHomUnits.ker := by
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker]
      ext1
      change U (a * b * a⁻¹ * b⁻¹) = 1
      rw [map_mul, map_mul, map_mul, (H a b).eq, Matrix.mul_assoc (U b), inv, Matrix.mul_one, inv]
    exact congrArg Units.val (MonoidHom.mem_ker.mp (hle hg))

/-- For `S` commuting with every `U g` and positive step number, the trace is the sum over
all one-dimensional characters plus the remainder. -/
theorem trace_characters (S : Matrix X X ℂ) (h : ∀ g, Commute (U g) S) (n : ℕ) :
    (S ^ (n + 1)).trace =
      (∑ χ : K →* ℂ, ((proj U χ * S) ^ (n + 1)).trace) +
        ((1 - abelianProj U) * S ^ (n + 1)).trace := by
  rw [trace_split U Finset.univ S h n, residual_univ]

/-- A nonzero stable subspace of the remainder has dimension at least two. -/
theorem residual_stable_dim (W : Submodule ℂ (X → ℂ)) (hW : ∀ g, ∀ v ∈ W, U g *ᵥ v ∈ W)
    (hr : W ≤ LinearMap.range (T001_113.residual U Finset.univ).mulVecLin) (hne : W ≠ ⊥) :
    2 ≤ Module.finrank ℂ W := by
  by_contra hd
  obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.mp hne
  have hle : Module.finrank ℂ W ≤ 1 := by omega
  obtain ⟨u, hu⟩ := finrank_le_one_iff.mp hle
  have hspan (z : X → ℂ) (hz : z ∈ W) : ∃ c : ℂ, c • v = z := by
    obtain ⟨a, ha⟩ := hu ⟨v, hv⟩
    obtain ⟨b, hb⟩ := hu ⟨z, hz⟩
    have ha' : a • (u : X → ℂ) = v := congrArg Subtype.val ha
    have hb' : b • (u : X → ℂ) = z := congrArg Subtype.val hb
    have ha0 : a ≠ 0 := by rintro rfl; exact hv0 (by rw [← ha', zero_smul])
    exact ⟨b * a⁻¹, by rw [← ha', smul_smul, inv_mul_cancel_right₀ ha0, hb']⟩
  choose c hc using fun g => hspan _ (hW g v hv)
  have inj {a b : ℂ} (e : a • v = b • v) : a = b := smul_left_injective ℂ hv0 e
  let χ : K →* ℂ :=
    { toFun := c
      map_one' := inj (by rw [hc, map_one, Matrix.one_mulVec, one_smul])
      map_mul' := fun a b => inj (by
        rw [hc, map_mul, ← mulVec_mulVec, ← hc b, mulVec_smul, ← hc a, smul_smul, mul_comm]) }
  exact hv0 (residual_no_character U Finset.univ (Finset.mem_univ χ) v (hr hv)
    fun g => (hc g).symm)

/-- An irreducible stable subspace of dimension at least two lies in the remainder. -/
theorem irreducible_le_residual (W : Submodule ℂ (X → ℂ)) (hW : ∀ g, ∀ v ∈ W, U g *ᵥ v ∈ W)
    (hirr : ∀ W' ≤ W, (∀ g, ∀ v ∈ W', U g *ᵥ v ∈ W') → W' = ⊥ ∨ W' = W)
    (hd : 2 ≤ Module.finrank ℂ W) :
    W ≤ LinearMap.range (T001_113.residual U Finset.univ).mulVecLin := by
  intro v hv
  have hz (χ : K →* ℂ) : proj U χ *ᵥ v = 0 := by
    have hm : proj U χ *ᵥ v ∈ W := by
      rw [proj, smul_mulVec, sum_mulVec]
      exact W.smul_mem _ (W.sum_mem fun g _ => by
        rw [smul_mulVec]; exact W.smul_mem _ (hW g v hv))
    by_contra hn
    rcases hirr (Submodule.span ℂ {proj U χ *ᵥ v})
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hm) (fun g u hu => by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [mulVec_smul, mulVec_mulVec, mul_proj, smul_mulVec]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.mem_span_singleton_self _))) with h | h
    · exact hn (Submodule.span_singleton_eq_bot.mp h)
    · have := finrank_span_singleton (K := ℂ) hn
      rw [h] at this
      omega
  refine ⟨v, ?_⟩
  rw [mulVecLin_apply, T001_113.residual, sub_mulVec, one_mulVec, sum_mulVec]
  simp [hz]

/-- The permutation action of `S₃` on three points has a nonzero remainder, in contrast
to `commutative_residual`. -/
theorem symmetric_three_residual :
    T001_113.residual (induced (MonoidHom.id (Equiv.Perm (Fin 3)))) Finset.univ ≠ 0 := by
  rw [Ne, residual_eq_zero_iff_commute]
  intro h
  have e := (h (Equiv.swap 0 1) (Equiv.swap 1 2)).eq
  rw [← map_mul, ← map_mul] at e
  have e' := congrFun (congrFun e 1) 2
  rw [induced_apply, induced_apply, ite_eq_right (by decide), ite_eq_left (by decide)] at e'
  exact zero_ne_one e'

theorem commutative_residual (hK : ∀ a b : K, a * b = b * a) :
    T001_113.residual U Finset.univ = 0 := by
  rw [residual_eq_zero_iff_commute]
  intro g h
  change U g * U h = U h * U g
  rw [← map_mul, hK, map_mul]

end Completeness

section BoundaryCharacter

variable {V G M : Type*} [Group G]

/-- Restriction of a vertex transformation to `B`. -/
def boundaryRestrict (B : Set V) : (V → G) →* (B → G) where
  toFun g v := g v
  map_one' := rfl
  map_mul' _ _ := rfl

open Classical in
/-- Extension of boundary values by the identity. -/
def boundaryExtend (B : Set V) : (B → G) →* (V → G) where
  toFun b v := if h : v ∈ B then b ⟨v, h⟩ else 1
  map_one' := by ext v; simp
  map_mul' a b := by ext v; by_cases h : v ∈ B <;> simp [h]

theorem restrict_extend (B : Set V) (b : B → G) :
    boundaryRestrict B (boundaryExtend B b) = b := by
  ext v
  simp [boundaryRestrict, boundaryExtend]

/-- The boundary character: extend by the identity and evaluate `χ`. -/
def boundaryFactor [Monoid M] (B : Set V) (χ : (V → G) →* M) : (B → G) →* M :=
  χ.comp (boundaryExtend B)

/-- Triviality on `interiorGroup B` is equivalent to factoring through the values on `B`. -/
theorem factor_iff [Monoid M] (B : Set V) (χ : (V → G) →* M) :
    (∀ g ∈ interiorGroup B, χ g = 1) ↔
      (boundaryFactor B χ).comp (boundaryRestrict B) = χ := by
  constructor
  · intro h
    ext g
    have hu : g * (boundaryExtend B (boundaryRestrict B g))⁻¹ ∈ interiorGroup B := fun v hv => by
      simp [boundaryRestrict, boundaryExtend, hv]
    calc χ (boundaryExtend B (boundaryRestrict B g))
        = χ (g * (boundaryExtend B (boundaryRestrict B g))⁻¹ *
            boundaryExtend B (boundaryRestrict B g)) := by rw [map_mul, h _ hu, one_mul]
      _ = χ g := by rw [inv_mul_cancel_right]
  · intro h g hg
    have hr : boundaryRestrict B g = 1 := funext fun v => hg v v.2
    rw [← h, MonoidHom.comp_apply, hr, map_one]

/-- The factored character is the only one. -/
theorem factor_unique [Monoid M] (B : Set V) (χ : (V → G) →* M) (ψ : (B → G) →* M)
    (h : ψ.comp (boundaryRestrict B) = χ) : ψ = boundaryFactor B χ := by
  ext b
  rw [boundaryFactor, MonoidHom.comp_apply, ← h, MonoidHom.comp_apply, restrict_extend]

/-- For circle-valued characters, triviality on `interiorGroup B` is equivalent to the
existence of a unique boundary character. -/
theorem circle_factor (B : Set V) (χ : (V → G) →* Circle) :
    (∀ g ∈ interiorGroup B, χ g = 1) ↔
      ∃! ψ : (B → G) →* Circle, ∀ g, χ g = ψ (boundaryRestrict B g) := by
  rw [factor_iff]
  constructor
  · intro h
    exact ⟨boundaryFactor B χ, fun g => (DFunLike.congr_fun h g).symm,
      fun ψ hψ => factor_unique B χ ψ (MonoidHom.ext fun g => (hψ g).symm)⟩
  · rintro ⟨ψ, hψ, -⟩
    have h : ψ.comp (boundaryRestrict B) = χ := MonoidHom.ext fun g => (hψ g).symm
    rw [← factor_unique B χ ψ h, h]

/-- A complex character of a finite group takes values in the unit circle. -/
def toCircle {K : Type*} [Group K] [Fintype K] (χ : K →* ℂ) : K →* Circle where
  toFun g := ⟨χ g, mem_sphere_zero_iff_norm.mpr (character_norm χ g)⟩
  map_one' := Circle.ext (map_one χ)
  map_mul' a b := Circle.ext (map_mul χ a b)

theorem toCircle_coe {K : Type*} [Group K] [Fintype K] (χ : K →* ℂ) (g : K) :
    (toCircle χ g : ℂ) = χ g := rfl

/-- On finitely many boundary vertices the character is a product of one-vertex characters. -/
theorem factor_product [CommMonoid M] (B : Set V) [Fintype B] [DecidableEq B]
    (ψ : (B → G) →* M) (b : B → G) : ψ b = ∏ v, ψ (Pi.mulSingle v (b v)) := by
  have e := congrArg ψ (Finset.noncommProd_mulSingle b)
  exact e.symm.trans ((Finset.map_noncommProd _ _ _ ψ).trans (Finset.noncommProd_eq_prod _ _))

end BoundaryCharacter

section FiniteConsequences

/-- For groups with fewer than six elements there is no remainder in any representation
on a finite configuration space. `symmetric_three_residual` attains order six. -/
theorem small_residual {K X : Type*} [Group K] [Fintype K] [Fintype X] [DecidableEq X]
    (U : K →* Matrix X X ℂ) (h : Fintype.card K < 6) :
    T001_113.residual U Finset.univ = 0 :=
  commutative_residual U (comm_of_card_lt_six K h)

/-- For a finite vertex group, a complex character trivial on `interiorGroup B` is given by a
unique circle-valued character of the values on `B`. -/
theorem finite_boundary_factor {V G : Type*} [Group G] [Fintype (V → G)] (B : Set V)
    (χ : (V → G) →* ℂ) :
    (∀ g ∈ interiorGroup B, χ g = 1) ↔
      ∃! ψ : (B → G) →* Circle, ∀ g, χ g = ψ (boundaryRestrict B g) := by
  have e (g : V → G) : toCircle χ g = 1 ↔ χ g = 1 := by
    rw [← toCircle_coe, Circle.coe_eq_one]
  have e' (g : V → G) (z : Circle) : toCircle χ g = z ↔ χ g = z := by
    rw [← toCircle_coe, Circle.coe_inj]
  have h := circle_factor B (toCircle χ)
  simpa only [e, e'] using h

end FiniteConsequences

def sum_proj_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.sum_proj"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def residual_eq_zero_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.residual_eq_zero_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def residual_stable_dim_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.residual_stable_dim"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def irreducible_le_residual_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.irreducible_le_residual"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def small_residual_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.small_residual"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def path_covariance_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.path_covariance"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def closed_invariance_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.closed_invariance"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def closed_opens_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.closed_opens"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def invariant_iff_trivial_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.invariant_iff_trivial"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def graph_trace_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.graph_trace"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def graph_closed_invariance_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.graph_closed_invariance"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def trace_zero_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.trace_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def trace_positive_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.trace_positive"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def trace_noncommuting_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.trace_noncommuting"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def trace_characters_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.trace_characters"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def edgeProj_free_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.edgeProj_free"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def edgeProj_fixed_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.edgeProj_fixed"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def edgeProj_eq_fixed_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.edgeProj_eq_fixed_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def edge_traces_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.edge_traces"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def loop_smallest_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.loop_smallest"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def circle_factor_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.circle_factor"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 164
    lineEnd := 166
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def finite_boundary_factor_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.finite_boundary_factor"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 164
    lineEnd := 166
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def factor_product_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_123.factor_product"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 164
    lineEnd := 166
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_123
