import LeanHEP.Common.Provenance
import Mathlib

/-!
# Finite group projections and temporal links

Ai:2024cnp, reply_to_recents.tex L125–134, L144–151 and L164–166.
Use U(g)f(x) = f(g⁻¹ x) and reciprocal one-dimensional character weights.
Equivariance of S suffices for the projected trace expansion. This covers real
symmetric S commuting with all U(g). The dimension-weighted formula
regular_trace separately assumes the regular-character expansion.

@philip-soerensen-physics | GPT-6.3-Astra | Ultra
-/

open Matrix LeanHEP
open scoped ComplexConjugate
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_113

section Projections

variable {K X : Type*} [Group K] [Fintype K] [Fintype X] [DecidableEq X]

def proj (U : K →* Matrix X X ℂ) (χ : K →* ℂ) :=
  (Fintype.card K : ℂ)⁻¹ • ∑ g, (χ g)⁻¹ • U g

variable (U : K →* Matrix X X ℂ) (χ : K →* ℂ)

theorem character_norm (g : K) : ‖χ g‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_ne_zero (α := K))).mp
  rw [← norm_pow, ← map_pow, pow_card_eq_one, map_one, norm_one]

theorem character_ne (g : K) : χ g ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [character_norm]; exact one_ne_zero)

theorem mul_proj (h : K) : U h * proj U χ = χ h • proj U χ := by
  rw [proj, Matrix.mul_smul, smul_comm (χ h), Matrix.mul_sum, Finset.smul_sum (r := χ h)]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  rw [Matrix.mul_smul, ← map_mul U, show Equiv.mulLeft h g = h * g from rfl, map_mul χ, smul_smul,
    mul_inv, ← _root_.mul_assoc, mul_inv_cancel₀ (character_ne χ h), one_mul]

theorem proj_mul (h : K) : proj U χ * U h = χ h • proj U χ := by
  rw [proj, Matrix.smul_mul, smul_comm (χ h), Matrix.sum_mul, Finset.smul_sum (r := χ h)]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  rw [Matrix.smul_mul, ← map_mul U, show Equiv.mulRight h g = g * h from rfl, map_mul χ, smul_smul,
    mul_comm (χ g), mul_inv, ← _root_.mul_assoc, mul_inv_cancel₀ (character_ne χ h), one_mul]

theorem proj_hermitian (hu : ∀ g, (U g)ᴴ = U (g⁻¹)) : (proj U χ).IsHermitian := by
  unfold Matrix.IsHermitian proj
  rw [conjTranspose_smul, star_inv₀, star_natCast, conjTranspose_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv K) _ _ fun g => ?_
  change ((χ g)⁻¹ • U g)ᴴ = (χ (g⁻¹))⁻¹ • U (g⁻¹)
  rw [conjTranspose_smul, hu, map_inv χ, Complex.star_def, map_inv₀,
    ← Complex.inv_eq_conj (character_norm χ g)]

theorem proj_fixed (v : X → ℂ) (hv : ∀ g, U g *ᵥ v = χ g • v) :
    proj U χ *ᵥ v = v := by
  have hc : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [proj, smul_mulVec, sum_mulVec]
  simp only [smul_mulVec, hv, inv_smul_smul₀ (character_ne χ _), Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]

theorem proj_mem_range (v : X → ℂ) :
    v ∈ LinearMap.range (proj U χ).mulVecLin ↔ ∀ g, U g *ᵥ v = χ g • v := by
  constructor
  · rintro ⟨w, rfl⟩ g
    rw [mulVecLin_apply, mulVec_mulVec, mul_proj, smul_mulVec]
  · exact fun hv => ⟨v, proj_fixed U χ v hv⟩

theorem proj_idem : proj U χ * proj U χ = proj U χ := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec]
  exact proj_fixed U χ _ ((proj_mem_range U χ _).mp ⟨_, rfl⟩)

theorem proj_commute (S : Matrix X X ℂ) (h : ∀ g, Commute (U g) S) :
    Commute (proj U χ) S := by
  change proj U χ * S = S * proj U χ
  rw [proj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, fun g => (h g).eq]

theorem proj_pow (S : Matrix X X ℂ) (h : ∀ g, Commute (U g) S) (n : ℕ) :
    (proj U χ * S) ^ (n + 1) = proj U χ * S ^ (n + 1) := by
  rw [(proj_commute U χ S h).mul_pow, IsIdempotentElem.pow_succ_eq n (proj_idem U χ)]

theorem proj_orthogonal (ψ : K →* ℂ) (hne : χ ≠ ψ) : proj U χ * proj U ψ = 0 := by
  by_contra hn
  apply hne
  ext g
  apply smul_left_injective ℂ hn
  dsimp only
  rw [← Matrix.smul_mul, ← proj_mul, Matrix.mul_assoc, mul_proj, Matrix.mul_smul]

theorem proj_nested (H : Subgroup K) [Fintype H] :
    proj (U.comp H.subtype) 1 * proj U 1 = proj U 1 ∧
    proj U 1 * proj (U.comp H.subtype) 1 = proj U 1 := by
  have hc : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : proj (U.comp H.subtype) 1 =
      (Fintype.card H : ℂ)⁻¹ • ∑ g : H, ((1 : H →* ℂ) g)⁻¹ • U g := rfl
  rw [e]
  constructor
  · rw [Matrix.smul_mul, Matrix.sum_mul]
    simp only [mul_proj, MonoidHom.one_apply, inv_one, one_smul,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]
  · rw [Matrix.mul_smul, Matrix.mul_sum]
    simp only [proj_mul, MonoidHom.one_apply, inv_one, one_smul,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]

end Projections
section LabelledPaths

variable {X K : Type*} [DecidableEq X]

/-- Each step records the arrival configuration and its temporal label.
The final Kronecker delta imposes the specified endpoint. -/
def pathWeight (F : K → X → X → ℂ) :
    (n : ℕ) → X → X → (Fin n → X × K) → ℂ
  | 0, y, x, _ => if y = x then 1 else 0
  | n+1, y, x, w =>
    pathWeight F n y (w 0).1 (Fin.tail w) * F (w 0).2 (w 0).1 x

variable [Fintype X] [Fintype K]

theorem power_paths (M : Matrix X X ℂ) (F : K → X → X → ℂ)
    (h : ∀ y x, M y x = ∑ g, F g y x) (n : ℕ) (y x : X) :
    (M ^ n) y x = ∑ w, pathWeight F n y x w := by
  induction n generalizing x with
  | zero => simp [pathWeight, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => X × K)).sum_comp (pathWeight F (n+1) y x),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih, h z x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, pathWeight, Fin.cons_zero, Fin.tail_cons]

/-- A trace closes each path at its starting configuration, including at n = 0. -/
theorem trace_paths (M : Matrix X X ℂ) (F : K → X → X → ℂ)
    (h : ∀ y x, M y x = ∑ g, F g y x) (n : ℕ) :
    (M ^ n).trace = ∑ x, ∑ w, pathWeight F n x x w :=
  Finset.sum_congr rfl fun x _ => power_paths M F h n x x

/-- The assumed expansion contributes (card K)⁻¹ and (χ g)⁻¹ at each step. -/
theorem trace_temporal_links (M S : Matrix X X ℂ) (A : K → X → X) (χ : K → ℂ)
    (h : ∀ y x, M y x = ∑ g, ((Fintype.card K : ℂ)⁻¹ * (χ g)⁻¹) * S y (A g x))
    (n : ℕ) :
    (M ^ n).trace = ∑ x, ∑ w, pathWeight
      (fun g y z => ((Fintype.card K : ℂ)⁻¹ * (χ g)⁻¹) * S y (A g z)) n x x w :=
  trace_paths M (fun g y z => ((Fintype.card K : ℂ)⁻¹ * (χ g)⁻¹) * S y (A g z)) h n

end LabelledPaths
section Graph

variable {V E G : Type*} [Group G]

/-- Vertex transformations act on an oriented edge by the value at its source
and the inverse value at its target. -/
def linkAction (s t : E → V) : (V → G) →* Equiv.Perm (E → G) where
  toFun g := {
    toFun := fun x e => g (s e) * x e * (g (t e))⁻¹
    invFun := fun y e => (g (s e))⁻¹ * y e * g (t e)
    left_inv := by intro x; funext e; simp [mul_assoc]
    right_inv := by intro y; funext e; simp [mul_assoc] }
  map_one' := by ext x e; simp
  map_mul' := by
    intro g h
    ext x e
    simp [_root_.mul_inv_rev, mul_assoc]

theorem linkAction_apply (s t : E → V) (g : V → G) (x : E → G) (e : E) :
    linkAction s t g x e = g (s e) * x e * (g (t e))⁻¹ := rfl

/-- For a diagonally invariant kernel, change frames independently at
each slice and transform the temporal link to preserve the kernel factor. -/
theorem temporal_invariance (s t : E → V) (S : Matrix (E → G) (E → G) ℂ)
    (hS : ∀ (k : V → G) x y, S (linkAction s t k x) (linkAction s t k y) = S x y)
    (g h k : V → G) (x y : E → G) :
    S (linkAction s t k y) (linkAction s t (k * g * h⁻¹) (linkAction s t h x)) =
      S y (linkAction s t g x) := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Equiv.Perm.mul_apply, hS]

def interiorGroup (B : Set V) : Subgroup (V → G) where
  carrier := {g | ∀ v ∈ B, g v = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun hg hh v hv => by rw [Pi.mul_apply, hg v hv, hh v hv, one_mul]
  inv_mem' := fun hg v hv => by rw [Pi.inv_apply, hg v hv, inv_one]

theorem boundary_character (B : Set V) (χ : (V → G) →* ℂ) :
    (∀ g ∈ interiorGroup B, χ g = 1) ↔
      ∀ g h : V → G, Set.EqOn g h B → χ g = χ h := by
  constructor
  · intro ht g h he
    have hu : g * h⁻¹ ∈ interiorGroup B := fun v hv => by
      rw [Pi.mul_apply, Pi.inv_apply, he hv, mul_inv_cancel]
    calc
      χ g = χ (g * h⁻¹ * h) := by rw [inv_mul_cancel_right]
      _ = χ h := by rw [map_mul, ht _ hu, one_mul]
  · intro he g hg
    exact (he g 1 (fun _ hv => hg _ hv)).trans (map_one χ)

end Graph

section SingleEdge

variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- One oriented link with both endpoint transformations summed. Averaging the
action or its inverse gives the same matrix by inversion of the group. -/
def fullEdge : Matrix G G ℂ :=
  Matrix.of fun x y => (Fintype.card (G × G) : ℂ)⁻¹ *
    ∑ g : G × G, if g.1 * x * g.2⁻¹ = y then (1 : ℂ) else 0

/-- With the source fixed, only the target transformation is summed. -/
def sourceFixed : Matrix G G ℂ :=
  Matrix.of fun x y => (Fintype.card G : ℂ)⁻¹ *
    ∑ b : G, if x * b⁻¹ = y then (1 : ℂ) else 0

theorem edge_sum (x y : G) :
    (∑ b : G, if x * b⁻¹ = y then (1 : ℂ) else 0) = 1 := by
  exact (((Equiv.inv G).trans (Equiv.mulLeft x)).sum_comp
    (fun z => if z = y then (1 : ℂ) else 0)).trans
      (Fintype.sum_ite_eq' y (fun _ => (1 : ℂ)))

theorem fullEdge_eq : fullEdge G = sourceFixed G := by
  ext x y
  simp only [fullEdge, sourceFixed, Matrix.of_apply, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type, edge_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem fullEdge_trace : (fullEdge G).trace = 1 := by
  have h : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [fullEdge_eq]
  simp only [Matrix.trace, Matrix.diag_apply, sourceFixed, Matrix.of_apply, edge_sum,
    mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

/-- For the group of order two and S = 1, the trace with one boundary vertex
is still one. Fixing both endpoints leaves just the identity and trace two. -/
theorem order_two_edge :
    let A := Multiplicative (ZMod 2)
    fullEdge A = sourceFixed A ∧ (fullEdge A).trace = 1 ∧
    (1 : Matrix A A ℂ).trace = 2 ∧ fullEdge A ≠ 1 := by
  dsimp only
  have h : (1 : Matrix (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ℂ).trace = 2 := by
    rw [Matrix.trace_one, Fintype.card_multiplicative, ZMod.card]
    norm_num
  refine ⟨fullEdge_eq _, fullEdge_trace _, h, fun he => ?_⟩
  have hh := fullEdge_trace (Multiplicative (ZMod 2))
  rw [he, h] at hh
  norm_num at hh

end SingleEdge

section Transfer

variable {K X : Type*} [Group K] [Fintype X] [DecidableEq X]

def induced (A : K →* Equiv.Perm X) : K →* Matrix X X ℂ where
  toFun g := Matrix.of fun y x => if A g x = y then 1 else 0
  map_one' := by
    ext y x
    simp [Matrix.one_apply, eq_comm]
  map_mul' := by
    intro g h
    ext y x
    simp [Matrix.mul_apply, Equiv.Perm.mul_apply]

variable (A : K →* Equiv.Perm X)

theorem induced_apply (g : K) (y x : X) :
    induced A g y x = if A g x = y then 1 else 0 := rfl

theorem induced_unitary (g : K) : (induced A g)ᴴ = induced A (g⁻¹) := by
  ext i j
  have he : A (g⁻¹) j = i ↔ A g i = j := by
    rw [map_inv, eq_comm]
    exact (A g).eq_symm_apply
  simp only [conjTranspose_apply, induced_apply, he]
  split <;> simp

theorem act_function (g : K) (v : X → ℂ) (y : X) :
    (induced A g *ᵥ v) y = v (A (g⁻¹) y) := by
  have he (x : X) : A g x = y ↔ x = A (g⁻¹) y := by rw [map_inv]; exact (A g).eq_symm_apply.symm
  simp [Matrix.mulVec, dotProduct, induced_apply, he]

theorem kernel_step (g : K) (S : Matrix X X ℂ) (y x : X) :
    (S * induced A g) y x = S y (A g x) := by
  simp [Matrix.mul_apply, induced_apply]

theorem invariant_kernel (S : Matrix X X ℂ) (h : ∀ g, Commute (induced A g) S)
    (g : K) (y x : X) : S (A g y) (A g x) = S y x := by
  rw [← kernel_step A g S (A g y) x, ← (h g).eq]
  simp [Matrix.mul_apply, induced_apply]

variable [Fintype K]

theorem proj_step (χ : K →* ℂ) (S : Matrix X X ℂ) (h : ∀ g, Commute (induced A g) S)
    (y x : X) :
    (proj (induced A) χ * S) y x =
    ∑ g, ((Fintype.card K : ℂ)⁻¹ * (χ g)⁻¹) * S y (A g x) := by
  rw [(proj_commute _ χ S h).eq, proj, Matrix.mul_smul, Matrix.mul_sum]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_smul, kernel_step, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

theorem projected_trace (χ : K →* ℂ) (S : Matrix X X ℂ)
    (h : ∀ g, Commute (induced A g) S) (n : ℕ) :
    ((proj (induced A) χ * S)^n).trace =
      ∑ x, ∑ w, pathWeight (fun g y z =>
        ((Fintype.card K : ℂ)⁻¹ * (χ g)⁻¹) * S y (A g z)) n x x w :=
  trace_temporal_links _ S (fun g => A g) χ (proj_step A χ S h) n

variable (U : K →* Matrix X X ℂ)

theorem trace_difference (H : Subgroup K) [Fintype H] (S : Matrix X X ℂ)
    (h : ∀ g, Commute (U g) S) (n : ℕ) :
    ((proj (U.comp H.subtype) 1 * S)^(n+1)).trace - ((proj U 1 * S)^(n+1)).trace =
      ((proj (U.comp H.subtype) 1 - proj U 1) * S^(n+1)).trace := by
  have hs : ∀ g : H, Commute ((U.comp H.subtype) g) S := fun g => h g
  rw [proj_pow (U.comp H.subtype) 1 S hs n, proj_pow U 1 S h n, Matrix.sub_mul, trace_sub]

theorem nested_range (H : Subgroup K) [Fintype H] :
    LinearMap.range (proj U 1).mulVecLin ≤
      LinearMap.range (proj (U.comp H.subtype) 1).mulVecLin := by
  intro v hv
  rw [proj_mem_range] at hv ⊢
  exact fun g => hv g

/-- The residual operator removes the chosen one-dimensional sectors. -/
def residual (s : Finset (K →* ℂ)) := (1 : Matrix X X ℂ) - ∑ χ ∈ s, proj U χ

theorem trace_split (s : Finset (K →* ℂ)) (S : Matrix X X ℂ)
    (h : ∀ g, Commute (U g) S) (n : ℕ) :
    (S^(n+1)).trace =
      (∑ χ ∈ s, ((proj U χ * S)^(n+1)).trace) + (residual U s * S^(n+1)).trace := by
  simp_rw [proj_pow U _ S h]
  rw [residual, Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul, trace_sub, trace_sum]
  abel

theorem residual_annihilated (s : Finset (K →* ℂ)) {χ : K →* ℂ} (hχ : χ ∈ s) :
    proj U χ * residual U s = 0 := by
  rw [residual, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum,
    Finset.sum_eq_single_of_mem χ hχ (fun ψ _ hn => proj_orthogonal U χ ψ (Ne.symm hn)),
    proj_idem, sub_self]

theorem residual_no_character (s : Finset (K →* ℂ)) {χ : K →* ℂ} (hχ : χ ∈ s)
    (v : X → ℂ) (hv : v ∈ LinearMap.range (residual U s).mulVecLin)
    (he : ∀ g, U g *ᵥ v = χ g • v) : v = 0 := by
  rw [← proj_fixed U χ v he]
  obtain ⟨w, rfl⟩ := hv
  rw [mulVecLin_apply, mulVec_mulVec, residual_annihilated U s hχ, zero_mulVec]

/-- With a supplied regular-character expansion, each summand is
dimension times the normalized trace average weighted by c_i(g⁻¹). -/
theorem regular_trace [DecidableEq K] {ι : Type*} [Fintype ι] (d : ι → ℕ) (c : ι → K → ℂ)
    (hc : ∀ g, ∑ i, (d i : ℂ) * c i g⁻¹ =
      if g = 1 then (Fintype.card K : ℂ) else 0)
    (S : Matrix X X ℂ) :
    S.trace = ∑ i, (d i : ℂ) * ((Fintype.card K : ℂ)⁻¹ *
      ∑ g, c i g⁻¹ * (U g * S).trace) := by
  have hn : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have ht (g : K) : (∑ i, (d i : ℂ) * ((Fintype.card K : ℂ)⁻¹ *
      (c i g⁻¹ * (U g * S).trace))) =
      (Fintype.card K : ℂ)⁻¹ * ((∑ i, (d i : ℂ) * c i g⁻¹) * (U g * S).trace) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [ht, hc]
  simp [hn]

end Transfer

def proj_mem_range_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.proj_mem_range"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def proj_hermitian_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.proj_hermitian"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def proj_idem_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.proj_idem"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def induced_unitary_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.induced_unitary"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def proj_pow_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.proj_pow"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def projected_trace_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.projected_trace"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def temporal_invariance_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.temporal_invariance"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def trace_split_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.trace_split"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def regular_trace_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.regular_trace"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def nested_range_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.nested_range"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def trace_difference_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.trace_difference"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def order_two_edge_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.order_two_edge"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 144
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def boundary_character_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_113.boundary_character"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 164
    lineEnd := 166
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩
end LeanHEP.Topics.StrongCP.Extensions.T001_113
