import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_09
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The two-point function of a time-reflection-odd insertion

We work conditionally with a Euclidean kernel in the pinned field system. Its
one-word reflection inequality pairs the reflected insertion with the original
insertion. For an odd insertion, multilinearity changes the sign when the
same field is used in both slots. Inequalities in the complex order include
reality. All positions used in the sign results are separated.
-/

namespace LeanHEP.Topics.ContinuumQCD.ReflectionOdd

open YM YM.Massive YM.Massive.Fields MeasureTheory Set
open scoped ComplexOrder

variable {F : Fields} {S : F.Kernel} {v : F.W}

theorem neg_first (B : MultilinearMap ℂ (fun _ : Fin 2 => F.W) ℂ) (v : F.W) :
    B ![-v, v] = -B ![v, v] := by
  have upd (w : F.W) : Function.update (![v,v] : Fin 2 → F.W) 0 w = ![w,v] := by
    funext i
    fin_cases i <;> simp
  simpa only [upd] using B.map_update_neg ![v,v] 0 v

/-- The singleton word in the positive half-space gives the sign at a reflected pair. -/
theorem reflected_nonpos (h : Euclidean S) (hv : F.adj timeAxis v = -v)
    (x : E4) (hx : 0 < x timeAxis) :
    S 2 (points ![Ortho.move (Signed.reflect timeAxis) x, x]) ![v,v] ≤ 0 := by
  have hp : positive (F := F) [(x,v)] timeAxis := by
    refine ⟨fun (i j : Fin 1) _ => Subsingleton.elim i j, ?_⟩
    simpa using hx
  have hg := h.rp timeAxis 1 (fun _ => [(x,v)]) (fun _ => hp) (fun _ => 1)
  simp only [gram, Fin.sum_univ_one, star_one, one_mul, mul_one] at hg
  have he : pointMoment S (reflect timeAxis [(x,v)] ++ [(x,v)]) =
      S 2 (points ![Ortho.move (Signed.reflect timeAxis) x, x]) ![F.adj timeAxis v,v] := by
    apply congrArg₂ (fun (p : Points 2) (u : Fin 2 → F.W) => S 2 p u)
    · apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
  rw [he, hv, neg_first] at hg
  exact neg_nonneg.mp hg

theorem pair_conf {x y : E4} (hxy : x ≠ y) : points ![x,y] ∈ conf 2 := by
  rw [ContactMass.mem_conf_two_iff, sub_ne_zero]
  exact hxy

theorem time_ne_zero {r : ℝ} (hr : 0 < r) : r • basis timeAxis ≠ 0 := by
  intro hz
  have he := congrArg (fun x : E4 => x timeAxis) hz
  simp [hr.ne'] at he

/-- Translation of a reflected pair gives the sign at any base point and
any strictly positive displacement along the time axis. -/
theorem time_nonpos (h : Euclidean S) (hv : F.adj timeAxis v = -v)
    (z : E4) {r : ℝ} (hr : 0 < r) :
    S 2 (points ![z, z + r • basis timeAxis]) ![v,v] ≤ 0 := by
  let x := (r / 2) • basis timeAxis
  have hx : 0 < x timeAxis := by simpa [x] using half_pos hr
  have hm : Ortho.move (Signed.reflect timeAxis) x = -x := by
    apply PiLp.ext
    intro i
    by_cases hi : i = timeAxis <;> simp [x, hi]
  have hne : -x ≠ x := by
    intro he
    have hc := congrArg (fun p : E4 => p timeAxis) he
    change -(x timeAxis) = x timeAxis at hc
    linarith
  have hsign := reflected_nonpos h hv x hx
  rw [hm] at hsign
  have ht := h.translation 2 _ (pair_conf hne) (z + x) ![v,v]
  have hxx : x + x = r • basis timeAxis := by
    rw [← add_smul, add_halves]
  have he : (points fun i => points ![-x,x] i + (z + x)) =
      points ![z,z + r • basis timeAxis] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [← hxx, add_comm, add_left_comm]
  rw [he] at ht
  exact ht.le.trans hsign

/-- Faithfulness supplies a strictly negative value at some positive time
separation for every nonzero odd insertion. -/
theorem exists_time_neg (h : Euclidean S) (hv : F.adj timeAxis v = -v) (hn : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ S 2 (points ![0,r • basis timeAxis]) ![v,v] < 0 := by
  obtain ⟨r, hr, hs⟩ := h.faithful v hn
  rw [hv, neg_first] at hs
  exact ⟨r, hr, neg_pos.mp hs⟩

/-- Proper rotations transport both insertions together with the points. For a
rotation fixing the insertion this gives a sign for the original channel. -/
theorem rotated_nonpos (h : Euclidean S) (hv : F.adj timeAxis v = -v)
    (p : EuPin) (hp : p.IsRotation) (z : E4) {r : ℝ} (hr : 0 < r) :
    S 2 (points ![Ortho.move p.coord z, Ortho.move p.coord (z + r • basis timeAxis)])
      ![F.action p v, F.action p v] ≤ 0 := by
  have hne : z ≠ z + r • basis timeAxis := by
    simpa using (time_ne_zero hr)
  have he := h.rotation 2 _ (pair_conf hne) p hp ![v,v]
  have hpos : (points fun i => Ortho.move p.coord (points ![z,z + r • basis timeAxis] i)) =
      points ![Ortho.move p.coord z, Ortho.move p.coord (z + r • basis timeAxis)] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have hfield : F.action p ∘ ![v,v] = ![F.action p v,F.action p v] := by
    funext i
    fin_cases i <;> rfl
  rw [hpos, hfield] at he
  rw [he]
  exact time_nonpos h hv z hr

/-- A nonzero odd channel cannot give an almost everywhere nonnegative
Lebesgue density on punctured space. This tests the density interpretation
of the positive measure in T002-09, without assigning a value at contact. -/
theorem not_ae_nonneg (h : Euclidean S) (hv : F.adj timeAxis v = -v) (hn : v ≠ 0) :
    ¬ ∀ᵐ x ∂(volume.restrict ContactMass.punctured),
      0 ≤ (S 2 (points ![0,x]) ![v,v]).re := by
  intro hae
  let f := fun x : E4 => (S 2 (points ![0,x]) ![v,v]).re
  have hu : IsOpen ContactMass.punctured := isClosed_singleton.isOpen_compl
  have hc : Continuous (fun x : E4 => points ![0,x]) := by
    unfold points
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> first | exact continuous_const | exact continuous_id
  have hf : ContinuousOn f ContactMass.punctured := by
    apply Complex.continuous_re.comp_continuousOn
    apply (h.smooth 2 ![v,v]).continuousOn.comp hc.continuousOn
    intro x hx
    exact pair_conf (Ne.symm (show x ≠ 0 from hx))
  have hEq : (fun x => max 0 (f x)) =ᵐ[volume.restrict ContactMass.punctured] f :=
    hae.mono fun _ hx => max_eq_right hx
  have he := Measure.eqOn_open_of_ae_eq hEq hu (continuousOn_const.sup hf) hf
  obtain ⟨r, hr, hs⟩ := exists_time_neg h hv hn
  have hge := (le_max_left 0 (f (r • basis timeAxis))).trans_eq (he (time_ne_zero hr))
  exact (Complex.lt_def.mp hs).1.not_ge hge

/-- Source coordinates of the Euclidean axioms used for the sign and density results. -/
def sources : LeanProvenance where
  localDecl := ``not_ae_nonneg
  sources := [
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.rp },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.faithful },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.translation },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.rotation },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.smooth },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.gram },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.reflect },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.positive },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.pointMoment },
    { moduleName := `YM.Space.Orthogonal, declaration := ``Signed.mirrored }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.ReflectionOdd
