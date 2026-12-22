import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.OutcomeBoundary
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.AugmentedSeparation

/-!
# Adjustment subsets and the outcome component used in sufficiency

Checks the first comparison's graph validity and the exclusion of omitted
Runge vertices from the outcome component. All definitions use the
observed graph and its actual causal-root proper-backdoor graph.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open CtfLean.MSeparation
open NPAdjustment.HiddenTerminalCuts

variable {V : Type} {g : Diagram V} {a y : V}

def Added (g : Diagram V) (a y : V) (z : V → Prop) (v : V) : Prop :=
  Runge g a y v ∧ ¬ z v ∧ MSeparated g z a v

def Enlarged (g : Diagram V) (a y : V) (z : V → Prop) : V → Prop :=
  Union z (Added g a y z)

def Shared (g : Diagram V) (a y : V) (z : V → Prop) (v : V) : Prop :=
  Runge g a y v ∧ Enlarged g a y z v

def Removed (g : Diagram V) (a y : V) (z : V → Prop) : V → Prop :=
  Difference z (Runge g a y)

theorem ancestor_closure_lift {h : Diagram V} {s t p q : V} {left right : V → Prop}
    (into : ∀ x, (x = s ∨ x = t ∨ left x) → AncestorClosure h p q right x) :
    Subset (AncestorClosure h s t left) (AncestorClosure h p q right) := by
  intro v within
  obtain ⟨anchor, hanchor, toAnchor⟩ := within
  obtain ⟨new, hnew, continuation⟩ := into anchor hanchor
  exact ⟨new, hnew, ancestor_trans toAnchor continuation⟩

theorem reachable_augment_vertex {h : Diagram V} {within blocked : V → Prop} {s t : V}
    (start : within s) (reaches : Reach (avoiding (augment h within) blocked) s t) : within t := by
  induction reaches with
  | refl => exact start
  | step _ direction _ =>
      exact direction.elim (fun e => e.2.2.2.1) (fun e => e.2.2.1)

theorem reach_in_larger_ancestor_graph {h : Diagram V}
    {old new blocked : V → Prop} {s t : V}
    (inc : Subset old new) (walk : Reach (avoiding (augment h old) blocked) s t) :
    Reach (avoiding (augment h new) blocked) s t := by
  apply Reach.inclusion _ walk
  intro x z edge
  exact ⟨edge.1, edge.2.1, augment_mono inc edge.2.2⟩

theorem enlarged_eligible {rank : V → Nat} (ordering : Ranking g rank)
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v) :
    ∀ v, Enlarged g a y z v → Eligible g a y v := by
  intro v joined
  exact joined.elim (fun h => zAllowed v h) (fun h => runge_is_eligible ordering h.1)

/-- Adding all treatment-separated Runge vertices gives a valid set.
The graph proof applies weak union after proper-backdoor transfer. -/
theorem enlarged_backdoor_valid {rank : V → Nat} (ordering : Ranking g rank)
    (different : a ≠ y) (causal : Ancestor g.directed a y)
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y) :
    MSeparated (backdoor g a (CausalRoot g a y)) (Enlarged g a y z) a y := by
  let h := backdoor g a (CausalRoot g a y)
  let add := Added g a y z
  let targets := Union add (One y)
  have yRoot := y_in_causal_roots different causal
  have yNotZ : ¬ z y := fun hy => (zAllowed y hy).2 y yRoot (.refl y)
  have yNotAdd : ¬ add y := fun hy =>
    (runge_is_eligible ordering hy.1).2 y yRoot (.refl y)
  have sourceOutside : ¬ targets a := by
    intro w
    rcases w with added | eq
    · exact (runge_is_eligible ordering added.1).1 rfl
    · exact different eq
  have disjoint : ∀ q, targets q → ¬ z q := by
    intro q appears
    rcases appears with added | eq
    · exact added.2.1
    · change q = y at eq
      exact eq.symm ▸ yNotZ
  have separated : SetSeparated h a targets z := by
    intro q hq
    rcases hq with addQ | eq
    · intro linked
      exact addQ.2.2
        ((treatment_mconnected_iff_backdoor (fun v hv => (zAllowed v hv).2)
          (runge_is_eligible ordering addQ.1).2).mpr linked)
    · change q = y at eq
      subst q
      exact zValid
  have sep := graphical_weak_union sourceOutside disjoint separated (show targets y from .inr rfl)
  have hcond : CutOne (Union z targets) y = Enlarged g a y z := by
    funext q
    apply propext
    constructor
    · rintro ⟨before, notY⟩
      rcases before with hz | added | eq
      · exact .inl hz
      · exact .inr added
      · exact (notY eq).elim
    · rintro (hz | added)
      · exact ⟨.inl hz, fun eq => yNotZ (eq ▸ hz)⟩
      · exact ⟨.inr (.inl added), fun eq => yNotAdd (eq ▸ added)⟩
  rw [hcond] at sep
  exact sep

/-- Exclusion of an omitted Runge vertex from the outcome-side component. -/
theorem omitted_runge_outside_outcome_component {rank : V → Nat} (ordering : Ranking g rank)
    (different : a ≠ y) (causal : Ancestor g.directed a y)
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y)
    {q : V} (inRunge : Runge g a y q) (omitted : ¬ Enlarged g a y z q) :
    ¬ Reach (avoiding (augment (backdoor g a (CausalRoot g a y))
      (AncestorClosure (backdoor g a (CausalRoot g a y)) a y (Enlarged g a y z)))
      (Enlarged g a y z)) y q := by
  intro reaches
  let h := backdoor g a (CausalRoot g a y)
  let plus := Enlarged g a y z
  let within := AncestorClosure h a y plus
  have aug := augmented_characterization h
  have plusAllowed := enlarged_eligible ordering zAllowed
  have plusValid := enlarged_backdoor_valid ordering different causal zAllowed zValid
  have qEligible := runge_is_eligible ordering inRunge
  have noA : ¬ plus a := fun m => (plusAllowed a m).1 rfl
  have noY : ¬ plus y := fun m => (plusAllowed y m).2 y (y_in_causal_roots different causal) (.refl y)
  have yWithin : within y := ⟨y, .inr (.inl rfl), .refl y⟩
  have qWithin := reachable_augment_vertex yWithin reaches
  have qSeparated : MSeparated g plus a q := by
    intro link
    have linkH := (treatment_mconnected_iff_backdoor (fun v hv => (plusAllowed v hv).2)
      qEligible.2).mp link
    have small := (aug a q plus qEligible.1.symm noA omitted).mp linkH
    have fromA : Reach (avoiding (augment h within) plus) a q :=
      reach_in_larger_ancestor_graph (ancestor_closure_lift (by
        intro v seed
        rcases seed with atA | atQ | inPlus
        · exact ⟨v, .inl atA, .refl v⟩
        · exact atQ.symm ▸ qWithin
        · exact ⟨v, .inr (.inr inPlus), .refl v⟩)) small
    exact plusValid ((aug a y plus different noA noY).mpr (fromA.append reaches.reverse))
  have addSeparated : SetSeparated g a (Added g a y z) z := fun _ hv => hv.2.2
  have qSepSet : SetSeparated g a (One q) plus := by
    intro w eq
    change w = q at eq
    exact eq.symm ▸ qSeparated
  have addNoA : ¬ Added g a y z a := fun hv => (runge_is_eligible ordering hv.1).1 rfl
  have sep := graphical_contraction addNoA addSeparated qSepSet
  exact omitted (.inr ⟨inRunge, fun hv => omitted (.inl hv), sep q (.inr rfl)⟩)

/-- If an additional eligible vertex is already in the ancestor graph,
adding it only removes more augmented vertices and preserves validity. -/
theorem add_within_valid {rank : V → Nat} (_order : Ranking g rank)
    (different : a ≠ y) (causal : Ancestor g.directed a y)
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y)
    {q : V} (qAllowed : Eligible g a y q)
    (qWithin : AncestorClosure (backdoor g a (CausalRoot g a y)) a y z q) :
    MSeparated (backdoor g a (CausalRoot g a y)) (Union z (One q)) a y := by
  intro link
  let h := backdoor g a (CausalRoot g a y)
  let aug := augmented_characterization h
  let big := Union z (One q)
  have allAllowed : ∀ v, big v → Eligible g a y v := by
    intro v hv
    rcases hv with hz | eq
    · exact zAllowed v hz
    · change v = q at eq
      exact eq.symm ▸ qAllowed
  have yRoot := y_in_causal_roots different causal
  have noA : ¬ big a := fun h => (allAllowed a h).1 rfl
  have noY : ¬ big y := fun h => (allAllowed y h).2 y yRoot (.refl y)
  have tooBig := (aug a y big different noA noY).mp link
  have inOld : Reach (avoiding (augment h (AncestorClosure h a y z)) z) a y := by
    apply Reach.inclusion _ tooBig
    intro s t edge
    have closure : Subset (AncestorClosure h a y big) (AncestorClosure h a y z) := by
      apply ancestor_closure_lift
      intro v hv
      rcases hv with atA | atY | hz | eq
      · exact ⟨v, .inl atA, .refl v⟩
      · exact ⟨v, .inr (.inl atY), .refl v⟩
      · exact ⟨v, .inr (.inr hz), .refl v⟩
      · change v = q at eq
        exact eq.symm ▸ qWithin
    exact ⟨fun hs => edge.1 (.inl hs), fun ht => edge.2.1 (.inl ht),
      augment_mono closure edge.2.2⟩
  exact zValid ((aug a y z different (fun hv => noA (.inl hv)) (fun hv => noY (.inl hv))).mpr inOld)

#print axioms enlarged_backdoor_valid
#print axioms omitted_runge_outside_outcome_component
#print axioms add_within_valid

end NPAdjustment.ConditionII
