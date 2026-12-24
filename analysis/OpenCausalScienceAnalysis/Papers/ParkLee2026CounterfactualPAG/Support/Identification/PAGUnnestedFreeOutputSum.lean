import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedRetainedRows
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! Sum exactly the retained free outputs. Named blocks retain their rows
but can be filled by their original queried values. -/
namespace CtfLean.PAGUnnestedFreeOutputSum

open WorldTerms PAGUnnestedNamedRefinement PAGUnnestedBlockRetention PAGUnnestedRetainedRows
open PAGParallelSharedBlocks (Available Blocks)
open PAGOneValueFeasibility (OneValue)
open scoped BigOperators

universe e
variable {V : Type} {Value : V → Type} {n : Nat} {Exo : Type e}
variable {plan : WorldPlan Value n} {B : V → Type} {graph : Graph V}
variable {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B} {possible : V → V → Prop}

def FreeCoordinate (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B) (possible : V → V → Prop)
    (x : V) :=
  {b : B x // Retained atoms blocks possible x b ∧ outputLabel atoms blocks x b = .inr b}

abbrev FreeValues (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B) (possible : V → V → Prop) :=
  (x : V) → FreeCoordinate atoms blocks possible x → Value x

noncomputable def complete (free : FreeValues atoms blocks possible) : Outputs atoms blocks possible :=
  fun x b kept =>
    match found : outputLabel atoms blocks x b with
    | .inl a => a
    | .inr _ => free x ⟨b,kept,found.trans (congrArg Sum.inr (free_output_identity found).1.symm)⟩

private theorem complete_named (free : FreeValues atoms blocks possible) {x : V} {b : B x}
    (kept : Retained atoms blocks possible x b) {a : Value x} (named : outputLabel atoms blocks x b = .inl a) :
    complete free x b kept = a := by
  unfold complete
  split
  · rename_i value found
    exact Sum.inl.inj (found.symm.trans named)
  · rename_i c found
    rw [named] at found
    cases found

private theorem complete_free (free : FreeValues atoms blocks possible) {x : V} {b : B x}
    (kept : Retained atoms blocks possible x b) (unlabelled : outputLabel atoms blocks x b = .inr b) :
    complete free x b kept = free x ⟨b,kept,unlabelled⟩ := by
  unfold complete
  split
  · rename_i a found
    rw [unlabelled] at found
    cases found
  · rfl

def restrict (values : Outputs atoms blocks possible) : FreeValues atoms blocks possible :=
  fun x b => values x b.val b.property.1

theorem restrict_complete (free : FreeValues atoms blocks possible) : restrict (complete free) = free := by
  funext x b
  obtain ⟨block,kept,unlabelled⟩ := b
  exact complete_free free kept unlabelled

theorem complete_restrict {model : Model Value Exo graph} {state : Exo}
    {inside : ∀ p x, graph.parent p x → possible p x}
    {values : Outputs atoms blocks possible} (rows : Rows model state inside values) :
    complete (restrict values) = values := by
  funext x b kept
  cases found : outputLabel atoms blocks x b with
  | inl a =>
    exact (complete_named (restrict values) kept found).trans (rows.named x b kept a found).symm
  | inr c =>
    have free : outputLabel atoms blocks x b = .inr b :=
      found.trans (congrArg Sum.inr (free_output_identity found).1.symm)
    exact complete_free (restrict values) kept free

private theorem rows_unique {model : Model Value Exo graph} {state : Exo}
    {inside : ∀ p x, graph.parent p x → possible p x}
    (stable : StableSignatures atoms blocks possible) {first second : Outputs atoms blocks possible}
    (a : Rows model state inside first) (b : Rows model state inside second) : first = second := by
  funext x label kept
  let copy := representative kept
  have same : blocks x copy = label := representative_block kept
  have included : Retained atoms blocks possible x (blocks x copy) := same.symm ▸ kept
  have va := (rows_give_actual_outputs model state inside stable first a copy included).trans
    (outputs_same_block first same included kept)
  have vb := (rows_give_actual_outputs model state inside stable second b copy included).trans
    (outputs_same_block second same included kept)
  exact va.symm.trans vb

theorem event_iff_free_rows (model : Model Value Exo graph) (state : Exo)
    (inside : ∀ p x, graph.parent p x → possible p x)
    (stable : StableSignatures atoms blocks possible) (one : OneValue atoms)
    (untouched : ∀ atom ∈ atoms, plan atom.world atom.var = .unassigned) :
    worldEventHolds (runWorld (runHard model state) plan) atoms ↔
      ∃ free : FreeValues atoms blocks possible, Rows model state inside (complete free) := by
  have eq : response model state plan = runWorld (runHard model state) plan := by
    funext world x
    exact response_eq_runWorld model state plan world x
  rw [← eq,original_event_iff_unique_retained_rows model state inside stable one untouched]
  constructor
  · rintro ⟨values,found,_⟩
    exact ⟨restrict values,by rw [complete_restrict found]; exact found⟩
  · rintro ⟨free,found⟩
    exact ⟨complete free,found,fun _ later => rows_unique stable later found⟩

private theorem free_rows_at_most_one {model : Model Value Exo graph} {state : Exo}
    {inside : ∀ p x, graph.parent p x → possible p x}
    (stable : StableSignatures atoms blocks possible) {first second : FreeValues atoms blocks possible}
    (a : Rows model state inside (complete first)) (b : Rows model state inside (complete second)) :
    first = second := by
  have equal := congrArg restrict (rows_unique stable a b)
  simpa only [restrict_complete] using equal

noncomputable instance finiteFreeCoordinate (x : V) : Fintype (FreeCoordinate atoms blocks possible x) := by
  classical
  let pick (c : FreeCoordinate atoms blocks possible x) : Fin n := (representative c.property.1).val
  have injective : Function.Injective pick := by
    intro a b same
    have sameCopy : representative a.property.1 = representative b.property.1 := Subtype.ext same
    apply Subtype.ext
    exact (representative_block a.property.1).symm.trans
      ((congrArg (blocks x) sameCopy).trans (representative_block b.property.1))
  exact Fintype.ofInjective pick injective

open scoped Classical in
theorem original_indicator_eq_sum_of_free_rows [Fintype V] [∀ x, Fintype (Value x)]
    (model : Model Value Exo graph) (state : Exo)
    (inside : ∀ p x, graph.parent p x → possible p x)
    (stable : StableSignatures atoms blocks possible) (one : OneValue atoms)
    (untouched : ∀ atom ∈ atoms, plan atom.world atom.var = .unassigned) :
    let original := worldEventHolds (runWorld (runHard model state) plan) atoms
    (if original then (1 : Nat) else 0) =
      ∑ free : FreeValues atoms blocks possible, if Rows model state inside (complete free) then 1 else 0 := by
  classical
  dsimp only
  have identity := event_iff_free_rows model state inside stable one untouched
  by_cases event : worldEventHolds (runWorld (runHard model state) plan) atoms
  · obtain ⟨free,solved⟩ := identity.mp event
    rw [ite_eq_left event,Finset.sum_eq_single free]
    · simp only [ite_eq_left solved]
    · intro other _ unequal
      have notSolved : ¬ Rows model state inside (complete other) :=
        fun rows => unequal (free_rows_at_most_one stable rows solved)
      simp only [ite_eq_right notSolved]
    · simp
  · rw [ite_eq_right event]
    symm
    apply Finset.sum_eq_zero
    intro free _
    have none : ¬ Rows model state inside (complete free) := fun rows => event (identity.mpr ⟨free,rows⟩)
    simp only [ite_eq_right none]

#print axioms event_iff_free_rows
#print axioms original_indicator_eq_sum_of_free_rows

end CtfLean.PAGUnnestedFreeOutputSum
