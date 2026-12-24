import Mathlib.Basic.ExistsUnique
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedBlockRetention

/-! One row for every retained block, and every named required output.
At a fixed exogenous state the row equations have a unique assignment
of retained outputs exactly when the original event occurs. -/
namespace CtfLean.PAGUnnestedRetainedRows

open WorldTerms PAGUnnestedNamedRefinement PAGUnnestedBlockRetention
open PAGParallelSharedBlocks (Available Blocks resolveInput)
open PAGOneValueFeasibility (OneValue)

universe e
variable {V : Type} {Value : V → Type} {n : Nat} {Exo : Type e}
variable {plan : WorldPlan Value n} {B : V → Type} {graph : Graph V}
variable {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B} {possible : V → V → Prop}

abbrev Outputs (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B) (possible : V → V → Prop) :=
  (x : V) → (b : B x) → Retained atoms blocks possible x b → Value x

theorem outputs_same_block (values : Outputs atoms blocks possible) {x : V} {b c : B x}
    (same : b = c) (kept : Retained atoms blocks possible x b) (other : Retained atoms blocks possible x c) :
    values x b kept = values x c other := by
  cases same
  rfl

noncomputable def rowInput (values : Outputs atoms blocks possible) {x p : V} (copy : Available plan x)
    (kept : Retained atoms blocks possible x (blocks x copy)) (edge : possible p x) : Value p :=
  match found : inputSignature atoms blocks copy.val p with
  | .inl a => a
  | .inr b => values p b (.freeInput copy kept edge found)

theorem row_input_named (values : Outputs atoms blocks possible) {x p : V} (copy : Available plan x)
    (kept : Retained atoms blocks possible x (blocks x copy)) (edge : possible p x)
    {a : Value p} (named : inputSignature atoms blocks copy.val p = .inl a) :
    rowInput values copy kept edge = a := by
  unfold rowInput
  split
  · rename_i value found
    exact Sum.inl.inj (found.symm.trans named)
  · rename_i b found
    rw [named] at found
    cases found

theorem row_input_free (values : Outputs atoms blocks possible) {x p : V} (copy : Available plan x)
    (kept : Retained atoms blocks possible x (blocks x copy)) (edge : possible p x)
    {b : B p} (free : inputSignature atoms blocks copy.val p = .inr b) :
    rowInput values copy kept edge = values p b (.freeInput copy kept edge free) := by
  unfold rowInput
  split
  · rename_i a found
    rw [free] at found
    cases found
  · rename_i other found
    exact outputs_same_block values (Sum.inr.inj (found.symm.trans free)) _ _

theorem row_inputs_agree (values : Outputs atoms blocks possible) {x p : V}
    (a b : Available plan x)
    (left : Retained atoms blocks possible x (blocks x a))
    (right : Retained atoms blocks possible x (blocks x b)) (edge : possible p x)
    (same : inputSignature atoms blocks a.val p = inputSignature atoms blocks b.val p) :
    rowInput values a left edge = rowInput values b right edge := by
  cases label : inputSignature atoms blocks a.val p with
  | inl named => rw [row_input_named values a left edge label,
      row_input_named values b right edge (same.symm.trans label)]
  | inr free => rw [row_input_free values a left edge label,
      row_input_free values b right edge (same.symm.trans label)]

private theorem representative_kept {x : V} {b : B x} (kept : Retained atoms blocks possible x b) :
    Retained atoms blocks possible x (blocks x (representative kept)) :=
  (representative_block kept).symm ▸ kept

structure Rows (model : Model Value Exo graph) (state : Exo)
    (restricts : ∀ p x, graph.parent p x → possible p x)
    (values : Outputs atoms blocks possible) : Prop where
  named : ∀ x b (kept : Retained atoms blocks possible x b) a,
    outputLabel atoms blocks x b = .inl a → values x b kept = a
  mechanism : ∀ x b (kept : Retained atoms blocks possible x b),
    values x b kept = model.mechanism x state (fun p edge =>
      rowInput values (representative kept) (representative_kept kept) (restricts p x edge))

noncomputable def actualOutputs (model : Model Value Exo graph) (state : Exo) :
    Outputs atoms blocks possible :=
  fun x _ kept => response model state plan (representative kept).val x

theorem original_event_satisfies_rows (model : Model Value Exo graph) (state : Exo)
    (restricts : ∀ p x, graph.parent p x → possible p x)
    (stable : StableSignatures atoms blocks possible)
    (event : worldEventHolds (response model state plan) atoms) :
    Rows model state restricts (actualOutputs (atoms := atoms) (blocks := blocks) (possible := possible) model state) := by
  let values : Outputs atoms blocks possible := actualOutputs model state
  constructor
  · intro x b kept a hasName
    have named : outputLabel atoms blocks x (blocks x (representative kept)) = .inl a :=
      (representative_block kept).symm ▸ hasName
    exact named_output_response model state (same_block_under_event model state stable restricts event)
      event (representative kept) named
  · intro x b kept
    change response model state plan (representative kept).val x = _
    rw [response_unassigned model state (representative kept)]
    apply congrArg (model.mechanism x state)
    funext p edge
    let copy := representative kept
    let included := representative_kept kept
    let arc := restricts p x edge
    change response model state plan copy.val p = rowInput values copy included arc
    cases found : inputSignature atoms blocks copy.val p with
    | inl a =>
      rw [row_input_named values copy included arc found]
      exact named_input_response model state (same_block_under_event model state stable restricts event) event found
    | inr free =>
      rw [row_input_free values copy included arc found]
      obtain ⟨source,origin,same⟩ := free_input_provenance found
      let parentKept : Retained atoms blocks possible p free := .freeInput copy included arc found
      exact (response_from_copy model state origin).trans
        (same_block_under_event model state stable restricts event source (representative parentKept)
          (same.trans (representative_block parentKept).symm))

private theorem read_input_from_rows (model : Model Value Exo graph) (state : Exo)
    (restricts : ∀ p x, graph.parent p x → possible p x) (values : Outputs atoms blocks possible)
    (rows : Rows model state restricts values)
    {x p : V} (copy : Available plan x) (kept : Retained atoms blocks possible x (blocks x copy))
    (edge : possible p x)
    (earlier : ∀ parent : Available plan p, ∀ included : Retained atoms blocks possible p (blocks p parent),
      response model state plan parent.val p = values p (blocks p parent) included) :
    response model state plan copy.val p = rowInput values copy kept edge := by
  cases origin : resolveInput plan copy.val p with
  | inl a =>
    have named : inputSignature atoms blocks copy.val p = .inl a := by simp only [inputSignature,origin]
    rw [row_input_named values copy kept edge named]
    exact response_hard model state origin
  | inr parent =>
    let included := natural_parent_retained copy parent kept edge origin
    have parentResponse := (response_from_copy model state origin).trans (earlier parent included)
    cases tagged : outputLabel atoms blocks p (blocks p parent) with
    | inl a =>
      have named : inputSignature atoms blocks copy.val p = .inl a := by
        simp only [inputSignature,origin,tagged]
      rw [row_input_named values copy kept edge named]
      exact parentResponse.trans (rows.named p (blocks p parent) included a tagged)
    | inr b =>
      have free : inputSignature atoms blocks copy.val p = .inr b := by
        simp only [inputSignature,origin,tagged]
      rw [row_input_free values copy kept edge free]
      exact parentResponse.trans (outputs_same_block values (free_output_identity tagged).1 _ _)

theorem rows_give_actual_outputs (model : Model Value Exo graph) (state : Exo)
    (restricts : ∀ p x, graph.parent p x → possible p x)
    (stable : StableSignatures atoms blocks possible) (values : Outputs atoms blocks possible)
    (rows : Rows model state restricts values) {x : V} (copy : Available plan x)
    (kept : Retained atoms blocks possible x (blocks x copy)) :
    response model state plan copy.val x = values x (blocks x copy) kept := by
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction (C := fun x =>
    ∀ copy : Available plan x, ∀ kept : Retained atoms blocks possible x (blocks x copy),
      response model state plan copy.val x = values x (blocks x copy) kept) x ?_ copy kept
  intro x earlier current kept
  rw [response_unassigned model state current,rows.mechanism x (blocks x current) kept]
  apply congrArg (model.mechanism x state)
  funext p edge
  let arc := restricts p x edge
  have original := read_input_from_rows model state restricts values rows current kept arc
    (earlier p (graph.parentBefore edge))
  have same := stable x current (representative kept) (representative_block kept).symm p arc
  exact original.trans (row_inputs_agree values current (representative kept)
    kept (representative_kept kept) arc same)

theorem original_event_iff_unique_retained_rows (model : Model Value Exo graph) (state : Exo)
    (restricts : ∀ p x, graph.parent p x → possible p x)
    (stable : StableSignatures atoms blocks possible) (one : OneValue atoms)
    (untouched : ∀ atom ∈ atoms, plan atom.world atom.var = .unassigned) :
    worldEventHolds (response model state plan) atoms ↔
      ∃! values : Outputs atoms blocks possible, Rows model state restricts values := by
  constructor
  · intro event
    refine ⟨actualOutputs model state,original_event_satisfies_rows model state restricts stable event,?_⟩
    intro values rows
    funext x b kept
    have represents := rows_give_actual_outputs model state restricts stable values rows
      (representative kept) (representative_kept kept)
    exact (outputs_same_block values (representative_block kept) (representative_kept kept) kept).symm.trans
      represents.symm
  · rintro ⟨values,rows,_⟩ atom member
    obtain ⟨world,x,a⟩ := atom
    let copy : Available plan x := ⟨world,untouched ⟨world,x,a⟩ member⟩
    let kept : Retained atoms blocks possible x (blocks x copy) := original_atom_retained copy member
    have named := queried_output_named atoms one blocks x copy a member
    exact (rows_give_actual_outputs model state restricts stable values rows copy kept).trans
      (rows.named x (blocks x copy) kept a named)

theorem hard_event_iff_unique_retained_rows (model : Model Value Exo graph) (state : Exo)
    (worlds : Fin n → HardIntervention Value) (atoms : List (WorldAtom Value n))
    (blocks : Blocks (hardPlan worlds) B) (possible : V → V → Prop)
    (restricts : ∀ p x, graph.parent p x → possible p x)
    (stable : StableSignatures atoms blocks possible) (one : OneValue atoms)
    (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none) :
    worldEventHolds (runWorld (runHard model state) (hardPlan worlds)) atoms ↔
      ∃! values : Outputs atoms blocks possible, Rows model state restricts values := by
  have responses : response model state (hardPlan worlds) =
      runWorld (runHard model state) (hardPlan worlds) := by
    funext world x
    exact response_eq_runWorld model state (hardPlan worlds) world x
  rw [← responses]
  exact original_event_iff_unique_retained_rows model state restricts stable one
    (fun atom member => hard_plan_unassigned (untouched atom member))

#print axioms original_event_satisfies_rows
#print axioms rows_give_actual_outputs
#print axioms hard_event_iff_unique_retained_rows

end CtfLean.PAGUnnestedRetainedRows
