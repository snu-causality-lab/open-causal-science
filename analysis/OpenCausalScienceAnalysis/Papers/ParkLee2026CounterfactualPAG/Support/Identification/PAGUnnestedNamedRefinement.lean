import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelRefinement
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGOneValue

/-! The common response blocks for the one-value hard-world branch in
Appendix G, Common response blocks. A queried block provisionally supplies
its named value to possible-parent slots. That signature may agree with
a hard constant, while the queried block and its defining atom remain
available. Semantic agreement uses the actual diagram's directed rank. -/
namespace CtfLean.PAGUnnestedNamedRefinement

open WorldTerms PAGParallelSharedBlocks
open PAGParallelRefinement (RoundLabel)
open PAGOneValueFeasibility (OneValue)

universe v e
variable {V : Type} {Value : V → Type v} {n : Nat} {Exo : Type e}
variable {graph : Graph V} {plan : WorldPlan Value n} {B : V → Type v}

def hardPlan (worlds : Fin n → HardIntervention Value) : WorldPlan Value n :=
  fun world x => match worlds world x with
    | none => .unassigned
    | some a => .hard a

theorem hard_plan_unassigned {worlds : Fin n → HardIntervention Value} {world : Fin n} {x : V}
    (free : worlds world x = none) : hardPlan worlds world x = .unassigned := by
  simp [hardPlan,free]

theorem hard_plan_resolved_copy_same_world {worlds : Fin n → HardIntervention Value}
    {world : Fin n} {x : V} {copy : Available (hardPlan worlds) x}
    (resolved : resolveInput (hardPlan worlds) world x = .inr copy) : copy.val = world := by
  cases actual : worlds world x with
  | none =>
    have actualSource := PAGParallelRefinement.resolved_when_unassigned (hard_plan_unassigned actual)
    exact congrArg Subtype.val (Sum.inr.inj (resolved.symm.trans actualSource))
  | some a =>
    have hard : hardPlan worlds world x = .hard a := by simp [hardPlan,actual]
    have impossible := (PAGParallelRefinement.resolved_when_hard hard).symm.trans resolved
    cases impossible

def NamedAt (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B)
    (x : V) (block : B x) (a : Value x) : Prop :=
  ∃ copy : Available plan x, blocks x copy = block ∧ (⟨copy.val,x,a⟩ : WorldAtom Value n) ∈ atoms

noncomputable def outputLabel (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B)
    (x : V) (block : B x) : Value x ⊕ B x := by
  classical
  exact if named : ∃ a, NamedAt atoms blocks x block a then .inl (Classical.choose named) else .inr block

theorem named_output_provenance {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B}
    {x : V} {b : B x} {a : Value x} (named : outputLabel atoms blocks x b = .inl a) :
    NamedAt atoms blocks x b a := by
  classical
  unfold outputLabel at named
  split at named
  · rename_i h
    have equal := Sum.inl.inj named
    exact equal ▸ Classical.choose_spec h
  · cases named

theorem free_output_identity {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B}
    {x : V} {b target : B x} (free : outputLabel atoms blocks x b = .inr target) :
    b = target ∧ ¬ ∃ a, NamedAt atoms blocks x b a := by
  classical
  unfold outputLabel at free
  split at free
  · cases free
  · rename_i notNamed
    exact ⟨Sum.inr.inj free,notNamed⟩

theorem queried_output_named {Value : V → Type} {plan : WorldPlan Value n} {B : V → Type}
    (atoms : List (WorldAtom Value n)) (one : OneValue atoms)
    (blocks : Blocks plan B) (x : V) (copy : Available plan x) (value : Value x)
    (queried : (⟨copy.val,x,value⟩ : WorldAtom Value n) ∈ atoms) :
    outputLabel atoms blocks x (blocks x copy) = .inl value := by
  classical
  have named : ∃ a, NamedAt atoms blocks x (blocks x copy) a := ⟨value,copy,rfl,queried⟩
  rw [outputLabel,dite_eq_left named]
  obtain ⟨source,_,member⟩ := Classical.choose_spec named
  have same : Classical.choose named = value := one ⟨source.val,x,Classical.choose named⟩ member
    ⟨copy.val,x,value⟩ queried rfl
  exact congrArg Sum.inl same

noncomputable def inputSignature (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B)
    (world : Fin n) (x : V) : Value x ⊕ B x :=
  match resolveInput plan world x with
  | .inl value => .inl value
  | .inr copy => outputLabel atoms blocks x (blocks x copy)

def StableSignatures (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B)
    (possible : V → V → Prop) : Prop :=
  ∀ x (first second : Available plan x), blocks x first = blocks x second →
    ∀ p, possible p x → inputSignature atoms blocks first.val p = inputSignature atoms blocks second.val p

/-- Every round forgets the old provisional names and recomputes them for
its new blocks, while the old block label prevents any later merging. -/
noncomputable def refinement (plan : WorldPlan Value n) (atoms : List (WorldAtom Value n))
    (possible : V → V → Prop) : (round : Nat) → Blocks plan (RoundLabel Value possible round)
  | 0, _, _ => PUnit.unit
  | round+1, x, copy =>
    (refinement plan atoms possible round x copy,
      fun p _ => inputSignature atoms (refinement plan atoms possible round) copy.val p)

theorem next_agreement_iff (atoms : List (WorldAtom Value n)) (possible : V → V → Prop)
    (round : Nat) {x : V} (first second : Available plan x) :
    refinement plan atoms possible (round+1) x first = refinement plan atoms possible (round+1) x second ↔
      refinement plan atoms possible round x first = refinement plan atoms possible round x second ∧
      ∀ p, possible p x → inputSignature atoms (refinement plan atoms possible round) first.val p =
        inputSignature atoms (refinement plan atoms possible round) second.val p := by
  constructor
  · intro agrees
    exact ⟨congrArg Prod.fst agrees,fun p edge => congrFun (congrFun (congrArg Prod.snd agrees) p) edge⟩
  · rintro ⟨prior,inputs⟩
    exact Prod.ext prior (funext fun p => funext fun edge => inputs p edge)

theorem free_input_provenance {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B}
    {world : Fin n} {x : V} {b : B x} (free : inputSignature atoms blocks world x = .inr b) :
    ∃ copy : Available plan x, resolveInput plan world x = .inr copy ∧ blocks x copy = b := by
  cases source : resolveInput plan world x with
  | inl literal => simp [inputSignature,source] at free
  | inr actual =>
    have freeOutput : outputLabel atoms blocks x (blocks x actual) = .inr b := by
      simpa only [inputSignature, source] using free
    exact ⟨actual,rfl,(free_output_identity freeOutput).1⟩

theorem named_input_provenance {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B}
    {world : Fin n} {x : V} {a : Value x} (named : inputSignature atoms blocks world x = .inl a) :
    resolveInput plan world x = .inl a ∨
      ∃ copy : Available plan x, resolveInput plan world x = .inr copy ∧
        NamedAt atoms blocks x (blocks x copy) a := by
  cases source : resolveInput plan world x with
  | inl literal =>
    have labels : (Sum.inl literal : Value x ⊕ B x) = .inl a := by
      simpa only [inputSignature,source] using named
    exact .inl (congrArg Sum.inl (Sum.inl.inj labels))
  | inr actual =>
    have name : outputLabel atoms blocks x (blocks x actual) = .inl a := by
      simpa only [inputSignature,source] using named
    exact .inr ⟨actual,rfl,named_output_provenance name⟩

def response (model : Model Value Exo graph) (state : Exo) (plan : WorldPlan Value n)
    (world : Fin n) (x : V) : Value x :=
  (compile graph plan world x).eval model state

theorem response_eq_runWorld (model : Model Value Exo graph) (state : Exo)
    (plan : WorldPlan Value n) (world : Fin n) (x : V) :
    response model state plan world x = runWorld (runHard model state) plan world x :=
  eval_compile_eq_runWorld model state plan world x

theorem response_unassigned (model : Model Value Exo graph) (state : Exo)
    {x : V} (copy : Available plan x) :
    response model state plan copy.val x =
      model.mechanism x state (fun p _ => response model state plan copy.val p) := by
  unfold response
  rw [compile.eq_def,copy.property]
  rfl

theorem response_hard (model : Model Value Exo graph) (state : Exo)
    {world : Fin n} {x : V} {a : Value x} (origin : resolveInput plan world x = .inl a) :
    response model state plan world x = a := by
  unfold response
  rw [compile_eq_resolved,origin]
  rfl

theorem response_from_copy (model : Model Value Exo graph) (state : Exo)
    {world : Fin n} {x : V} {copy : Available plan x} (source : resolveInput plan world x = .inr copy) :
    response model state plan world x = response model state plan copy.val x := by
  unfold response
  rw [compile_eq_resolved plan world x,source]
  rfl

theorem named_output_response (model : Model Value Exo graph) (state : Exo)
    {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B} {x : V}
    (agreement : ∀ first second : Available plan x, blocks x first = blocks x second →
      response model state plan first.val x = response model state plan second.val x)
    (event : worldEventHolds (response model state plan) atoms)
    (copy : Available plan x) {a : Value x} (named : outputLabel atoms blocks x (blocks x copy) = .inl a) :
    response model state plan copy.val x = a := by
  obtain ⟨source,same,member⟩ := named_output_provenance named
  exact (agreement copy source same.symm).trans (event ⟨source.val,x,a⟩ member)

theorem named_input_response (model : Model Value Exo graph) (state : Exo)
    {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B} {x : V}
    (agreement : ∀ first second : Available plan x, blocks x first = blocks x second →
      response model state plan first.val x = response model state plan second.val x)
    (event : worldEventHolds (response model state plan) atoms)
    {world : Fin n} {a : Value x} (named : inputSignature atoms blocks world x = .inl a) :
    response model state plan world x = a := by
  rcases named_input_provenance named with hard | ⟨copy,origin,source,same,member⟩
  · exact response_hard model state hard
  · exact (response_from_copy model state origin).trans
      ((agreement copy source same.symm).trans (event ⟨source.val,x,a⟩ member))

theorem equal_inputs_response (model : Model Value Exo graph) (state : Exo)
    {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B} {x : V}
    (agreement : ∀ first second : Available plan x, blocks x first = blocks x second →
      response model state plan first.val x = response model state plan second.val x)
    (event : worldEventHolds (response model state plan) atoms) {first second : Fin n}
    (same : inputSignature atoms blocks first x = inputSignature atoms blocks second x) :
    response model state plan first x = response model state plan second x := by
  cases left : inputSignature atoms blocks first x with
  | inl a =>
    exact (named_input_response model state agreement event left).trans
      (named_input_response model state agreement event (same.symm.trans left)).symm
  | inr b =>
    obtain ⟨c,fromC,eqC⟩ := free_input_provenance left
    obtain ⟨d,fromD,eqD⟩ := free_input_provenance (same.symm.trans left)
    exact (response_from_copy model state fromC).trans
      ((agreement c d (eqC.trans eqD.symm)).trans (response_from_copy model state fromD).symm)

theorem same_block_under_event (model : Model Value Exo graph) (state : Exo)
    {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B} {possible : V → V → Prop}
    (stable : StableSignatures atoms blocks possible) (restricts : ∀ p x, graph.parent p x → possible p x)
    (event : worldEventHolds (response model state plan) atoms) {x : V}
    (first second : Available plan x) (same : blocks x first = blocks x second) :
    response model state plan first.val x = response model state plan second.val x := by
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction (C := fun x =>
    ∀ first second : Available plan x, blocks x first = blocks x second →
    response model state plan first.val x = response model state plan second.val x) x ?_ first second same
  intro x earlier left right agrees
  rw [response_unassigned model state left,response_unassigned model state right]
  apply congrArg (model.mechanism x state)
  funext p edge
  exact equal_inputs_response model state (earlier p (graph.parentBefore edge)) event
    (stable x left right agrees p (restricts p x edge))

theorem stable_named_refinement_agrees (model : Model Value Exo graph) (state : Exo)
    (worlds : Fin n → HardIntervention Value) (atoms : List (WorldAtom Value n))
    (possible : V → V → Prop) (round : Nat)
    (stable : StableSignatures atoms (refinement (hardPlan worlds) atoms possible round) possible)
    (restricts : ∀ p x, graph.parent p x → possible p x)
    (event : worldEventHolds (runWorld (runHard model state) (hardPlan worlds)) atoms)
    {x : V} (first second : Available (hardPlan worlds) x)
    (same : refinement (hardPlan worlds) atoms possible round x first =
      refinement (hardPlan worlds) atoms possible round x second) :
    runWorld (runHard model state) (hardPlan worlds) first.val x =
      runWorld (runHard model state) (hardPlan worlds) second.val x := by
  rw [← response_eq_runWorld,← response_eq_runWorld]
  exact same_block_under_event model state stable restricts
    (by intro atom member; rw [response_eq_runWorld]; exact event atom member) first second same

#print axioms queried_output_named
#print axioms next_agreement_iff
#print axioms named_input_provenance
#print axioms free_input_provenance
#print axioms same_block_under_event
#print axioms stable_named_refinement_agrees

end CtfLean.PAGUnnestedNamedRefinement
