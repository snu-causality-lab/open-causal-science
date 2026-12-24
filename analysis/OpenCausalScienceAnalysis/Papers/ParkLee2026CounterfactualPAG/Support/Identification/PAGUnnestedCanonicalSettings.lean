import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedBoundaryCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalNormalizedDAG

/-! The symbolic terms of one retained block translate to the exact
canonical row settings. Named natural inputs use the original query's
own value; free natural inputs retain their canonical free coordinate. -/
namespace CtfLean.PAGUnnestedCanonicalSettings

open WorldTerms BowDownward
open PAGUnnestedNamedRefinement PAGUnnestedBlockRetention PAGUnnestedRetainedDiagram PAGUnnestedPrefixContexts
open PAGUnnestedExternalBowCounterpair PAGUnnestedNormalizedOccurrence
open PAGParallelSharedBlocks (Available Blocks resolveInput)
open PAGOneValueFeasibility (OneValue)
open PAGRootedCompletion
open Congruence Congruence.QuotientModel CanonicalTermDAG CanonicalNormalizedDAG
open NormalizedComponentAtoms TermDAGEvaluation
open private canonical_named_parent_setting from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextCounterpair
open private no_mechanism_is_literal unqueried_literal_is_not_derived unmatched_literal_is_not_canonical_output from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedBoundaryCounterpair
open private hard_copy_live resolved_literal_is_assigned from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedMaskedBow
open private chosenArgs chosen_appears makeArgument query_eq_iff from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalTermDAG

variable {V : Type} [Fintype V] {Value : V → Type} {n : Nat} {graph : WorldTerms.Graph V}
variable {worlds : Fin n → HardIntervention Value} {atoms : List (WorldAtom Value n)}
variable {B : V → Type} {blocks : Blocks (hardPlan worlds) B} {reference : Diagram V}

local notation "Raw" => OriginalTerms graph worlds atoms
local notation "Normalized" => blockAtoms (OriginalTerms graph worlds atoms) (fun _ => True)

omit [Fintype V] in
private theorem forced_natural_label_has_original_atom
    (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    {p : V} {a : Value p} {args : (z : V) → graph.parent z p → Term Value graph z}
    (consistent : ¬ Inconsistent Raw)
    (forced : chooseForcedValue Raw (.mechanism p args) = some a) :
    ∃ w, (⟨w,p,a⟩ : WorldAtom Value n) ∈ atoms := by
  classical
  by_contra missing
  have absent : ∀ w, (⟨w,p,a⟩ : WorldAtom Value n) ∉ atoms := fun w present => missing ⟨w,present⟩
  have derived := (chooseForcedValue_correct consistent (.mechanism p args) a).mp forced
  exact no_mechanism_is_literal args
    ((unqueried_literal_is_not_derived untouched absent derived).mpr ⟨rfl,rfl⟩)

private theorem canonical_output_at_original_atom (consistent : ¬ Inconsistent Raw)
    (unique : OneNodePerVariable Normalized) {p : V} {a : Value p} {w : Fin n}
    (present : (⟨w,p,a⟩ : WorldAtom Value n) ∈ atoms) (natural : worlds w p = none)
    (held : HasNode Normalized p) :
    (canonical Normalized).nodeSetting p held = .named a := by
  let args (parent : V) (_ : graph.parent parent p) := compile graph (hardPlan worlds) w parent
  let term : Term Value graph p := .mechanism p args
  let atom : TermAtom Value graph := ⟨p,term,a⟩
  have raw : atom ∈ Raw := by
    apply List.mem_map.mpr
    refine ⟨⟨w,p,a⟩,present,?_⟩
    change ⟨p,compile graph (hardPlan worlds) w p,a⟩ = atom
    rw [compile,hard_plan_unassigned natural]
  let normalizedArgs := fun parent edge => replaceForced (chooseForcedValue Raw) (args parent edge)
  let row : TermAtom Value graph := ⟨p,.mechanism p normalizedArgs,a⟩
  have forced : chooseForcedValue Raw (.mechanism p args) = some a :=
    (chooseForcedValue_correct consistent term a).mpr (.hypothesis atom raw)
  have normalized : row ∈ Normalized :=
    (mem_blockAtoms Raw consistent (fun _ => True) row).mpr ⟨p,args,a,trivial,forced,rfl⟩
  have found : Appears Normalized (.mechanism p normalizedArgs) := ⟨row,normalized,.inl (.root _)⟩
  have equal := unique p (chosenArgs Normalized p held) normalizedArgs (chosen_appears Normalized p held) found
  have requested : (canonical Normalized).query p held = some a := by
    apply (query_eq_iff Normalized (normalized_outputs_agree Raw consistent) p held a).mpr
    rw [equal]
    exact normalized
  rw [TermDAG.nodeSetting,requested]

private theorem normalized_natural_parent_setting (unique : OneNodePerVariable Normalized)
    {x p : V} (edge : graph.parent p x)
    {args : (q : V) → graph.parent q x → Term Value graph q}
    (used : Appears Normalized (.mechanism x args))
    {pargs : (q : V) → graph.parent q p → Term Value graph q}
    (natural : args p edge = .mechanism p pargs) :
    ∃ held : HasNode Normalized p,
      (canonical Normalized).argSetting x ⟨args,used⟩ p edge = (canonical Normalized).nodeSetting p held := by
  let child : HasNode Normalized x := ⟨args,used⟩
  have same := unique x (chosenArgs Normalized x child) args (chosen_appears Normalized x child) used
  have parentTerm := (congrFun (congrFun same p) edge).trans natural
  have stored : ∃ kept : HasNode Normalized p, (canonical Normalized).args x child p edge = .node kept := by
    have formed (term : Term Value graph p) (seen : Appears Normalized term)
        (equal : term = .mechanism p pargs) :
        ∃ kept : HasNode Normalized p, makeArgument Normalized term seen = .node kept := by
      subst term
      exact ⟨⟨pargs,seen⟩,rfl⟩
    exact formed _ _ parentTerm
  obtain ⟨kept,h⟩ := stored
  exact ⟨kept,by rw [TermDAG.argSetting,h]⟩

omit [Fintype V] in
private theorem free_input_excludes_original_name
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    {p x : V} (copy : Available (hardPlan worlds) x)
    (kept : Retained atoms blocks (possibleParent reference) x (blocks x copy))
    (edge : possibleParent reference p x) {b : B p}
    (free : inputSignature atoms blocks copy.val p = .inr b) :
    ∀ a w, (⟨w,p,a⟩ : WorldAtom Value n) ∉ atoms := by
  obtain ⟨source,origin,sameBlock⟩ := free_input_provenance free
  have label : outputLabel atoms blocks p (blocks p source) = .inr b := by
    simpa only [inputSignature,origin] using free
  have parentRetained := natural_parent_retained copy source kept edge origin
  intro a w member
  let requested : Available (hardPlan worlds) p := ⟨w,hard_plan_unassigned (untouched ⟨w,p,a⟩ member)⟩
  have same := unique p (blocks p source) (blocks p requested) parentRetained
    (original_atom_retained requested member)
  exact (free_output_identity label).2 ⟨a,requested,same.symm,member⟩

def MatchesCanonicalSetting {p : V} (term : Value p ⊕ B p)
    (setting : Argument Value (HasNode Normalized) p) : Prop :=
  match term with
  | .inl a => setting = .named a
  | .inr _ => ∃ node, setting = .node node

set_option maxHeartbeats 1800000 in
theorem retained_parent_symbol_matches_canonical_setting
    (consistent : ¬ Inconsistent Raw) (one : OneValue atoms)
    (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    (actualUnique : OneNodePerVariable Normalized)
    {p x : V} (copy : Available (hardPlan worlds) x)
    (kept : Retained atoms blocks (possibleParent reference) x (blocks x copy))
    (possible : possibleParent reference p x) (edge : graph.parent p x)
    (raw : Appears Raw (.mechanism x (fun q _ => compile graph (hardPlan worlds) copy.val q))) :
    let normalizedArgs := fun q (_ : graph.parent q x) =>
      replaceForced (chooseForcedValue Raw) (compile graph (hardPlan worlds) copy.val q)
    let retained := normalized_mechanism_occurrence consistent raw
    MatchesCanonicalSetting (B := B) (inputSignature atoms blocks copy.val p)
      ((canonical Normalized).argSetting x ⟨normalizedArgs,retained⟩ p edge) := by
  dsimp only
  let normalizedArgs := fun q (_ : graph.parent q x) =>
    replaceForced (chooseForcedValue Raw) (compile graph (hardPlan worlds) copy.val q)
  let retained := normalized_mechanism_occurrence consistent raw
  let setting := (canonical Normalized).argSetting x ⟨normalizedArgs,retained⟩ p edge
  change MatchesCanonicalSetting (inputSignature atoms blocks copy.val p) setting
  cases typed : inputSignature atoms blocks copy.val p with
  | inl a =>
    change setting = .named a
    rcases named_input_provenance typed with literal | ⟨source,resolved,queryCopy,_,queryMember⟩
    · have fixed := resolved_literal_is_assigned worlds literal
      have byHard : hardPlan worlds copy.val p = .hard a := by simp [hardPlan,fixed]
      have stored : normalizedArgs p edge = .constant p a := by
        change replaceForced _ (compile graph (hardPlan worlds) copy.val p) = _
        rw [compile,byHard]
        rfl
      exact canonical_named_parent_setting Normalized actualUnique edge retained stored
    · have sameWorld := hard_plan_resolved_copy_same_world resolved
      have live : worlds copy.val p = none := sameWorld ▸ hard_copy_live worlds source
      let parentArgs := fun q (_ : graph.parent q p) => compile graph (hardPlan worlds) copy.val q
      have shape : compile graph (hardPlan worlds) copy.val p = .mechanism p parentArgs := by
        rw [compile,hard_plan_unassigned live]
      cases forced : chooseForcedValue Raw (.mechanism p parentArgs) with
      | some value =>
        obtain ⟨w,member⟩ := forced_natural_label_has_original_atom untouched consistent forced
        have same : value = a := one ⟨w,p,value⟩ member ⟨queryCopy.val,p,a⟩ queryMember rfl
        have stored : normalizedArgs p edge = .constant p a := by
          simp only [normalizedArgs,shape,replaceForced,forced,same]
        exact canonical_named_parent_setting Normalized actualUnique edge retained stored
      | none =>
        have natural : normalizedArgs p edge = .mechanism p (fun q e => replaceForced (chooseForcedValue Raw) (parentArgs q e)) := by
          simp only [normalizedArgs,shape,replaceForced,forced]
        obtain ⟨held,settingEq⟩ := normalized_natural_parent_setting actualUnique edge retained natural
        exact settingEq.trans (canonical_output_at_original_atom consistent actualUnique queryMember
          (hard_copy_live worlds queryCopy) held)
  | inr b =>
    change ∃ held, setting = .node held
    have absent := free_input_excludes_original_name unique untouched copy kept possible typed
    obtain ⟨source,resolved,_⟩ := free_input_provenance typed
    have live : worlds copy.val p = none :=
      (hard_plan_resolved_copy_same_world resolved) ▸ hard_copy_live worlds source
    let parentArgs := fun q (_ : graph.parent q p) => compile graph (hardPlan worlds) copy.val q
    have shape : compile graph (hardPlan worlds) copy.val p = .mechanism p parentArgs := by
      rw [compile,hard_plan_unassigned live]
    have free : chooseForcedValue Raw (.mechanism p parentArgs) = none := by
      cases forced : chooseForcedValue Raw (.mechanism p parentArgs) with
      | none => rfl
      | some value =>
        obtain ⟨w,member⟩ := forced_natural_label_has_original_atom untouched consistent forced
        exact (absent value w member).elim
    have natural : normalizedArgs p edge = .mechanism p (fun q e => replaceForced (chooseForcedValue Raw) (parentArgs q e)) := by
      simp only [normalizedArgs,shape,replaceForced,free]
    obtain ⟨held,settingEq⟩ := normalized_natural_parent_setting actualUnique edge retained natural
    refine ⟨held,settingEq.trans ?_⟩
    unfold TermDAG.nodeSetting
    split
    · rename_i value found
      exact (unmatched_literal_is_not_canonical_output consistent untouched (absent value) held (by
        unfold TermDAG.nodeSetting
        rw [found])).elim
    · rfl

#print axioms retained_parent_symbol_matches_canonical_setting

end CtfLean.PAGUnnestedCanonicalSettings
