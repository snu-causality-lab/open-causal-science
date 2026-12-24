import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedExternalBowCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedNormalizedOccurrence
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextCounterpair

/-! The compatible bow from a failed boundary test either enters the
actual ancestral set from outside, or its retained source's output
conflicts with the unmatched literal at its child. Both cases refute
identification of the original conjunction. -/
namespace CtfLean.PAGUnnestedBoundaryCounterpair

open WorldTerms BowDownward LatentProjection FiniteExogenous
open PAGParallelAncestry PAGUnnestedNamedRefinement PAGUnnestedRetainedDiagram
open PAGUnnestedPrefixContexts PAGUnnestedMaskedBow
open PAGUnnestedExternalBowCounterpair PAGUnnestedNormalizedOccurrence
open PAGParallelSharedBlocks (Blocks)
open PAGRootedCompletion PAGSemanticCircleBuckets PAGStandardAugmentation
open Congruence NormalizedComponentAtoms CanonicalTermDAG TermDAGEvaluation
open PAGKnownDiagramWorlds PAGParallelInvisibleBow
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource ExecutableUnconditionalDecision
open RepeatedVariableFailure RationalFailureCounterpairs FullPrimitiveWorldSemantics
open PAGOneValueFeasibility (OneValue)
open private canonical_named_parent_setting from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextCounterpair
open private queried from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalTermDAG

variable {V : Type} {Value : V → Type} {n : Nat} {graph : WorldTerms.Graph V}
variable {worlds : Fin n → HardIntervention Value} {atoms : List (WorldAtom Value n)}

private def IsLiteralAt (p : V) (a : Value p) {x : V} (term : Term Value graph x) : Prop :=
  ∃ same : x = p, same ▸ term = .constant p a

private theorem no_mechanism_is_literal {p : V} {a : Value p} {x : V}
    (args : (u : V) → graph.parent u x → Term Value graph u) :
    ¬ IsLiteralAt p a (.mechanism x args) := by
  rintro ⟨same,equal⟩
  subst x
  cases equal

private theorem unqueried_literal_is_not_derived
    (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    {p : V} {a : Value p} (unmatched : ∀ w, (⟨w,p,a⟩ : WorldAtom Value n) ∉ atoms)
    {x : V} {first second : Term Value graph x} (derived : Derives (OriginalTerms graph worlds atoms) first second) :
    IsLiteralAt p a first ↔ IsLiteralAt p a second := by
  induction derived with
  | hypothesis record member =>
    obtain ⟨atom,original,rfl⟩ := List.mem_map.mp member
    change IsLiteralAt p a (compile graph (hardPlan worlds) atom.world atom.var) ↔
      IsLiteralAt p a (.constant atom.var atom.value)
    rw [compile,hard_plan_unassigned (untouched atom original)]
    refine ⟨fun impossible => (no_mechanism_is_literal _ impossible).elim,?_⟩
    rintro ⟨same,equal⟩
    rcases atom with ⟨world,v,level⟩
    change v = p at same
    subst v
    have matchValue : level = a := by change Term.constant p level = Term.constant p a at equal; injection equal
    exact (unmatched world (matchValue ▸ original)).elim
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second
  | congr _ _ _ _ => exact ⟨fun bad => (no_mechanism_is_literal _ bad).elim,
      fun bad => (no_mechanism_is_literal _ bad).elim⟩

private theorem compiled_natural_below (world : Fin n) {s t : V}
    (route : ReachWithin graph.parent (fun x => worlds world x = none) s t) :
    Subterm (compile graph (hardPlan worlds) world t) (compile graph (hardPlan worlds) world s) := by
  obtain ⟨_,walk⟩ := route
  induction walk with
  | refl => exact .root _
  | @tail previous last _ e ih =>
    rw [compile,hard_plan_unassigned e.2]
    exact .argument _ e.1 ih

variable [Fintype V]

private theorem actual_hard_parent_remains_literal
    (consistent : ¬ Inconsistent (OriginalTerms graph worlds atoms))
    {p z : V} (arrow : graph.parent p z) {a : Value p}
    (target : WorldAtom Value n) (member : target ∈ atoms)
    (hard : worlds target.world p = some a)
    (active : ReachWithin graph.parent (fun x => worlds target.world x = none) z target.var) :
    ∃ args : (u : V) → graph.parent u z → Term Value graph u,
      Appears (blockAtoms (OriginalTerms graph worlds atoms) (fun _ => True)) (.mechanism z args) ∧
      args p arrow = .constant p a := by
  let inputs (u : V) (_ : graph.parent u z) := compile graph (hardPlan worlds) target.world u
  have row : compile graph (hardPlan worlds) target.world z = .mechanism z inputs := by
    rw [compile,hard_plan_unassigned active.1]
  have original : Appears (OriginalTerms graph worlds atoms) (.mechanism z inputs) :=
    ⟨compileAtom graph (hardPlan worlds) target,List.mem_map.mpr ⟨target,member,rfl⟩,
      .inl (row ▸ compiled_natural_below target.world active)⟩
  let selected : ForcedValue Value graph := chooseForcedValue (OriginalTerms graph worlds atoms)
  refine ⟨fun p edge => replaceForced selected (inputs p edge),
    normalized_mechanism_occurrence consistent original,?_⟩
  have parentValue : compile graph (hardPlan worlds) target.world p = .constant p a := by
    have assignment : hardPlan worlds target.world p = .hard a := by simp [hardPlan,hard]
    rw [compile,assignment]
  change replaceForced selected (compile graph (hardPlan worlds) target.world p) = _
  rw [parentValue]
  rfl

private theorem unmatched_literal_is_not_canonical_output
    (consistent : ¬ Inconsistent (OriginalTerms graph worlds atoms))
    (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    {p : V} {a : Value p} (unmatched : ∀ w, (⟨w,p,a⟩ : WorldAtom Value n) ∉ atoms)
    (held : HasNode (blockAtoms (OriginalTerms graph worlds atoms) (fun _ => True)) p) :
    (canonical (blockAtoms (OriginalTerms graph worlds atoms) (fun _ => True))).nodeSetting p held ≠ .named a := by
  classical
  intro label
  let original := OriginalTerms graph worlds atoms
  let normal := blockAtoms original (fun _ => True)
  have requested : (canonical normal).query p held = some a := by
    unfold TermDAG.nodeSetting at label
    split at label
    · rename_i value found
      cases label
      exact found
    · cases label
  change queried normal p held = some a at requested
  unfold queried at requested
  split at requested
  · rename_i present
    have retainedAtom := (Option.some.inj requested) ▸ Classical.choose_spec present
    obtain ⟨v,args,value,_,forced,equal⟩ := (mem_blockAtoms original consistent (fun _ => True) _).mp retainedAtom
    have sameVar : v = p := congrArg TermAtom.var equal
    subst v
    let valueAt (atom : TermAtom Value graph) : Option (Value p) :=
      if eq : atom.var = p then some (eq ▸ atom.value) else none
    have sameLabel : value = a := by
      have corresponds := congrArg valueAt equal
      apply Option.some.inj
      simpa only [valueAt,dite_eq_left rfl] using corresponds
    subst value
    have derived : Derives original (.mechanism p args) (.constant p a) :=
      (chooseForcedValue_correct consistent _ _).mp forced
    exact no_mechanism_is_literal args
      ((unqueried_literal_is_not_derived untouched unmatched derived).mpr ⟨rfl,rfl⟩)
  · cases requested

variable {B : V → Type} {reference : Diagram V} {blocks : Blocks (hardPlan worlds) B}

set_option maxHeartbeats 2700000 in
theorem failed_boundary_has_original_counterpair [DecidableEq V] [∀ v, Fintype (Value v)]
    (ref : BaseMAG reference) (finite : Enumerated V)
    (rank : BucketRank reference)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    (stable : StableSignatures atoms blocks (possibleParent reference))
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    (one : OneValue atoms) (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    (fallback : Valuation Value) (failed : ¬ BoundaryPass reference atoms blocks) :
    ∃ graph bidirected, DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) (hardPlan worlds) atoms := by
  classical
  obtain ⟨graph,bidirected,p,z,world,a,target,belongs,arrow,bow,assigned,member,inWorld,remaining⟩ :=
    failed_boundary_has_compatible_bow ref finite rank order stable unique one untouched failed
  obtain ⟨unqueried,route⟩ := remaining
  let original := OriginalTerms graph worlds atoms
  let normal := blockAtoms original (fun _ => True)
  have consistent : ¬ Inconsistent original := one_value_untouched_terms_consistent fallback one untouched
  obtain ⟨args,occurs,literal⟩ :=
    actual_hard_parent_remains_literal consistent arrow target member (inWorld.symm ▸ assigned) (inWorld.symm ▸ route)
  let child : HasNode normal z := ⟨args,occurs⟩
  let block : V → Prop :=
    fun v => HasNode normal v ∧ Walk (biEdge (ambient graph bidirected) (HasNode normal)) z v
  have district : District (ambient graph bidirected) (HasNode normal) block :=
    ⟨z,child,fun _ => Iff.rfl⟩
  have childIn : block z := ⟨child,.refl z⟩
  have compatible := belongs.choose_spec.2.2
  refine ⟨graph,bidirected,belongs,?_⟩
  apply of_observational_term_counterpair compatible.symmetric compatible.irreflexive
  apply rejected_structural_query_has_rational_counterpair observationMenu bidirected compatible.symmetric original
  rintro (inconsistent | ⟨_,noCopies,contexts,available⟩)
  · exact consistent inconsistent
  · by_cases parent : HasNode normal p
    · have parentIn : block p := ⟨parent,.tail (.refl z) ⟨child,parent,.inr bow⟩⟩
      have inputLabel := canonical_named_parent_setting normal noCopies arrow occurs literal
      have equal := contexts block district p ((canonical normal).nodeSetting p parent) (.named a)
        (.inl ⟨parent,parentIn,rfl⟩)
        (.inr ⟨z,child,childIn,arrow,inputLabel.symm⟩)
      exact unmatched_literal_is_not_canonical_output consistent untouched unqueried parent equal
    · exact bow_child_district_unavailable arrow bow childIn (fun inScope => parent inScope.1) (available block district)

#print axioms failed_boundary_has_original_counterpair

end CtfLean.PAGUnnestedBoundaryCounterpair
