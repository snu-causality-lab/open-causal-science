import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGOneValue
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedMaskedBow
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedNormalizationSupport

/-! An invisible input from outside the retained scope yields an actual
unavailable district in one compatible diagram. The fixed-diagram
countermodels then disagree on the entire original hard-world event. -/
namespace CtfLean.PAGUnnestedExternalBowCounterpair

open WorldTerms BowDownward LatentProjection MSeparation
open LEGResponseRepresentation LEGMarkSelection FiniteExogenous
open PAGParallelAncestry
open PAGParallelSharedBlocks (Available Blocks)
open PAGUnnestedNamedRefinement PAGUnnestedBlockRetention PAGUnnestedRetainedDiagram
open PAGUnnestedPrefixContexts PAGUnnestedMaskedBow PAGUnnestedNormalizationSupport
open PAGRootedCompletion PAGVisibleColliderTransfer PAGStandardAugmentation PAGParallelPrefixPc PAGSemanticCircleBuckets
open Congruence TaggedNormalizedSupport NormalizedComponentAtoms CanonicalTermDAG
open PAGOneValueFeasibility (OneValue common_row)
open PAGKnownDiagramWorlds PAGParallelInvisibleBow
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource ExecutableUnconditionalDecision
open RepeatedVariableFailure RationalFailureCounterpairs FullPrimitiveWorldSemantics

open private uses_of_appears appears_of_has_node from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedNormalizationSupport

variable {V : Type} {Value : V → Type} {n : Nat} {graph : WorldTerms.Graph V}
variable {worlds : Fin n → HardIntervention Value} {atoms : List (WorldAtom Value n)}

theorem hard_world_uses_iff_reach (world : Fin n) (ancestor target : V) :
    UsesMechanism ancestor (compile graph (hardPlan worlds) world target) ↔
      ReachWithin graph.parent (fun x => worlds world x = none) ancestor target := by
  constructor
  · refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
      (C := fun z => UsesMechanism ancestor (compile graph (hardPlan worlds) world z) →
        ReachWithin graph.parent (fun x => worlds world x = none) ancestor z) target ?_
    intro x ih used
    cases assigned : worlds world x with
    | some a =>
      have fixed : hardPlan worlds world x = .hard a := by simp [hardPlan,assigned]
      rw [compile,fixed] at used
      exact used.elim
    | none =>
      rw [compile,hard_plan_unassigned assigned] at used
      rcases used with rfl | ⟨p,edge,parent⟩
      · exact ReachWithin.refl assigned
      · exact (ih p (graph.parentBefore edge) parent).tail edge assigned
  · rintro ⟨starts,walk⟩
    induction walk with
    | refl =>
      rw [compile,hard_plan_unassigned starts]
      exact .inl rfl
    | tail _ e earlier =>
      rw [compile,hard_plan_unassigned e.2]
      exact .inr ⟨_,e.1,earlier⟩

abbrev OriginalTerms (graph : WorldTerms.Graph V) (worlds : Fin n → HardIntervention Value)
    (atoms : List (WorldAtom Value n)) := atoms.map (compileAtom graph (hardPlan worlds))

theorem original_support_iff_hard_world_ancestry (ancestor : V) :
    HasNode (OriginalTerms graph worlds atoms) ancestor ↔
      ∃ atom ∈ atoms, ReachWithin graph.parent (fun x => worlds atom.world x = none) ancestor atom.var := by
  constructor
  · intro supported
    obtain ⟨record,inList,used⟩ := appears_of_has_node supported
    obtain ⟨atom,member,rfl⟩ := List.mem_map.mp inList
    exact ⟨atom,member,(hard_world_uses_iff_reach atom.world ancestor atom.var).mp used⟩
  · rintro ⟨atom,member,route⟩
    have included : compileAtom graph (hardPlan worlds) atom ∈ OriginalTerms graph worlds atoms :=
      List.mem_map.mpr ⟨atom,member,rfl⟩
    exact uses_of_appears ⟨_,included,.inl (.root _)⟩
      ((hard_world_uses_iff_reach atom.world ancestor atom.var).mpr route)

theorem one_value_untouched_terms_consistent (fallback : Valuation Value) (one : OneValue atoms)
    (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none) :
    ¬ Inconsistent (OriginalTerms graph worlds atoms) := by
  obtain ⟨row,fit⟩ := common_row fallback atoms one
  let model : Model Value Unit graph := ⟨fun x _ _ => row x⟩
  have holds : termEventHolds model () (OriginalTerms graph worlds atoms) := by
    intro record included
    obtain ⟨atom,member,rfl⟩ := List.mem_map.mp included
    change (compile graph (hardPlan worlds) atom.world atom.var).eval model () = atom.value
    rw [compile,hard_plan_unassigned (untouched atom member)]
    exact fit atom member
  exact fun bad => not_holds_of_inconsistent model () bad holds

variable [Fintype V] {B : V → Type} {reference : Diagram V}
variable {blocks : Blocks (hardPlan worlds) B}

private def liveCopy (world : Fin n) (x : V) (live : worlds world x = none) :
    Available (hardPlan worlds) x :=
  ⟨world,hard_plan_unassigned live⟩

theorem actual_natural_ancestor_retained (legal : ∀ p x, graph.parent p x → possibleParent reference p x)
    (atom : WorldAtom Value n) (member : atom ∈ atoms) {z : V}
    (route : ReachWithin graph.parent (fun x => worlds atom.world x = none) z atom.var) :
    z ∈ Scope reference atoms blocks := by
  let kept (x : V) (live : worlds atom.world x = none) :=
    Retained atoms blocks (possibleParent reference) x (blocks x (liveCopy atom.world x live))
  have keepsEarlier {x : V} (path : ReachWithin graph.parent (fun v => worlds atom.world v = none) z x) :
      kept x path.target → kept z path.1 := by
    obtain ⟨starts,walk⟩ := path
    induction walk with
    | refl => exact id
    | @tail previous last earlier edge ih =>
      intro survives
      have previousLive := (show ReachWithin graph.parent (fun v => worlds atom.world v = none) z previous
        from ⟨starts,earlier⟩).target
      have old : kept previous previousLive :=
        natural_parent_retained (liveCopy atom.world last edge.2) (liveCopy atom.world previous previousLive)
          survives (legal previous last edge.1)
          (PAGParallelRefinement.resolved_when_unassigned (hard_plan_unassigned previousLive))
      exact ih old
  have outcome : kept atom.var route.target :=
    original_atom_retained (liveCopy atom.world atom.var route.target) member
  exact (vertex_retained_iff z).mpr ⟨_,keepsEarlier route outcome⟩

set_option maxHeartbeats 2300000 in
theorem invisible_outer_input_has_original_counterpair [DecidableEq V] [∀ v, Fintype (Value v)]
    (ref : BaseMAG reference) (finite : Enumerated V)
    (rank : BucketRank reference)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    (stable : StableSignatures atoms blocks (possibleParent reference))
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    (one : OneValue atoms) (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    (fallback : Valuation Value)
    {p x : V} (outer : p ∉ Scope reference atoms blocks) (inner : x ∈ Scope reference atoms blocks)
    (edge : possibleParent reference p x) (hidden : ¬ InvariantVisibility reference p x) :
    ∃ graph bidirected, DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) (hardPlan worlds) atoms := by
  have fails : ¬ MatchesOutput p x inner := fun ⟨inP,_⟩ => outer inP
  obtain ⟨a,hard,unmatched⟩ := mismatch_requires_unmatched_hard unique one
    (fun atom member => hard_plan_unassigned (untouched atom member)) inner edge fails
  obtain ⟨graph,bidirected,z,world,target,inClass,arrow,bow,assigned,original,inWorld,route⟩ :=
    hard_world_invisible_slot_has_compatible_bow ref finite rank order stable inner edge hidden hard unmatched
  refine ⟨graph,bidirected,inClass,?_⟩
  obtain ⟨mag,valid,equiv,compatible⟩ := inClass
  have legal : ∀ p x, graph.parent p x → possibleParent reference p x :=
    fun p x e => actual_parent_is_possible ref valid (MarkovEquivalent.symm equiv) compatible e
  let originalTerms := OriginalTerms graph worlds atoms
  let normal := blockAtoms originalTerms (fun _ => True)
  have consistent : ¬ Inconsistent originalTerms := one_value_untouched_terms_consistent fallback one untouched
  have kept : HasNode normal z := (normalized_support_eq_original_support consistent z).mpr
    (original_support_iff_hard_world_ancestry z |>.mpr ⟨target,original,inWorld.symm ▸ route⟩)
  have absent : ¬ HasNode normal p := by
    intro found
    obtain ⟨ancestor,member,connected⟩ := (original_support_iff_hard_world_ancestry p).mp
      ((normalized_support_eq_original_support consistent p).mp found)
    exact outer (actual_natural_ancestor_retained legal ancestor member connected)
  let block : V → Prop :=
    fun v => HasNode normal v ∧ Walk (biEdge (ambient graph bidirected) (HasNode normal)) z v
  have district : District (ambient graph bidirected) (HasNode normal) block :=
    ⟨z,kept,fun _ => Iff.rfl⟩
  have unavailable := bow_child_district_unavailable arrow bow (block := block) ⟨kept,.refl _⟩
    (fun found => absent found.1)
  apply of_observational_term_counterpair compatible.symmetric compatible.irreflexive
  apply rejected_structural_query_has_rational_counterpair observationMenu bidirected compatible.symmetric originalTerms
  rintro (inconsistent | ⟨_,_,_,available⟩)
  · exact consistent inconsistent
  · exact unavailable (available block district)

#print axioms hard_world_uses_iff_reach
#print axioms actual_natural_ancestor_retained
#print axioms invisible_outer_input_has_original_counterpair

end CtfLean.PAGUnnestedExternalBowCounterpair
