import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedSameBucketConflict
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedCanonicalSettings

/-! In a one-bucket prefix conflict, orient the adjacent disagreeing
queried responses from one source, then add their single invisible
bow. The disagreement is in one actual district of the original event. -/
namespace CtfLean.PAGUnnestedSameBucketCounterpair

open WorldTerms BowDownward LatentProjection FiniteExogenous LEGResponseRepresentation
open PAGUnnestedNamedRefinement PAGUnnestedBlockRetention PAGUnnestedRetainedDiagram PAGUnnestedPrefixContexts
open PAGUnnestedSameBucketConflict PAGUnnestedExternalBowCounterpair PAGUnnestedNormalizedOccurrence
open PAGUnnestedCanonicalSettings PAGUnnestedNormalizationSupport
open PAGParallelSharedBlocks (Blocks)
open PAGParallelAncestry PAGBucketReachability PAGParallelOrientedRows PAGParallelActiveRoutes
open PAGRootedCompletion PAGSemanticCircleBuckets PAGStandardAugmentation PAGActualBucketSimplicial
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation
open PAGOneValueFeasibility (OneValue)
open Congruence CanonicalTermDAG NormalizedComponentAtoms TermDAGEvaluation
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource RationalFailureCounterpairs FullPrimitiveWorldSemantics
open PAGKnownDiagramWorlds

variable {V : Type} [Fintype V] {Value : V → Type} {n : Nat} {graph : WorldTerms.Graph V}
variable {worlds : Fin n → HardIntervention Value} {atoms : List (WorldAtom Value n)}
variable {B : V → Type} {blocks : Blocks (hardPlan worlds) B} {reference : Diagram V}

local notation "Raw" => OriginalTerms graph worlds atoms
local notation "Normal" => blockAtoms (OriginalTerms graph worlds atoms) (fun _ => True)

private theorem different_typed_inputs_give_different_settings
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    {p x y : V} (hx : x ∈ Scope reference atoms blocks) (hy : y ∈ Scope reference atoms blocks)
    (leftEdge : possibleParent reference p x) (rightEdge : possibleParent reference p y)
    (different : inputTerm p x hx ≠ inputTerm p y hy)
    {left right : Argument Value (HasNode Normal) p}
    (leftMatches : MatchesCanonicalSetting (B := B) (inputTerm p x hx) left)
    (rightMatches : MatchesCanonicalSetting (B := B) (inputTerm p y hy) right) :
    left ≠ right := by
  cases termX : inputTerm p x hx with
  | inl a =>
    rw [termX] at leftMatches
    change left = .named a at leftMatches
    cases termY : inputTerm p y hy with
    | inl b =>
      rw [termY] at rightMatches
      change right = .named b at rightMatches
      intro equal
      have values : a = b := by
        have eq := leftMatches.symm.trans (equal.trans rightMatches)
        injection eq
      exact different (termX.trans ((congrArg Sum.inl values).trans termY.symm))
    | inr b =>
      rw [termY] at rightMatches
      obtain ⟨node,rightMatches⟩ := rightMatches
      intro equal
      have conflict := leftMatches.symm.trans (equal.trans rightMatches)
      cases conflict
  | inr a =>
    cases termY : inputTerm p y hy with
    | inl b =>
      rw [termX] at leftMatches
      obtain ⟨node,leftMatches⟩ := leftMatches
      rw [termY] at rightMatches
      change right = .named b at rightMatches
      intro equal
      have conflict := leftMatches.symm.trans (equal.trans rightMatches)
      cases conflict
    | inr b =>
      have first : Retained atoms blocks (possibleParent reference) p a :=
        .freeInput (selectedCopy x hx) (selected_copy_retained x hx) leftEdge termX
      have second : Retained atoms blocks (possibleParent reference) p b :=
        .freeInput (selectedCopy y hy) (selected_copy_retained y hy) rightEdge termY
      exact (different (termX.trans ((congrArg Sum.inr (unique p a b first second)).trans termY.symm))).elim

private theorem original_named_block_realizes_requested_input
    (stable : StableSignatures atoms blocks (possibleParent reference))
    (consistent : ¬ Inconsistent Raw) (one : OneValue atoms)
    (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    (actualUnique : OneNodePerVariable Normal)
    {p x : V} (hx : x ∈ Scope reference atoms blocks)
    (possible : possibleParent reference p x) (edge : graph.parent p x)
    {a : Value x} (queried : outputTerm x hx = .inl a) :
    ∃ (node : HasNode Normal x),
      MatchesCanonicalSetting (B := B) (inputTerm p x hx) ((canonical Normal).argSetting x node p edge) := by
  obtain ⟨copy,label,member⟩ := named_output_provenance queried
  let atom : WorldAtom Value n := ⟨copy.val,x,a⟩
  let args (q : V) (_ : graph.parent q x) := compile graph (hardPlan worlds) copy.val q
  have appears : Appears Raw (.mechanism x args) := by
    refine ⟨compileAtom graph (hardPlan worlds) atom,List.mem_map.mpr ⟨atom,member,rfl⟩,.inl ?_⟩
    change Subterm (compile graph (hardPlan worlds) copy.val x) (.mechanism x args)
    rw [compile,copy.property]
    exact .root _
  have supported := normalized_mechanism_occurrence consistent appears
  let node : HasNode Normal x := ⟨_,supported⟩
  have original := retained_parent_symbol_matches_canonical_setting consistent one untouched unique actualUnique
    copy (original_atom_retained copy member) possible edge appears
  have same : blocks x (selectedCopy x hx) = blocks x copy :=
    (selected_copy_block x hx).trans label.symm
  have sameInput := stable x (selectedCopy x hx) copy same p possible
  refine ⟨node,?_⟩
  change MatchesCanonicalSetting (inputSignature atoms blocks (selectedCopy x hx).val p)
    ((canonical Normal).argSetting x node p edge)
  rw [sameInput]
  exact original

set_option maxHeartbeats 3100000 in
theorem same_bucket_conflicting_inputs_have_original_counterpair [DecidableEq V] [∀ v, Fintype (Value v)]
    (ref : BaseMAG reference) (finite : Enumerated V)
    (rank : BucketRank reference)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    (stable : StableSignatures atoms blocks (possibleParent reference))
    (one : OneValue atoms) (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    (fallback : Valuation Value) (boundary : BoundaryPass reference atoms blocks)
    {p x y : V} (hx : x ∈ Scope reference atoms blocks) (hy : y ∈ Scope reference atoms blocks)
    (same : bucketOf reference x = bucketOf reference y)
    (external : bucketOf reference p ≠ bucketOf reference x) (input : possibleParent reference p x)
    (different : inputTerm p x hx ≠ inputTerm p y hy) :
    ∃ graph bidirected, DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) (hardPlan worlds) atoms := by
  have balance := invariant_head_balance_of_orientation_support ref finite
    (exhausted_arrowhead_completeness_supplies_orientation_support ref finite
      (finite_MAG_exhausted_arrowhead_complete ref finite))
  have membership := semantic_buckets_have_exact_circle_adjacencies ref balance
  have incoming := semantic_buckets_have_uniform_external_possible_parents ref finite balance
  have couples := semantic_buckets_have_uniform_external_spouses ref finite balance
  have choose := standard_orientations_of_bucket_marks ref (LEGSeedFromPAG.valid_circle_completion ref finite)
    membership (actual_circle_buckets_have_two_simplicial_vertices ref finite) rank order incoming
  obtain ⟨s,t,hs,ht,joins,circle,toS,toT,conflict,⟨a,namesS⟩,⟨b,namesT⟩⟩ :=
    conflicting_inputs_in_bucket_find_queried_circle_neighbors stable boundary incoming hx hy same external input different
  have sameST := circle_same_bucket circle
  have outS : bucketOf reference p ≠ bucketOf reference s := fun inS => external (inS.trans joins.symm)
  have outT : bucketOf reference p ≠ bucketOf reference t := fun inT => outS (inT.trans sameST.symm)
  obtain ⟨graph,standard,orientation⟩ := choose (· = s) (singleton_one_per_bucket (bucketOf reference) s)
  have circleEdge : possibleParent reference s t := ⟨circle.1,circle.2.2⟩
  have first : graph.parent s t := (orientation.internal s t sameST circleEdge).resolve_right
    (orientation.chosenSource t s rfl sameST.symm)
  have leftArrow := orientation.outside p s s outS rfl toS
  have rightArrow := orientation.outside p t t outT rfl toT
  obtain ⟨bidirected,belongs,bow⟩ :=
    standard_selected_augmentation ref membership couples graph _ standard orientation s t rfl
      (internal_possible_parent_is_invisible membership s t sameST circleEdge) first
  have compatible := belongs.choose_spec.2.2
  refine ⟨graph,bidirected,belongs,?_⟩
  let original := OriginalTerms graph worlds atoms
  let normal := blockAtoms original (fun _ => True)
  have consistent : ¬ Inconsistent original := one_value_untouched_terms_consistent fallback one untouched
  apply of_observational_term_counterpair compatible.symmetric compatible.irreflexive
  apply rejected_structural_query_has_rational_counterpair observationMenu bidirected compatible.symmetric original
  rintro (inconsistent | ⟨_,actualUnique,contexts,_⟩)
  · exact consistent inconsistent
  · obtain ⟨left,leftTerm⟩ := original_named_block_realizes_requested_input stable consistent one untouched unique
      actualUnique hs toS leftArrow namesS
    obtain ⟨right,rightTerm⟩ := original_named_block_realizes_requested_input stable consistent one untouched unique
      actualUnique ht toT rightArrow namesT
    let block : V → Prop := fun v => HasNode normal v ∧ Walk (biEdge (ambient graph bidirected) (HasNode normal)) s v
    have district : District (ambient graph bidirected) (HasNode normal) block := ⟨s,left,fun _ => Iff.rfl⟩
    have isLeft : block s := ⟨left,.refl _⟩
    have isRight : block t := ⟨right,.tail (.refl _) ⟨left,right,.inl bow⟩⟩
    exact (different_typed_inputs_give_different_settings unique hs ht toS toT conflict leftTerm rightTerm)
      (contexts block district p _ _ (.inr ⟨s,left,isLeft,leftArrow,rfl⟩) (.inr ⟨t,right,isRight,rightArrow,rfl⟩))

#print axioms same_bucket_conflicting_inputs_have_original_counterpair

end CtfLean.PAGUnnestedSameBucketCounterpair
