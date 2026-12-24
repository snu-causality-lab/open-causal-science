import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedCanonicalSettings
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedConflictPath
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedCircleInputs
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedContextEndpoints

/-! The setting at any selected, actually ancestral response is the
typed quotient term tested at that row. This covers both its own output
and an actual argument from a different variable. -/
namespace CtfLean.PAGUnnestedRequestedSetting

open WorldTerms BowDownward LatentProjection
open PAGUnnestedNamedRefinement PAGUnnestedBlockRetention PAGUnnestedRetainedDiagram PAGUnnestedPrefixContexts
open PAGUnnestedCanonicalSettings PAGUnnestedContextEndpoints PAGUnnestedSelectedPcSources
open PAGUnnestedExternalBowCounterpair PAGUnnestedNormalizationSupport PAGUnnestedConflictPath
open PAGParallelSharedBlocks (Available Blocks)
open PAGOneValueFeasibility (OneValue)
open PAGRootedCompletion PAGSemanticCircleBuckets PAGBucketReachability
open Congruence NormalizedComponentAtoms CanonicalTermDAG TermDAGEvaluation
open private canonical_output_at_original_atom from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedCanonicalSettings
open private unmatched_literal_is_not_canonical_output from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedBoundaryCounterpair
open private hard_copy_live from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedMaskedBow
open private possible_not_self from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedContextEndpoints
open private equivalent_arrow_is_possible from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedCircleInputs

variable {V : Type} [Fintype V] {Value : V → Type} {n : Nat} {graph : WorldTerms.Graph V}
variable {worlds : Fin n → HardIntervention Value} {atoms : List (WorldAtom Value n)}
variable {B : V → Type} {blocks : Blocks (hardPlan worlds) B} {reference mag : Diagram V}

local notation "Raw" => OriginalTerms graph worlds atoms
local notation "Normal" => blockAtoms (OriginalTerms graph worlds atoms) (fun _ => True)

noncomputable def requestedTerm (reference : Diagram V) (atoms : List (WorldAtom Value n))
    (blocks : Blocks (hardPlan worlds) B) (fallback : Valuation Value) (p x : V) : Value p ⊕ B p := by
  classical
  exact if hx : x ∈ Scope reference atoms blocks then
    if eq : x = p then eq ▸ outputTerm x hx else inputTerm p x hx
  else .inl (fallback p)

theorem requested_term_is_output (fallback : Valuation Value) (p : V) (hp : p ∈ Scope reference atoms blocks) :
    requestedTerm (reference := reference) (atoms := atoms) (blocks := blocks) fallback p p = outputTerm p hp := by
  rw [requestedTerm,dite_eq_left hp,dite_eq_left rfl]

theorem requested_term_is_input (fallback : Valuation Value)
    {p x : V} (hx : x ∈ Scope reference atoms blocks) (different : x ≠ p) :
    requestedTerm reference atoms blocks fallback p x = inputTerm p x hx := by
  rw [requestedTerm,dite_eq_left hx,dite_eq_right different]

theorem at_row_is_requested_term (ref : BaseMAG reference) (fallback : Valuation Value)
    {p x : V} {term : Value p ⊕ B p} (hx : x ∈ Scope reference atoms blocks) (atRow : AtRow p x hx term) :
    requestedTerm reference atoms blocks fallback p x = term := by
  rcases atRow with ⟨rfl,same⟩ | ⟨possible,_,same⟩
  · exact (requested_term_is_output fallback x hx).trans same
  · have different : x ≠ p := fun eq => possible_not_self ref p (eq ▸ possible)
    exact (requested_term_is_input fallback hx different).trans same

theorem row_setting_reads_canonical_coordinate
    (ref : BaseMAG reference) (valid : BaseMAG mag) (equiv : MSeparation.MarkovEquivalent reference mag)
    (parents : graph.parent = mag.directed)
    (stable : StableSignatures atoms blocks (possibleParent reference))
    {selected : V → Prop}
    (orientation : BucketOrientation (bucketOf reference) (possibleParent reference) graph.parent selected)
    (consistent : ¬ Inconsistent Raw) (one : OneValue atoms)
    (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    (actualUnique : OneNodePerVariable Normal)
    (fallback : Valuation Value) {p x : V} (source : selected x)
    (kept : x ∈ Scope reference atoms blocks) (node : HasNode Normal x)
    (block : V → Prop) (inBlock : block x) (reads : ReadsCoordinate mag p x) :
    ∃ setting, Requested (canonical Normal) block p setting ∧
      MatchesCanonicalSetting (requestedTerm reference atoms blocks fallback p x) setting := by
  rcases reads with rfl | arrow
  · rw [requested_term_is_output fallback x kept]
    refine ⟨(canonical Normal).nodeSetting x node,.inl ⟨node,inBlock,rfl⟩,?_⟩
    cases typeOf : outputTerm x kept with
    | inl a =>
      obtain ⟨copy,_,member⟩ := named_output_provenance typeOf
      exact canonical_output_at_original_atom consistent actualUnique member (hard_copy_live worlds copy) node
    | inr b =>
      have noName : ∀ a w, (⟨w,x,a⟩ : WorldAtom Value n) ∉ atoms := by
        intro a w member
        let original : Available (hardPlan worlds) x := ⟨w,hard_plan_unassigned (untouched ⟨w,x,a⟩ member)⟩
        have blockEqual := unique x (blocks x original) (selectedBlock x kept)
          (original_atom_retained original member) (selected_retained x kept)
        exact (free_output_identity typeOf).2 ⟨a,original,blockEqual,member⟩
      change ∃ node', (canonical Normal).nodeSetting x node = .node node'
      refine ⟨node,?_⟩
      unfold TermDAG.nodeSetting
      split
      · rename_i value found
        exact (unmatched_literal_is_not_canonical_output consistent untouched (noName value) node
          (by rw [TermDAG.nodeSetting,found])).elim
      · rfl
  · have different : x ≠ p := fun eq => valid.acyclic p x arrow (eq ▸ .refl x)
    rw [requested_term_is_input fallback kept different]
    have poss := equivalent_arrow_is_possible ref valid equiv arrow
    have edge : graph.parent p x := parents.symm ▸ arrow
    obtain ⟨copy,same,row⟩ := selected_vertex_has_occurring_retained_copy stable orientation source kept
    have survives : Retained atoms blocks (possibleParent reference) x (blocks x copy) :=
      same.symm ▸ selected_retained x kept
    have chosen := retained_parent_symbol_matches_canonical_setting consistent one untouched unique actualUnique
      copy survives poss edge row
    have blockEqual := (selected_copy_block x kept).trans same.symm
    have agrees := stable x (selectedCopy x kept) copy blockEqual p poss
    refine ⟨(canonical Normal).argSetting x node p edge, .inr ⟨x,node,inBlock,edge,rfl⟩,?_⟩
    change MatchesCanonicalSetting (inputSignature atoms blocks (selectedCopy x kept).val p)
      ((canonical Normal).argSetting x node p edge)
    rw [agrees]
    exact chosen

theorem free_requested_term_is_retained
    (ref : BaseMAG reference) (valid : BaseMAG mag) (equiv : MSeparation.MarkovEquivalent reference mag)
    (fallback : Valuation Value) {p x : V} (kept : x ∈ Scope reference atoms blocks)
    (reads : ReadsCoordinate mag p x) {b : B p}
    (free : requestedTerm reference atoms blocks fallback p x = .inr b) :
    Retained atoms blocks (possibleParent reference) p b := by
  rcases reads with rfl | arrow
  · rw [requested_term_is_output fallback x kept] at free
    exact (free_output_identity free).1 ▸ selected_retained x kept
  · have different : x ≠ p := fun eq => valid.acyclic p x arrow (eq ▸ .refl x)
    rw [requested_term_is_input fallback kept different] at free
    exact .freeInput (selectedCopy x kept) (selected_copy_retained x kept)
      (equivalent_arrow_is_possible ref valid equiv arrow) free

theorem different_settings_are_forced_by_distinct_terms
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    {p : V} {u v : Value p ⊕ B p} {s t : Argument Value (HasNode Normal) p}
    (different : u ≠ v)
    (retainedU : ∀ b, u = .inr b → Retained atoms blocks (possibleParent reference) p b)
    (retainedV : ∀ b, v = .inr b → Retained atoms blocks (possibleParent reference) p b)
    (sMatches : MatchesCanonicalSetting u s) (tMatches : MatchesCanonicalSetting v t) :
    s ≠ t := by
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      intro same
      have names := sMatches.symm.trans (same.trans tMatches)
      injection names with eq
      exact different (congrArg Sum.inl eq)
    | inr b =>
      intro same
      obtain ⟨node,label⟩ := tMatches
      cases (sMatches.symm.trans (same.trans label))
  | inr a =>
    cases v with
    | inl b =>
      intro same
      obtain ⟨node,label⟩ := sMatches
      cases (label.symm.trans (same.trans tMatches))
    | inr b =>
      exact (different (congrArg Sum.inr (unique p a b (retainedU a rfl) (retainedV b rfl)))).elim

#print axioms row_setting_reads_canonical_coordinate
#print axioms free_requested_term_is_retained
#print axioms different_settings_are_forced_by_distinct_terms

end CtfLean.PAGUnnestedRequestedSetting
