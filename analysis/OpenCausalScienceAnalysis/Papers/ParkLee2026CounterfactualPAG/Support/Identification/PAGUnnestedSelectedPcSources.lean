import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedOrdinaryFailure
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedBoundaryCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGParallelPrefixPcFailure

/-! Select one vertex per bucket along an original prefix pc path.
Every selected response has an exact raw occurrence in a hard world
of the original conjunction after this single common orientation. -/
namespace CtfLean.PAGUnnestedSelectedPcSources

open WorldTerms BowDownward LatentProjection MSeparation LEGMarkSelection FiniteExogenous
open PAGUnnestedNamedRefinement PAGUnnestedBlockRetention PAGUnnestedRetainedDiagram PAGUnnestedPrefixContexts
open PAGUnnestedMaskedBow PAGUnnestedExternalBowCounterpair PAGUnnestedOrdinaryFailure
open PAGParallelSharedBlocks (Available Blocks)
open PAGParallelAncestry PAGBucketReachability PAGParallelOrientedRows PAGParallelActiveRoutes
open PAGRootedCompletion PAGSemanticCircleBuckets PAGStandardAugmentation PAGActualBucketSimplicial
open PAGParallelBucketPcPaths PAGParallelSelectedPcSource PAGParallelPcActualPath
open LoyalMAGCompletion LoyalHeadSaturatedPaths SelectedBucketInvisibleArrow
open Congruence
open private compiled_natural_below from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedBoundaryCounterpair
open private hard_copy_route_stays_natural from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedMaskedBow
open private transfer_selected_path from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcActualPath

variable {V : Type} [Fintype V] {Value : V → Type} {n : Nat} {graph : WorldTerms.Graph V}
variable {worlds : Fin n → HardIntervention Value} {atoms : List (WorldAtom Value n)}
variable {B : V → Type} {blocks : Blocks (hardPlan worlds) B} {reference : Diagram V}

theorem selected_vertex_has_occurring_retained_copy
    (stable : StableSignatures atoms blocks (possibleParent reference))
    {selected : V → Prop}
    (orientation : BucketOrientation (bucketOf reference) (possibleParent reference) graph.parent selected)
    {x : V} (source : selected x) (hx : x ∈ Scope reference atoms blocks) :
    ∃ copy : Available (hardPlan worlds) x,
      blocks x copy = selectedBlock x hx ∧
        Appears (OriginalTerms graph worlds atoms)
          (.mechanism x (fun q _ => compile graph (hardPlan worlds) copy.val q)) := by
  obtain ⟨copy,target,value,same,member,raw,_⟩ :=
    retained_hard_world_route worlds stable (selected_retained x hx)
  let atom : WorldAtom Value n := ⟨target.2.val,target.1,value⟩
  obtain ⟨sameWorld,possible⟩ := hard_copy_route_stays_natural worlds raw
  have active := selected_reachability orientation source possible
  have row : compile graph (hardPlan worlds) copy.val x =
      .mechanism x (fun q _ => compile graph (hardPlan worlds) copy.val q) := by
    rw [compile,copy.property]
  have below := row ▸ compiled_natural_below copy.val active
  refine ⟨copy,same,compileAtom graph (hardPlan worlds) atom,List.mem_map.mpr ⟨atom,member,rfl⟩,.inl ?_⟩
  change Subterm (compile graph (hardPlan worlds) target.2.val target.1)
    (.mechanism x (fun q _ => compile graph (hardPlan worlds) copy.val q))
  rw [← sameWorld]
  exact below

theorem one_standard_MAG_realizes_hard_event_pc_path [DecidableEq V]
    (ref : BaseMAG reference) (finite : Enumerated V)
    (membership : BucketMarks reference (bucketOf reference))
    (incoming : UniformIncoming (bucketOf reference) (possibleParent reference))
    (spouseInvariant : UniformOutsideSpouses (bucketOf reference) (headSaturated reference))
    (rank : BucketRank reference)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    {s t : V} {middle : List V} {inside : V → Prop}
    (path : BucketPcPath reference (bucketOf reference) inside s false t false middle) :
    let sources := fun x => x ∈ pathVertices s t middle
    ∃ (graph : WorldTerms.Graph V) (mag : Diagram V),
      BaseMAG mag ∧ MarkovEquivalent mag reference ∧ graph.parent = mag.directed ∧
      BucketOrientation (bucketOf reference) (possibleParent reference) graph.parent sources ∧
      ActualPcPath mag (fun x => sources x ∧ inside x) s false t false middle := by
  dsimp only
  let sources := fun x => x ∈ pathVertices s t middle
  have one := path_selects_one_source_per_bucket path
  have choose := standard_orientations_of_bucket_marks ref (LEGSeedFromPAG.valid_circle_completion ref finite)
    membership (actual_circle_buckets_have_two_simplicial_vertices ref finite) rank order incoming
  obtain ⟨graph,valid,orientation⟩ := choose sources one
  obtain ⟨circles,magValid,equiv,parents⟩ := valid
  let mag := completeWith reference circles
  have direct : graph.parent = mag.directed := funext fun p => funext fun x => propext (parents p x)
  have actualOrientation : BucketOrientation (bucketOf reference) (possibleParent reference) mag.directed sources := by
    rw [← direct]
    exact orientation
  exact ⟨graph,mag,magValid,MarkovEquivalent.symm equiv,direct,orientation,
    transfer_selected_path path
      (fun _ _ _ _ l r e =>
        selected_pc_incidence ref membership spouseInvariant magValid equiv actualOrientation l r e)
      (fun _ selected included => ⟨selected,included⟩) (fun _ picked => picked)⟩

#print axioms selected_vertex_has_occurring_retained_copy
#print axioms one_standard_MAG_realizes_hard_event_pc_path

end CtfLean.PAGUnnestedSelectedPcSources
