import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGSeededMaximumCardinality
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGMaximumCardinalitySeed
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGSemanticBucketOrder

/-! Every nontrivial induced subgraph of a semantic circle bucket
has two simplicial vertices, from the actual checked MCS algorithm. -/

namespace CtfLean.PAGActualBucketSimplicial

open BowDownward LatentProjection LoyalMAGCompletion
open PAGRootedCompletion PAGStandardAugmentation PAGBucketElimination
open PAGSemanticCircleBuckets PAGMaximumCardinalitySeed
open PAGSeededMaximumCardinality MCSChordlessPaths FiniteExogenous
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation

open private circle_skeleton from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGRootedCompletion

variable {V : Type}

set_option maxHeartbeats 2000000 in
theorem actual_circle_buckets_have_two_simplicial_vertices [DecidableEq V]
    {reference : Diagram V} (valid : BaseMAG reference) (finite : Enumerated V) :
    TwoSimplicialVertices (bucketOf reference) (possibleParent reference) := by
  classical
  have balance := invariant_head_balance_of_orientation_support valid finite
    (exhausted_arrowhead_completeness_supplies_orientation_support valid finite
      (finite_MAG_exhausted_arrowhead_complete valid finite))
  have marked := semantic_buckets_have_exact_circle_adjacencies valid balance
  let adjacency (x y : V) := decide (GraphAdj (circleSubdiagram reference) x y)
  have exactMark (x y : V) : adjacency x y = true ↔ GraphAdj (circleSubdiagram reference) x y := by
    simp only [adjacency,decide_eq_true_eq]
  obtain ⟨ranked⟩ := circle_has_collider_free_rank valid finite adjacency exactMark
  intro remaining sameBucket multiple
  let n := Fintype.card {x // x ∈ remaining}
  let enumerate : {x // x ∈ remaining} ≃ Fin n := Fintype.equivFin _
  let selectedName (x : Fin n) := (enumerate.symm x).val
  have inject : Function.Injective selectedName :=
    fun _ _ same => enumerate.symm.injective (Subtype.ext same)
  let adjacent (x y : Fin n) := adjacency (selectedName x) (selectedName y)
  have rankSome : ColliderFreeRank (fun x y => adjacent x y = true) := by
    refine ⟨fun x => ranked.rank (selectedName x),fun edge => ranked.distinct edge, ?_⟩
    intro x y z different first last lessFirst lessLast
    exact ranked.clique (fun same => different (inject same)) first last lessFirst lessLast
  have symmetry {x y : Fin n} (edge : adjacent x y = true) : adjacent y x = true := by
    apply (exactMark _ _).mpr
    rcases (exactMark _ _).mp edge with direct | back | bidir
    · exact .inr (.inl direct)
    · exact .inl back
    · exact .inr (.inr (bidir.elim Or.inr Or.inl))
  have noLoops (x : Fin n) : adjacent x x = false := by
    cases h : adjacent x x with
    | false => rfl
    | true => exact (ranked.distinct h rfl).elim
  have enough : 1 < n := by
    change 1 < Fintype.card {x // x ∈ remaining}
    simpa only [Fintype.card_coe] using multiple
  obtain ⟨start,inStart⟩ := Finset.card_pos.mp (by omega : 0 < remaining.card)
  let seed := enumerate ⟨start,inStart⟩
  obtain ⟨first,_,firstSimplicial⟩ :=
    simplicial_vertex_different_from_seed rankSome symmetry noLoops seed enough
  obtain ⟨second,apart,secondSimplicial⟩ :=
    simplicial_vertex_different_from_seed rankSome symmetry noLoops first enough
  have simplicial (q : Fin n)
      (clique : ∀ x y, x ≠ y → adjacent x q = true → adjacent y q = true → adjacent x y = true) :
      SimplicialIn (bucketOf reference) (possibleParent reference) remaining (selectedName q) := by
    intro p pIn r rIn pBucket rBucket pEdge rEdge distinct
    let pp := enumerate ⟨p,pIn⟩
    let rr := enumerate ⟨r,rIn⟩
    have ppName : selectedName pp = p := congrArg Subtype.val (enumerate.symm_apply_apply ⟨p,pIn⟩)
    have rrName : selectedName rr = r := congrArg Subtype.val (enumerate.symm_apply_apply ⟨r,rIn⟩)
    have toCircle (x y : V) (same : bucketOf reference x = bucketOf reference y)
        (edge : possibleParent reference x y) : GraphAdj (circleSubdiagram reference) x y :=
      (circle_skeleton x y).mpr ⟨edge.1,(marked x y edge.1).mp same⟩
    have left : adjacent pp q = true :=
      (exactMark _ _).mpr (ppName.symm ▸ toCircle p (selectedName q) pBucket pEdge)
    have right : adjacent rr q = true :=
      (exactMark _ _).mpr (rrName.symm ▸ toCircle r (selectedName q) rBucket rEdge)
    have unequal : pp ≠ rr := fun same => distinct (ppName.symm.trans ((congrArg selectedName same).trans rrName))
    have pr := (exactMark _ _).mp (clique pp rr unequal left right)
    have original := (circle_skeleton _ _).mp pr
    rw [ppName, rrName] at original
    exact ⟨original.1,original.2.2⟩
  exact ⟨selectedName first,(enumerate.symm first).property,selectedName second,(enumerate.symm second).property,
    fun eq => apart (inject eq).symm,simplicial first firstSimplicial,simplicial second secondSimplicial⟩

#print axioms actual_circle_buckets_have_two_simplicial_vertices

end CtfLean.PAGActualBucketSimplicial
