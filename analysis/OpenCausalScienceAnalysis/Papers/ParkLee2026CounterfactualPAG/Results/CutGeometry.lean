import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutFailure
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutRoot
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutDetection
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutSequence
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGSemanticBucketOrder
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcConflict

/-! All perfect elimination orders are allowed. A source change keeps
every actual supplier edge downstream from the new source. -/
noncomputable section
namespace CtfLean.CutGeometry

open Mec.CtfMec.CutSuccess Mec.CtfMec.CutDetection CtfLean.CutTerms
open FiniteExogenous
open BowDownward LatentProjection MSeparation InvariantMarkBalance
open PAGSemanticCircleBuckets PAGStandardAugmentation PAGRootedCompletion
open PAGRootedBucketOrientation PAGBucketElimination PAGBucketReachability
open PAGActualBucketSimplicial PAGSemanticBucketOrder PAGParallelOrientedRows
open PAGParallelAncestry IntrinsicSinks PAGVisibleColliderTransfer
open P1FromOrientationSupport SaturatedArrowheadCompleteness OrientationRuleSaturation
open LEGResponseRepresentation PAGCoverMembers PAGParallelPcConflict MaximalProjectionCompletion
open scoped Classical
open private adjacency_flip adjacency_distinct from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets
open private symmetric_original_is_compatible from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcConflict
variable {n : ℕ} {I B : Type} {X : Fin n → Type}
variable {q : Query I B X} {s : Plan q} {R : Diagram (Fin n)}

structure Frame (R : Diagram (Fin n)) (b : Fin n → B) where
  valid : BaseMAG R
  buckets : ∀ x y, b x = b y ↔ bucketOf R x = bucketOf R y
  rank : B → ℕ
  before : ∀ x y, possibleParent R x y → b x ≠ b y → rank (b x) < rank (b y)

def ofMAG (valid : BaseMAG R) : Frame R (bucketOf R) :=
  let h := actual_circle_buckets_have_topological_order R valid ⟨List.finRange n,by simp⟩
  ⟨valid,fun _ _ => Iff.rfl,h.choose,h.choose_spec⟩

namespace Frame
variable {b : Fin n → B} (F : Frame R b)
abbrev Order (_ : Frame R b) := RootedElimination b (possibleParent R) (fun _ => False)
def graph (d : F.Order) := standardGraph d F.rank F.before
def H (d : F.Order) := parents (F.graph d)

private theorem finite (n : ℕ) : Enumerated (Fin n) := ⟨List.finRange n,fun a => by simp⟩

include F
theorem balance : InvariantHeadBalance R :=
  invariant_head_balance_of_orientation_support F.valid (finite n)
    (exhausted_arrowhead_completeness_supplies_orientation_support F.valid (finite n)
      (finite_MAG_exhausted_arrowhead_complete F.valid (finite n)))

theorem marks : BucketMarks R b := fun x y adj =>
  (F.buckets x y).trans (semantic_buckets_have_exact_circle_adjacencies F.valid F.balance x y adj)

theorem uniform {p x y} (out : b p ≠ b x) (same : b x = b y) (e : possibleParent R p x) :
    possibleParent R p y :=
  semantic_buckets_have_uniform_external_possible_parents F.valid (finite n) F.balance p x y
    (fun h => out ((F.buckets _ _).mpr h)) ((F.buckets _ _).mp same) e

theorem symmetric {x y} (same : b x = b y) (e : possibleParent R x y) : possibleParent R y x :=
  ⟨adjacency_flip e.1,((F.marks x y e.1).mp same).1⟩

theorem standard {selected} (d : RootedElimination b (possibleParent R) selected) :
    StandardDirectedPart R (standardGraph d F.rank F.before) := by
  have ok := rooted_circles_complete_to_MAG d F.marks F.valid
    (LEGSeedFromPAG.valid_circle_completion F.valid (finite n))
  exact ⟨orientedCircles d,ok.1,ok.2,standard_parents_match_completed_MAG d F.marks⟩

theorem oriented {chosen} (d : RootedElimination b (possibleParent R) chosen) :
    BucketOrientation b (possibleParent R) (parentFromElimination d) chosen :=
  standard_orientation_from_rooted_elimination d (fun _ _ => F.symmetric)
    (fun _ e => adjacency_distinct F.valid e.1 rfl) (fun _ _ _ => F.uniform)

theorem simplicial : TwoSimplicialVertices b (possibleParent R) := by
  intro S all sz
  obtain ⟨x,hx,y,hy,ne,sx,sy⟩ :=
    actual_circle_buckets_have_two_simplicial_vertices F.valid (finite n) S
      (fun p hp z hz => (F.buckets _ _).mp (all p hp z hz)) sz
  exact ⟨x,hx,y,hy,ne,
    fun p hp z hz u v => sx p hp z hz ((F.buckets _ _).mp u) ((F.buckets _ _).mp v),
    fun p hp z hz u v => sy p hp z hz ((F.buckets _ _).mp u) ((F.buckets _ _).mp v)⟩

theorem member (d : F.Order) : ∃ bi, DiagramInClass R (F.graph d) bi := by
  obtain ⟨circles,mag,equiv,agree⟩ := F.standard d
  let M := LoyalMAGCompletion.completeWith R circles
  have eq : (F.graph d).parent = M.directed := funext fun x => funext fun y => propext (agree x y)
  refine ⟨(symmetricDiagram M).bidirected,M,mag,(fun a z c h u v => (equiv a z c h u v).symm),?_⟩
  rw [eq]
  exact symmetric_original_is_compatible mag

theorem source (d : F.Order) (v : Fin n) :
    ∃ x, b x = b v ∧ ∀ y, b y = b v →
      ReachWithin (F.graph d).parent (fun z => b z = b v) x y := by
  let S := Finset.univ.filter fun x => b x = b v
  obtain ⟨x,hx,maximum⟩ := Finset.exists_max_image S d.position ⟨v,by simp [S]⟩
  have same : b x = b v := (Finset.mem_filter.mp hx).2
  have orient : BucketOrientation b (possibleParent R) (F.graph d).parent (· = x) := by
    have O := F.oriented d
    refine ⟨O.internal,O.parentsAdjacent,?_,O.outside⟩
    rintro p _ rfl h e
    exact Nat.not_lt.mpr (maximum p (by simp [S,h,same])) (e.2.resolve_left (fun ne => ne h))
  refine ⟨x,same,?_⟩
  intro y hy
  apply selected_reachability orient (show x = x from rfl)
  have path := semantic_bucket_connected R x y ((F.buckets _ _).mp (same.trans hy.symm))
  refine ⟨same,path.2.lift ?_⟩
  exact fun _ _ h => ⟨h.1,((F.buckets _ _).mpr h.2).trans same⟩

theorem augment (d : F.Order) {p x} (arrow : (F.graph d).parent p x)
    (hidden : ¬ InvariantVisibility R p x) :
    ∃ (g : WorldTerms.Graph (Fin n)) (bi : Fin n → Fin n → Prop), DiagramInClass R g bi ∧ bi p x ∧ g.parent p x ∧
      (∀ u v, b u ≠ b v → (F.graph d).parent u v → g.parent u v) ∧
      (∀ u v, (F.graph d).rank p < (F.graph d).rank v →
        (F.graph d).parent u v → g.parent u v) := by
  obtain ⟨fresh⟩ := rooted_elimination_exists_from_simplicial_vertices F.simplicial
    (singleton_one_per_bucket b p)
  obtain ⟨e,keep⟩ := CutRoot.exists_rooted_preserving d fresh
  let g := standardGraph e F.rank F.before
  have suffix (u v : Fin n) (after : (F.graph d).rank p < (F.graph d).rank v)
      (edge : (F.graph d).parent u v) : g.parent u v := by
    apply keep u v _ edge
    by_cases same : b v = b p
    · right
      change F.rank (b p) * d.width + (d.width - d.position p) <
        F.rank (b v) * d.width + (d.width - d.position v) at after
      rw [same] at after
      omega
    · exact .inl same
  have dir := suffix p x ((F.graph d).parentBefore arrow) arrow
  have spouses := semantic_buckets_have_uniform_external_spouses F.valid (finite n) F.balance
  obtain ⟨bi,belongs,bow⟩ := standard_selected_augmentation F.valid F.marks
    (fun u v w out same => spouses u v w (fun h => out ((F.buckets _ _).mpr h))
      ((F.buckets _ _).mp same)) g (· = p) (F.standard e) (F.oriented e) p x rfl hidden dir
  exact ⟨g,bi,belongs,bow,dir,fun _ _ neq edge => ⟨edge.1,.inl neq⟩,suffix⟩

end Frame

theorem keep_live {g h : WorldTerms.Graph (Fin n)} {p : Fin n}
    (suffix : ∀ u v, g.rank p < g.rank v → g.parent u v → h.parent u v)
    {i} (live : Live q s (parents g) i) (after : g.rank p < g.rank (q.owner i)) :
    Live q s (parents h) i := by
  induction live with
  | root r => exact .root r
  | @supply i v j _ edge slot ih =>
    rw [j.property] at after
    have e := (parent_mem g).mp edge
    have later := Nat.lt_trans after (g.parentBefore e)
    exact .supply j (ih later) ((parent_mem h).mpr (suffix _ _ later e)) slot

#print axioms Frame.source
#print axioms Frame.augment
#print axioms Frame.member
#print axioms keep_live
end CtfLean.CutGeometry
