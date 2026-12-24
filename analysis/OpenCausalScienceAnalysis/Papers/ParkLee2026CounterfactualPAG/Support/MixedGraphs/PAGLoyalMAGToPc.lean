import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGDistrictToMAGPc
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcConflict
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixCoverPaths
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantUnshieldedColliders
import Batteries.Tactic.OpenPrivate

/-! The MAG-to-PAG half of the district transfer uses a loyal MAG.
Its spouse links already have both invariant heads. The only other
missing head can be removed by retargeting within a circle bucket. -/

namespace CtfLean.PAGLoyalMAGToPc

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation LEGMarkSelection LEGMarkEquivalence
open LoyalMAGCompletion PAGVisibleColliderTransfer InvariantUnshieldedColliders
open PAGParallelPrefixPc PAGParallelBucketPcPaths PAGParallelPrefixCoverPaths
open PAGParallelPcActualPath PAGParallelSelectedPcSource PAGParallelPcConflict
open PAGParallelActiveRoutes PAGStandardAugmentation PAGInducingVisibility InvisibleMAGBow IntrinsicSinks

open private shorten_walk from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixCoverPaths
open private internal_spouse_chain from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcConflict

variable {V Bucket : Type} {reference mag : Diagram V} {bucket : V → Bucket}

private theorem relax_edge {p x : V} {a b a' b' : Bool} (edge : PcIncidence reference p a x b)
    (start : a' = true → a = true) (finish : b' = true → b = true) : PcIncidence reference p a' x b' :=
  ⟨edge.1, edge.2.1, edge.2.2.1, fun need => edge.2.2.2.1 (start need),
    fun need => edge.2.2.2.2 (finish need)⟩

private theorem original_visible_excludes_opposite_head (valid : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) {s t : V}
    (headAtS : HeadInto mag t s) : ¬ InvariantVisibility reference s t := by
  intro visible
  have arrow := visible.1 mag valid equiv
  rcases headAtS with backwards | spouse
  · exact valid.acyclic s t arrow (.tail (.refl _) backwards)
  · exact (valid.ancestral t s spouse).2 (.tail (.refl _) arrow)

private theorem original_spouse_pc (refValid : BaseMAG reference) (valid : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag)
    {p x : V} (pair : Spouses mag p x)
    (heads : InvariantHead reference p x ∧ InvariantHead reference x p) :
    PcIncidence reference p true x true :=
  ⟨(equivalent_same_skeleton refValid valid equiv p x).mpr (.inr (.inr pair)),
    original_visible_excludes_opposite_head valid equiv (.inr (pair.elim Or.inr Or.inl)),
    original_visible_excludes_opposite_head valid equiv (.inr pair),
    fun _ => heads.2, fun _ => heads.1⟩

private theorem original_invisible_direct_edge (refValid : BaseMAG reference) (valid : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag)
    {p x : V} (arrow : InvisibleDirectedEdge mag p x) : PcIncidence reference p false x false :=
  ⟨(equivalent_same_skeleton refValid valid equiv p x).mpr (.inl arrow.1),
    MAG_invisible_excludes_original_visibility refValid valid equiv arrow,
    original_visible_excludes_opposite_head valid equiv (.inl arrow.1),
    fun impossible => Bool.noConfusion impossible, fun impossible => Bool.noConfusion impossible⟩

private theorem declared_endpoint_is_pc_or_in_bucket (refValid : BaseMAG reference) (valid : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (membership : BucketMarks reference bucket)
    {s x : V}
    (spouseHeads : Spouses mag s x → InvariantHead reference s x ∧ InvariantHead reference x s)
    (edge : Spouses mag s x ∨ InvisibleDirectedEdge mag s x) :
    PcIncidence reference s false x true ∨ (bucket s = bucket x ∧ mag.directed s x) := by
  classical
  rcases edge with shared | invisible
  · exact .inl (relax_edge (original_spouse_pc refValid valid equiv shared (spouseHeads shared))
      (fun _ => rfl) id)
  · have bare := original_invisible_direct_edge refValid valid equiv invisible
    by_cases atX : InvariantHead reference s x
    · exact .inl ⟨bare.1, bare.2.1, bare.2.2.1, bare.2.2.2.1, fun _ => atX⟩
    · have atS : ¬ InvariantHead reference x s := by
        intro heads
        rcases heads mag valid equiv with reverse | pair
        · exact valid.acyclic s x invisible.1 (.tail (.refl _) reverse)
        · exact (valid.ancestral x s pair).2 (.tail (.refl _) invisible.1)
      exact .inr ⟨(membership s x bare.1).mpr ⟨atX, atS⟩, invisible.1⟩

private theorem crossing_head_of_same_bucket_is_impossible (membership : BucketMarks reference bucket)
    {p x : V} {a : Bool} (edge : PcIncidence reference p a x true) : bucket p ≠ bucket x := by
  intro same
  exact ((membership p x edge.1).mp same).1 (edge.2.2.2.2 rfl)

private theorem replace_headed_walk_source (membership : BucketMarks reference bucket)
    (uniform : UniformPcHead reference bucket)
    {inside : V → Prop} {s target replacement : V} {a b : Bool} {middle : List V}
    (path : PcWalk reference inside s a target b middle)
    (head : a = true) (same : bucket s = bucket replacement) :
    PcWalk reference inside replacement false target b middle := by
  subst a
  cases path with
  | single first =>
    have backwards := PcIncidence.reverse first
    have outside := crossing_head_of_same_bucket_is_impossible membership backwards
    have moved := uniform _ _ _ _ outside same backwards
    exact .single (relax_edge (PcIncidence.reverse moved) (fun _ => rfl) id)
  | prepend first kept rest =>
    have backwards := PcIncidence.reverse first
    have outside := crossing_head_of_same_bucket_is_impossible membership backwards
    have moved := uniform _ _ _ _ outside same backwards
    exact .prepend (relax_edge (PcIncidence.reverse moved) (fun _ => rfl) id) kept rest

private theorem spouse_walk_has_PC_heads
    (spousePc : ∀ p x, Spouses mag p x → PcIncidence reference p true x true)
    {inside : V → Prop} {s t : V}
    (walk : Walk (ActiveSpouses mag inside) s t) (distinct : s ≠ t) :
    ∃ middle, PcWalk reference inside s true t true middle := by
  classical
  induction walk with
  | refl => exact (distinct rfl).elim
  | @tail prev last _ step ih =>
    have link := spousePc prev last step.2.2
    by_cases reset : s = prev
    · exact ⟨[], .single (reset.symm ▸ link)⟩
    · obtain ⟨_, prefixWalk⟩ := ih reset
      exact ⟨_, prefixWalk.join rfl step.1 (.single link)⟩

private theorem circle_collider_forces_direct_pc (refValid : BaseMAG reference) (valid : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (membership : BucketMarks reference bucket)
    {s mid t : V} (distinct : s ≠ t)
    (leftBucket : bucket s = bucket mid) (rightBucket : bucket t = bucket mid)
    (left : mag.directed s mid) (right : mag.directed t mid) :
    PcIncidence reference s false t false := by
  classical
  have leftAdj : GraphAdj reference s mid := (equivalent_same_skeleton refValid valid equiv s mid).mpr (.inl left)
  have adjacent : GraphAdj reference s t := by
    apply Classical.byContradiction
    intro absent
    have magCollider : UnshieldedCollider mag s mid t :=
      ⟨distinct, fun edge => absent ((equivalent_same_skeleton refValid valid equiv s t).mpr edge), .inl left, .inl right⟩
    have classHead := (unshielded_collider_heads_invariant valid magCollider).1
    exact ((membership s mid leftAdj).mp leftBucket).1
      (fun c m e => classHead c m (MarkovEquivalent.trans (MarkovEquivalent.symm equiv) e))
  have circles := (membership s t adjacent).mp (leftBucket.trans rightBucket.symm)
  exact ⟨adjacent, (fun appears => circles.1 (fun c m e => .inl (appears.1 c m e))),
    (fun appears => circles.2 (fun c m e => .inl (appears.1 c m e))),
    fun impossible => Bool.noConfusion impossible, fun impossible => Bool.noConfusion impossible⟩

private theorem close_right_endpoint (membership : BucketMarks reference bucket)
    (uniform : UniformPcHead reference bucket)
    {inside : V → Prop} {s last t : V} {middle : List V}
    (walk : PcWalk reference inside s false last true middle) (insideLast : inside last)
    (right : PcIncidence reference t false last true ∨ (bucket t = bucket last ∧ mag.directed t last)) :
    ∃ joined, PcWalk reference inside s false t false joined := by
  rcases right with fixed | ⟨circle, _⟩
  · exact ⟨_, walk.join rfl insideLast (.single (PcIncidence.reverse fixed))⟩
  · exact ⟨_, (replace_headed_walk_source membership uniform walk.reverse rfl circle.symm).reverse⟩

private theorem actual_route_relax_endpoints {inside : V → Prop} {s t : V} {a b a' b' : Bool}
    {middle : List V} (route : ActualPcPath mag inside s a t b middle)
    (start : a = false → a' = false) (finish : b = false → b' = false) :
    ActualPcPath mag inside s a' t b' middle := by
  have weaken {p x : V} {l r l' r' : Bool} (edge : ActualPcIncidence mag p l x r)
      (left : l = false → l' = false) (right : r = false → r' = false) : ActualPcIncidence mag p l' x r' :=
    edge.imp id (fun directed => directed.imp (fun h => ⟨left h.1, h.2⟩) (fun h => ⟨right h.1, h.2⟩))
  induction route generalizing a' b' with
  | single edge => exact .single (weaken edge start finish)
  | prepend edge held _ ih => exact .prepend (weaken edge start id) held (ih (a' := true) id finish)

set_option maxHeartbeats 1600000 in
theorem loyal_MAG_invisible_collider_path_transfers_to_original_pc
    (refValid : BaseMAG reference) (valid : BaseMAG mag) (equiv : MarkovEquivalent reference mag)
    (membership : BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    (heads : ∀ p x, Spouses mag p x → InvariantHead reference p x ∧ InvariantHead reference x p)
    {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (left : inside s) (right : inside t) (distinct : s ≠ t)
    (path : ActualPcPath mag inside s a t b middle) : PcRelated reference inside s t := by
  classical
  have spousePc (p x : V) (pair : Spouses mag p x) : PcIncidence reference p true x true :=
    original_spouse_pc refValid valid equiv pair (heads p x pair)
  have endpoint (p x : V) (edge : Spouses mag p x ∨ InvisibleDirectedEdge mag p x) :=
    declared_endpoint_is_pc_or_in_bucket refValid valid equiv membership (heads p x) edge
  have hasWalk : ∃ joined, PcWalk reference inside s false t false joined := by
    have path : ActualPcPath mag inside s false t false middle :=
      actual_route_relax_endpoints path (fun _ => rfl) (fun _ => rfl)
    cases path with
    | single edge =>
      have original : PcIncidence reference s false t false := by
        rcases edge with pair | ⟨_, arrow⟩ | ⟨_, arrow⟩
        · exact relax_edge (spousePc s t pair) (fun _ => rfl) (fun _ => rfl)
        · exact original_invisible_direct_edge refValid valid equiv arrow
        · exact PcIncidence.reverse (original_invisible_direct_edge refValid valid equiv arrow)
      exact ⟨[], .single original⟩
    | prepend first firstKept rest =>
      rename_i firstVertex restNodes
      have leftShape : Spouses mag s firstVertex ∨ InvisibleDirectedEdge mag s firstVertex := by
        rcases first with pair | ⟨_, arrow⟩ | ⟨impossible, _⟩
        · exact .inl pair
        · exact .inr arrow
        · cases impossible
      obtain ⟨last, lastKept, chain, endEdge⟩ := internal_spouse_chain rest firstKept rfl rfl
      have rightShape : Spouses mag t last ∨ InvisibleDirectedEdge mag t last :=
        endEdge.elim (fun pair => .inl (pair.elim Or.inr Or.inl)) Or.inr
      have lastMark := endpoint t last rightShape
      rcases endpoint s firstVertex leftShape with entry | ⟨sameBucket, leftArrow⟩
      · by_cases equal : firstVertex = last
        · subst last
          exact close_right_endpoint membership uniform (.single entry) lastKept lastMark
        · obtain ⟨_, fromFirst⟩ := spouse_walk_has_PC_heads spousePc chain equal
          exact close_right_endpoint membership uniform ((PcWalk.single entry).join rfl firstKept fromFirst) lastKept lastMark
      · rcases (first_edge chain) with rfl | ⟨next, edge, later⟩
        · rcases lastMark with fixed | ⟨same, rightArrow⟩
          · have moved := uniform t _ s false
              (crossing_head_of_same_bucket_is_impossible membership fixed) sameBucket.symm fixed
            exact ⟨[], .single (relax_edge (PcIncidence.reverse moved) (fun _ => rfl) id)⟩
          · exact ⟨[], .single (circle_collider_forces_direct_pc refValid valid equiv membership distinct
              sameBucket same leftArrow rightArrow)⟩
        · have intoFirst := PcIncidence.reverse (spousePc _ next edge.2.2)
          have replacement := uniform next _ s true
            (crossing_head_of_same_bucket_is_impossible membership intoFirst) sameBucket.symm intoFirst
          have starts := relax_edge (PcIncidence.reverse replacement) (a' := false) (b' := true) (fun _ => rfl) id
          by_cases final : next = last
          · subst last
            exact close_right_endpoint membership uniform (.single starts) lastKept lastMark
          · obtain ⟨_, suffix⟩ := spouse_walk_has_PC_heads spousePc later final
            exact close_right_endpoint membership uniform
              ((PcWalk.single starts).join rfl edge.2.1 suffix) lastKept lastMark
  obtain ⟨_, linked⟩ := hasWalk
  exact ⟨left, right, .inr (shorten_walk linked distinct)⟩

#print axioms loyal_MAG_invisible_collider_path_transfers_to_original_pc

end CtfLean.PAGLoyalMAGToPc
