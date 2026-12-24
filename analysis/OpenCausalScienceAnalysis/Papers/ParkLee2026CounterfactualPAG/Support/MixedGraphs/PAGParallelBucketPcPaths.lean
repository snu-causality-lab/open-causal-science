import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixPc

/-! An induced pc path between distinct buckets admits representatives
in distinct original buckets. Shortcutting retains each endpoint and
uses only the prefix's vertices. -/

namespace CtfLean.PAGParallelBucketPcPaths

open BowDownward LatentProjection MSeparation LoyalMAGCompletion
open InvariantMarkBalance PAGVisibleColliderTransfer PAGRootedCompletion
open PAGStandardAugmentation PAGParallelPrefixPc PAGBucketReachability

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

theorem PcIncidence.reverse {p x : V} {atP atX : Bool}
    (edge : PcIncidence reference p atP x atX) :
    PcIncidence reference x atX p atP := by
  have adjacent : GraphAdj reference x p := by
    rcases edge.1 with arrow | back | spouses
    · exact .inr (.inl arrow)
    · exact .inl back
    · exact .inr (.inr (spouses.elim Or.inr Or.inl))
  exact ⟨adjacent, edge.2.2.1, edge.2.1, edge.2.2.2.2, edge.2.2.2.1⟩

private theorem PcIncidence.drop_required_head {p x : V} {a b : Bool}
    (edge : PcIncidence reference p a x true) : PcIncidence reference p a x b :=
  ⟨edge.1, edge.2.1, edge.2.2.1, edge.2.2.2.1, fun _ => edge.2.2.2.2 rfl⟩

/-- A definite head from outside a bucket, with its invisible incidence
and any required head at the other endpoint, may be retargeted within
the same bucket. -/
def UniformPcHead (reference : Diagram V) (bucket : V → Bucket) : Prop :=
  ∀ p x y a, bucket p ≠ bucket x → bucket x = bucket y →
    PcIncidence reference p a x true → PcIncidence reference p a y true

/-- The interior vertices use pairwise distinct buckets, including
distinctness from both endpoint buckets. -/
inductive BucketPcPath (reference : Diagram V) (bucket : V → Bucket) (inside : V → Prop) :
    V → Bool → V → Bool → List V → Prop
  | single : bucket s ≠ bucket t → PcIncidence reference s a t b →
      BucketPcPath reference bucket inside s a t b []
  | prepend : bucket s ≠ bucket x → bucket s ≠ bucket t → (∀ v ∈ middle, bucket s ≠ bucket v) →
      PcIncidence reference s a x true → inside x →
      BucketPcPath reference bucket inside x true t b middle →
      BucketPcPath reference bucket inside s a t b (x :: middle)

theorem BucketPcPath.is_pc_path {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (path : BucketPcPath reference bucket inside s a t b middle) :
    PcPath reference inside s a t b middle := by
  induction path with
  | single different edge => exact .single (fun same => different (congrArg bucket same)) edge
  | prepend adjacent apart unique edge inX _ ih =>
    exact .prepend (fun same => adjacent (congrArg bucket same)) (fun same => apart (congrArg bucket same))
      (fun here => unique _ here rfl) edge inX ih

private theorem tail_at_internal {inside : V → Prop} {s t v : V} {a b : Bool} {middle : List V}
    (path : BucketPcPath reference bucket inside s a t b middle) (present : v ∈ middle) :
    ∃ tail, BucketPcPath reference bucket inside v true t b tail := by
  induction path with
  | single _ _ => exact (List.not_mem_nil present).elim
  | prepend _ _ _ _ _ rest ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact ⟨_, rest⟩
    · exact ih later

private theorem replace_bucket_path_start (uniform : UniformPcHead reference bucket)
    {inside : V → Prop} {s t u : V} {a b : Bool} {middle : List V}
    (path : BucketPcPath reference bucket inside s true t b middle) (same : bucket s = bucket u) :
    BucketPcPath reference bucket inside u a t b middle := by
  cases path with
  | single apart edge =>
    have replacement := uniform t s u b (Ne.symm apart) same (PcIncidence.reverse edge)
    exact .single (same ▸ apart) (PcIncidence.reverse (PcIncidence.drop_required_head replacement))
  | prepend apart distinct noRepeat edge inX tail =>
    have replacement := uniform _ s u true (Ne.symm apart) same (PcIncidence.reverse edge)
    exact .prepend (same ▸ apart) (same ▸ distinct)
      (fun v inMiddle => same ▸ noRepeat v inMiddle)
      (PcIncidence.reverse (PcIncidence.drop_required_head replacement)) inX tail

/-- The path shortening in the bucket-path lemma, part 3.
All retained path vertices lie in distinct original circle buckets. -/
theorem pc_path_has_distinct_bucket_representatives
    (membership : BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (path : PcPath reference inside s a t b middle) (apart : bucket s ≠ bucket t) :
    ∃ short, BucketPcPath reference bucket inside s a t b short := by
  classical
  induction path with
  | single _ edge => exact ⟨[], .single apart edge⟩
  | @prepend s x t middle a b _ _ _ edge inX _ ih =>
    have separate : bucket s ≠ bucket x := by
      intro joined
      exact ((membership s x edge.1).mp joined).1 (edge.2.2.2.2 rfl)
    by_cases finalBucket : bucket x = bucket t
    · exact ⟨[], .single apart (PcIncidence.drop_required_head (uniform s x t a separate finalBucket edge))⟩
    · obtain ⟨short, remaining⟩ := ih finalBucket
      by_cases revisits : ∃ v ∈ short, bucket s = bucket v
      · obtain ⟨v, member, same⟩ := revisits
        obtain ⟨tail, fromV⟩ := tail_at_internal remaining member
        exact ⟨tail, replace_bucket_path_start uniform fromV same.symm⟩
      · exact ⟨x :: short, .prepend separate apart
          (fun v member same => revisits ⟨v, member, same⟩) edge inX remaining⟩

#print axioms pc_path_has_distinct_bucket_representatives

end CtfLean.PAGParallelBucketPcPaths
