import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelAncestry

/-! The selected-source reachability argument in Appendix G. The
orientation hypothesis is precisely the bucket part of the standard
orientation construction. Deletions are chosen after the orientation. -/

namespace CtfLean.PAGBucketReachability

open IntrinsicSinks PAGParallelAncestry

variable {V Bucket : Type}

def OneSourcePerBucket (bucket : V → Bucket) (selected : V → Prop) : Prop :=
  ∀ a b, selected a → selected b → bucket a = bucket b → a = b

/-- These are the properties of the standard orientation used in the
reachability proof. Internal circles become directed edges and the
internal orientation has no unshielded collider. An outside possible
parent points into every member of the target bucket. -/
structure BucketOrientation (bucket : V → Bucket) (possible directed : V → V → Prop)
    (selected : V → Prop) : Prop where
  internal : ∀ a b, bucket a = bucket b → possible a b → directed a b ∨ directed b a
  parentsAdjacent : ∀ a b c, bucket a = bucket c → bucket b = bucket c →
    directed a c → directed b c → a = b ∨ directed a b ∨ directed b a
  chosenSource : ∀ a b, selected b → bucket a = bucket b → ¬ directed a b
  outside : ∀ a b c, bucket a ≠ bucket b → bucket b = bucket c →
    possible a b → directed a c

private theorem parent_of_reached_vertex {directed : V → V → Prop} {allowed : V → Prop} {s t : V}
    (start : allowed s) (source : ∀ a, allowed a → ¬ directed a s)
    (shielded : ∀ a b c, allowed a → allowed b → allowed c →
      directed a c → directed b c → a = b ∨ directed a b ∨ directed b a)
    (route : Walk (fun a b => directed a b ∧ allowed b) s t) :
    ∀ a, allowed a → directed a t → ReachWithin directed allowed s a := by
  induction route with
  | refl =>
    intro a present incoming
    exact (source a present incoming).elim
  | @tail prev last earlier edge ih =>
    intro a present incoming
    have directedEarlier : ReachWithin directed allowed s prev := ⟨start, earlier⟩
    rcases shielded prev a last directedEarlier.target present edge.2 edge.1 incoming with same | fwd | bwd
    · exact same ▸ directedEarlier
    · exact directedEarlier.tail fwd present
    · exact ih a present bwd

private theorem extend_inside_bucket {bucket : V → Bucket} {possible directed : V → V → Prop}
    {selected allowed : V → Prop} (orientation : BucketOrientation bucket possible directed selected)
    {s a b : V} (chosen : selected s)
    (earlier : ReachWithin directed (fun x => allowed x ∧ bucket x = bucket s) s a)
    (last : possible a b) (keep : allowed b) (same : bucket a = bucket b) :
    ReachWithin directed (fun x => allowed x ∧ bucket x = bucket s) s b := by
  have inside : bucket b = bucket s := same.symm.trans earlier.target.2
  rcases orientation.internal a b same last with forward | backward
  · exact earlier.tail forward ⟨keep, inside⟩
  · exact parent_of_reached_vertex (allowed := fun x : V => allowed x ∧ bucket x = bucket s) earlier.1
      (fun p admitted => orientation.chosenSource p s chosen admitted.2)
      (fun p q r pOK qOK rOK first second => orientation.parentsAdjacent p q r
        (pOK.2.trans rOK.2.symm) (qOK.2.trans rOK.2.symm) first second)
      earlier.2 b ⟨keep, inside⟩ backward

private def Routed (bucket : V → Bucket) (directed : V → V → Prop)
    (selected allowed : V → Prop) (s t : V) : Prop :=
  (selected s ∧ ReachWithin directed (fun x => allowed x ∧ bucket x = bucket s) s t) ∨
  ∃ p, ReachWithin directed allowed s p ∧ (∀ x, bucket t = bucket x → directed p x) ∧ allowed t

private theorem routed_reaches {bucket : V → Bucket} {directed : V → V → Prop}
    {selected allowed : V → Prop} {s t : V} (route : Routed bucket directed selected allowed s t) :
    ReachWithin directed allowed s t := by
  rcases route with ⟨_, inFirst⟩ | ⟨p, before, enters, keep⟩
  · exact inFirst.weaken (fun _ present => present.1)
  · exact before.tail (enters t rfl) keep

private theorem extend_routed {bucket : V → Bucket} {possible directed : V → V → Prop}
    {selected allowed : V → Prop} (orientation : BucketOrientation bucket possible directed selected)
    {s a b : V} (prefixRoute : Routed bucket directed selected allowed s a)
    (edge : possible a b) (keep : allowed b) : Routed bucket directed selected allowed s b := by
  classical
  by_cases same : bucket a = bucket b
  · rcases prefixRoute with ⟨chosen, inside⟩ | ⟨p, before, enters, _⟩
    · exact .inl ⟨chosen, extend_inside_bucket orientation chosen inside edge keep same⟩
    · exact .inr ⟨p, before, fun x equal => enters x (same.trans equal), keep⟩
  · exact .inr ⟨a, routed_reaches prefixRoute, fun x equal => orientation.outside a b x same equal edge, keep⟩

private theorem routed_along_walk {bucket : V → Bucket} {possible directed : V → V → Prop}
    {selected allowed : V → Prop} (orientation : BucketOrientation bucket possible directed selected)
    {s a b : V} (walk : Walk (fun u v => possible u v ∧ allowed v) a b)
    (beginning : Routed bucket directed selected allowed s a) :
    Routed bucket directed selected allowed s b := by
  induction walk with
  | refl => exact beginning
  | tail _ edge ih => exact extend_routed orientation ih edge.1 edge.2

/-- Once the selected source is fixed in the orientation, each possible
route is realized after any vertex deletion, in the very same orientation. -/
theorem selected_reachability {bucket : V → Bucket} {possible directed : V → V → Prop}
    {selected : V → Prop} (orientation : BucketOrientation bucket possible directed selected)
    {allowed : V → Prop} {s t : V} (chosen : selected s)
    (path : ReachWithin possible allowed s t) : ReachWithin directed allowed s t :=
  routed_reaches (routed_along_walk orientation path.2 (.inl ⟨chosen, ReachWithin.refl ⟨path.1, rfl⟩⟩))

/-- A vertex with an immediate cross-bucket exit needs no source choice
in its own bucket. Later buckets are bypassed by their incoming parent. -/
theorem reaches_after_immediate_exit {bucket : V → Bucket} {possible directed : V → V → Prop}
    {selected : V → Prop} (orientation : BucketOrientation bucket possible directed selected)
    {allowed : V → Prop} {s entry t : V} (keep : allowed s)
    (first : possible s entry) (outside : bucket s ≠ bucket entry)
    (rest : ReachWithin possible allowed entry t) : ReachWithin directed allowed s t :=
  routed_reaches (routed_along_walk orientation rest.2
    (.inr ⟨s, ReachWithin.refl keep, fun x same => orientation.outside s entry x outside same first, rest.1⟩))

/-- The initial part of a selected path can be retained entirely inside
its own bucket, still after the prescribed deletions. -/
theorem reaches_inside_source_bucket {bucket : V → Bucket} {possible directed : V → V → Prop}
    {selected : V → Prop} (orientation : BucketOrientation bucket possible directed selected)
    {allowed : V → Prop} {s t : V} (chosen : selected s)
    (path : ReachWithin possible (fun x => allowed x ∧ bucket x = bucket s) s t) :
    ReachWithin directed (fun x => allowed x ∧ bucket x = bucket s) s t := by
  obtain ⟨start, walk⟩ := path
  induction walk with
  | refl => exact ReachWithin.refl start
  | tail _ edge ih =>
    exact extend_inside_bucket orientation chosen ih edge.1 edge.2.1 (ih.target.2.trans edge.2.2.symm)

#print axioms selected_reachability
#print axioms reaches_after_immediate_exit
#print axioms reaches_inside_source_bucket

end CtfLean.PAGBucketReachability
