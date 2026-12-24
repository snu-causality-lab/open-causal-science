import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelBucketPcPaths

/-! Two cover vertices in different buckets share an invisible
definite-collider path inside the prefix. -/

namespace CtfLean.PAGParallelPrefixCoverPaths

open BowDownward LatentProjection PAGVisibleColliderTransfer LoyalMAGCompletion
open PAGParallelPrefixPc PAGParallelBucketPcPaths PAGParallelPrefixMarginals PAGRootedCompletion

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

/-- Walk form of the same PC path, used to join the two retargeted
prefix paths and erase any loop at their first common vertex. -/
inductive PcWalk (reference : Diagram V) (inside : V → Prop) :
    V → Bool → V → Bool → List V → Prop
  | single : PcIncidence reference s a t b → PcWalk reference inside s a t b []
  | prepend : PcIncidence reference s a x true → inside x → PcWalk reference inside x true t b middle →
      PcWalk reference inside s a t b (x :: middle)

theorem PcWalk.join {inside : V → Prop} {s x t : V} {a incoming b : Bool} {first last : List V}
    (left : PcWalk reference inside s a x incoming first) (head : incoming = true) (meets : inside x)
    (right : PcWalk reference inside x true t b last) :
    PcWalk reference inside s a t b (first ++ x :: last) := by
  induction left with
  | single edge => exact .prepend (head ▸ edge) meets right
  | prepend edge admitted _ ih => exact .prepend edge admitted (ih head meets right)

theorem PcWalk.reverse {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (path : PcWalk reference inside s a t b middle) : PcWalk reference inside t b s a middle.reverse := by
  induction path with
  | single edge => exact .single (PcIncidence.reverse edge)
  | prepend edge admitted _ ih =>
    simpa only [List.reverse_cons] using ih.join rfl admitted (.single (PcIncidence.reverse edge))

private theorem tail_at_internal {inside : V → Prop} {s t v : V} {a b : Bool} {middle : List V}
    (path : PcPath reference inside s a t b middle) (present : v ∈ middle) :
    ∃ tail, PcPath reference inside v true t b tail := by
  induction path with
  | single _ _ => exact (List.not_mem_nil present).elim
  | prepend _ _ _ _ _ rest ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact ⟨_, rest⟩
    · exact ih later

private theorem reduce_walk {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (walk : PcWalk reference inside s a t b middle) (apart : s ≠ t) :
    ∃ nextA nextB short, PcPath reference inside s nextA t nextB short ∧
      (a = true → nextA = true) ∧ (b = true → nextB = true) := by
  classical
  induction walk with
  | single edge => exact ⟨_, _, [], .single apart edge, id, id⟩
  | @prepend s a x t b middle edge admitted _ ih =>
    by_cases endHere : x = t
    · subst x
      exact ⟨a, true, [], .single apart edge, id, fun _ => rfl⟩
    · obtain ⟨atX, atT, short, path, keepsX, keepsT⟩ := ih endHere
      have head : atX = true := keepsX rfl
      subst atX
      by_cases startHere : s = x
      · subst x
        exact ⟨true, atT, short, path, fun _ => rfl, keepsT⟩
      · by_cases later : s ∈ short
        · obtain ⟨tail, shortened⟩ := tail_at_internal path later
          exact ⟨true, atT, tail, shortened, fun _ => rfl, keepsT⟩
        · exact ⟨a, atT, x :: short, .prepend startHere apart later edge admitted path, id, keepsT⟩

private theorem relax_path_marks {inside : V → Prop} {s t : V} {a b a' b' : Bool} {middle : List V}
    (path : PcPath reference inside s a' t b' middle)
    (keepsStart : a = true → a' = true) (keepsEnd : b = true → b' = true) :
    PcPath reference inside s a t b middle := by
  induction path generalizing a b with
  | single apart edge =>
    exact .single apart ⟨edge.1, edge.2.1, edge.2.2.1,
      fun need => edge.2.2.2.1 (keepsStart need), fun need => edge.2.2.2.2 (keepsEnd need)⟩
  | prepend first distinct absent edge admitted _ ih =>
    exact .prepend first distinct absent
      ⟨edge.1, edge.2.1, edge.2.2.1, fun need => edge.2.2.2.1 (keepsStart need), edge.2.2.2.2⟩
      admitted (ih (a := true) id keepsEnd)

private theorem shorten_walk {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (walk : PcWalk reference inside s a t b middle) (apart : s ≠ t) :
    ∃ short, PcPath reference inside s a t b short := by
  obtain ⟨_, _, short, path, left, right⟩ := reduce_walk walk apart
  exact ⟨short, relax_path_marks path left right⟩

private theorem stop_at_bucket {inside : V → Prop} {s t pivot : V} {a b : Bool} {middle : List V}
    (path : PcPath reference inside s a t b middle) (startInside : inside s) (endInside : inside t)
    (outside : bucket s ≠ bucket pivot) (target : bucket t = bucket pivot)
    (uniform : UniformPcHead reference bucket)
    (enters : ∀ p x, inside p → inside x → bucket p ≠ bucket pivot → bucket x = bucket pivot →
      GraphAdj reference p x → InvariantHead reference p x) :
    ∃ shortened, PcWalk reference inside s a pivot true shortened := by
  classical
  induction path with
  | single _ edge =>
    have incoming : PcIncidence reference _ _ _ true :=
      ⟨edge.1, edge.2.1, edge.2.2.1, edge.2.2.2.1,
        fun _ => enters _ _ startInside endInside outside target edge.1⟩
    exact ⟨[], .single (uniform _ _ pivot _ (fun same => outside (same.trans target)) target incoming)⟩
  | @prepend s x t middle a b _ _ _ edge admitted _ ih =>
    by_cases entersNow : bucket x = bucket pivot
    · exact ⟨[], .single (uniform s x pivot a (fun same => outside (same.trans entersNow)) entersNow edge)⟩
    · obtain ⟨short, remainder⟩ := ih admitted endInside entersNow target
      exact ⟨x :: short, .prepend edge admitted remainder⟩

private theorem cover_sources_join {inside : V → Prop} {s t pivot endS endT : V}
    (uniform : UniformPcHead reference bucket)
    (enters : ∀ p x, inside p → inside x → bucket p ≠ bucket pivot → bucket x = bucket pivot →
      GraphAdj reference p x → InvariantHead reference p x)
    (pivotInside : inside pivot) (different : bucket s ≠ bucket t)
    (left : PcRelated reference inside s endS) (leftEnds : bucket endS = bucket pivot)
    (right : PcRelated reference inside t endT) (rightEnds : bucket endT = bucket pivot) :
    ∃ middle, PcPath reference inside s false t false middle := by
  classical
  have leftWalk : ∀ x, bucket x = bucket pivot → bucket s ≠ bucket pivot →
      ∃ list, PcWalk reference inside s false x true list := by
    intro x inBucket outside
    rcases left.2.2 with equal | ⟨middle, path⟩
    · exact (outside (congrArg bucket equal |>.trans leftEnds)).elim
    · refine stop_at_bucket path left.1 left.2.1 (fun same => outside (same.trans inBucket))
        (leftEnds.trans inBucket.symm) uniform ?_
      exact fun p x' hp hx apart joined edge =>
        enters p x' hp hx (fun same => apart (same.trans inBucket.symm)) (joined.trans inBucket) edge
  have rightWalk : ∀ x, bucket x = bucket pivot → bucket t ≠ bucket pivot →
      ∃ list, PcWalk reference inside t false x true list := by
    intro x inBucket outside
    rcases right.2.2 with equal | ⟨middle, path⟩
    · exact (outside (congrArg bucket equal |>.trans rightEnds)).elim
    · refine stop_at_bucket path right.1 right.2.1 (fun same => outside (same.trans inBucket))
        (rightEnds.trans inBucket.symm) uniform ?_
      exact fun p x' hp hx apart joined edge =>
        enters p x' hp hx (fun same => apart (same.trans inBucket.symm)) (joined.trans inBucket) edge
  have apart : s ≠ t := fun same => different (congrArg bucket same)
  by_cases leftFinishes : bucket s = bucket pivot
  · have rightOutside : bucket t ≠ bucket pivot := fun same => different (leftFinishes.trans same.symm)
    obtain ⟨list, path⟩ := rightWalk s leftFinishes rightOutside
    obtain ⟨short, result⟩ := shorten_walk path.reverse apart
    exact ⟨short, relax_path_marks result (by simp) id⟩
  · by_cases rightFinishes : bucket t = bucket pivot
    · obtain ⟨list, path⟩ := leftWalk t rightFinishes leftFinishes
      obtain ⟨short, result⟩ := shorten_walk path apart
      exact ⟨short, relax_path_marks result id (by simp)⟩
    · obtain ⟨_, left⟩ := leftWalk pivot rfl leftFinishes
      obtain ⟨_, right⟩ := rightWalk pivot rfl rightFinishes
      exact shorten_walk (left.join rfl pivotInside right.reverse) apart

set_option maxHeartbeats 1000000 in
/-- The fourth claim of the bucket-path lemma for the exact prefix
cover. Orientations and visibility are taken in the original PAG. -/
theorem prefix_cover_conflicts_have_single_pc_path (uniform : UniformPcHead reference bucket)
    (retained : Finset V) (bucketIndex : V → Nat) (i : Nat)
    (sameIndex : ∀ p x, p ∈ retained → x ∈ retained → (bucket p = bucket x ↔ bucketIndex p = bucketIndex x))
    (order : ∀ p x, p ∈ retained → x ∈ retained → possibleParent reference p x → bucketIndex p ≤ bucketIndex x)
    {s t : V} (apart : bucket s ≠ bucket t)
    (left : prefixPcCover reference retained bucketIndex i s)
    (right : prefixPcCover reference retained bucketIndex i t) :
    ∃ middle, PcPath reference (· ∈ orderedPrefix retained bucketIndex (i + 1)) s false t false middle := by
  classical
  obtain ⟨endS, keptS, newS, viaS⟩ := left
  obtain ⟨endT, keptT, newT, viaT⟩ := right
  let inside := fun x => x ∈ orderedPrefix retained bucketIndex (i + 1)
  have indexNew (x : V) (kept : inside x) (fresh : x ∉ orderedPrefix retained bucketIndex i) :
      bucketIndex x = i := by
    obtain ⟨retainedX, upper⟩ := Finset.mem_filter.mp kept
    have lower : ¬ bucketIndex x < i := fun h => fresh (Finset.mem_filter.mpr ⟨retainedX, h⟩)
    omega
  have inFinal : bucket endT = bucket endS :=
    (sameIndex _ _ (Finset.mem_filter.mp keptT).1 (Finset.mem_filter.mp keptS).1).mpr
      ((indexNew _ keptT newT).trans (indexNew _ keptS newS).symm)
  apply cover_sources_join uniform (pivot := endS) _ keptS apart viaS rfl viaT inFinal
  intro p x keptP keptX notFinal isFinal adjacency
  apply Classical.byContradiction
  intro noHead
  obtain ⟨inP, rankP⟩ := Finset.mem_filter.mp keptP
  obtain ⟨inX, _⟩ := Finset.mem_filter.mp keptX
  have sameRankX := (sameIndex _ _ inX (Finset.mem_filter.mp keptS).1).mp isFinal
  have rankX := sameRankX.trans (indexNew _ keptS newS)
  have notEqual : bucketIndex p ≠ i := fun eq =>
    notFinal ((sameIndex _ _ inP (Finset.mem_filter.mp keptS).1).mpr
      (eq.trans (indexNew _ keptS newS).symm))
  have reverseAdj : GraphAdj reference x p := by
    rcases adjacency with edge | back | spouse
    · exact .inr (.inl edge)
    · exact .inl back
    · exact .inr (.inr (spouse.elim Or.inr Or.inl))
  have backwards := order x p inX inP ⟨reverseAdj, noHead⟩
  omega

#print axioms prefix_cover_conflicts_have_single_pc_path

end CtfLean.PAGParallelPrefixCoverPaths
