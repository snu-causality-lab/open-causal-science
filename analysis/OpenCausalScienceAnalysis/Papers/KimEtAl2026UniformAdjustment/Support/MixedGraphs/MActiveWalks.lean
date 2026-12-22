import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MSeparation

/-!
# Removing loops from m-active walks

When splicing a repeated vertex creates a new collider, the discarded
closed walk either already activates one occurrence of that vertex, or
starts and ends with tails. Such a closed walk contains an active collider
reachable along a directed prefix, so the new collider is also open.
-/

namespace CtfLean.MActiveWalks

open BowDownward MSeparation MaximalProjectionCompletion

variable {V : Type} {g : Diagram V} {condition : V → Prop}

private theorem tail_edge_into_head {x y : V} {last : Bool}
    (edge : markedEdge g x false y last) : last = true ∧ g.directed x y := by
  rcases edge with ⟨_, isHead, directed⟩ | ⟨disallowed, _⟩ | ⟨disallowed, _⟩
  · exact ⟨isHead, directed⟩
  · cases disallowed
  · cases disallowed

/-- If both endpoint marks of an active walk are tails, following the
starting tail must meet an open collider before reaching its endpoint. -/
theorem two_tails_activate_source {s t : V} {a b : Bool} {inside : List V}
    (path : MixedWalk g (ActiveAt g condition) s a t b inside)
    (firstTail : a = false) (lastTail : b = false) : AncestorOfCondition g condition s := by
  induction path with
  | @edge x y a b mark =>
    subst a
    subst b
    exact Bool.noConfusion (tail_edge_into_head mark).1
  | @prepend x next stop a incoming outgoing b inside mark opens suffix ih =>
    subst a
    obtain ⟨rfl, nextEdge⟩ := tail_edge_into_head mark
    have firstStep := Ancestor.tail (.refl x) nextEdge
    have nextOpen : AncestorOfCondition g condition next := by
      cases outgoing with
      | false => exact ih rfl lastTail
      | true => exact opens.1 ⟨rfl, rfl⟩
    obtain ⟨chosen, included, path⟩ := nextOpen
    exact ⟨chosen, included, ancestor_trans firstStep path⟩

private theorem true_and_not_collider_other_false {a b : Bool}
    (firstHead : a = true) (notBoth : ¬ (a = true ∧ b = true)) : b = false := by
  cases b
  · rfl
  · exact (notBoth ⟨firstHead, rfl⟩).elim

/-- The outer marks of two visits to the same vertex form an active turn. -/
theorem active_turn_of_removing_cycle {v : V} {arrive depart arriveAgain departAgain : Bool}
    {inside : List V}
    (firstTurn : ActiveAt g condition v arrive depart)
    (secondTurn : ActiveAt g condition v arriveAgain departAgain)
    (cycle : MixedWalk g (ActiveAt g condition) v depart v arriveAgain inside) :
    ActiveAt g condition v arrive departAgain := by
  constructor
  · intro bothHeads
    by_cases earlierCollider : arrive = true ∧ depart = true
    · exact firstTurn.1 earlierCollider
    by_cases laterCollider : arriveAgain = true ∧ departAgain = true
    · exact secondTurn.1 laterCollider
    exact two_tails_activate_source cycle
      (true_and_not_collider_other_false bothHeads.1 earlierCollider)
      (true_and_not_collider_other_false bothHeads.2 (fun head => laterCollider ⟨head.2, head.1⟩))
  · intro notCollider inCondition
    have earlierCollider : arrive = true ∧ depart = true := Classical.byContradiction
      (fun no => firstTurn.2 no inCondition)
    have laterCollider : arriveAgain = true ∧ departAgain = true := Classical.byContradiction
      (fun no => secondTurn.2 no inCondition)
    exact notCollider ⟨earlierCollider.1, laterCollider.2⟩

/-- Split at the specified occurrence, even when the same vertex occurs
earlier in the walk. -/
theorem MixedWalk.splitAt {ok : V → Bool → Bool → Prop} {s t v : V} {a b : Bool}
    (before after : List V) (walk : MixedWalk g ok s a t b (before ++ v :: after)) :
    ∃ i o, MixedWalk g ok s a v i before ∧ ok v i o ∧ MixedWalk g ok v o t b after := by
  induction before generalizing s a with
  | nil =>
    cases walk with
    | prepend mark turn suffix =>
      exact ⟨_, _, .edge mark, turn, suffix⟩
  | cons head preceding ih =>
    cases walk with
    | prepend mark turn suffix =>
      obtain ⟨i, o, first, turnAt, later⟩ := ih suffix
      exact ⟨i, o, .prepend mark turn first, turnAt, later⟩

private theorem split_list_at_member {T : Type} {entries : List T} {element : T}
    (member : element ∈ entries) : ∃ before after, entries = before ++ element :: after := by
  induction entries with
  | nil => exact (List.not_mem_nil member).elim
  | cons top rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨[], rest, rfl⟩
    · obtain ⟨front, back, shape⟩ := ih later
      exact ⟨top :: front, back, congrArg (List.cons top) shape⟩

private theorem duplicate_split {T : Type} {entries : List T} (repeats : ¬ entries.Nodup) :
    ∃ element before middle after, entries = before ++ element :: (middle ++ element :: after) := by
  classical
  induction entries with
  | nil => exact (repeats List.nodup_nil).elim
  | cons top rest ih =>
    by_cases found : top ∈ rest
    · obtain ⟨middle, after, shape⟩ := split_list_at_member found
      exact ⟨top, [], middle, after, congrArg (List.cons top) shape⟩
    · obtain ⟨element, before, middle, after, shape⟩ := ih
        (fun distinct => repeats (List.nodup_cons.mpr ⟨found, distinct⟩))
      exact ⟨element, top :: before, middle, after, congrArg (List.cons top) shape⟩

private theorem vertex_list_nodup {s t : V} (distinct : s ≠ t) {inside : List V}
    (notSource : s ∉ inside) (notTarget : t ∉ inside) (interiorUnique : inside.Nodup) :
    (s :: (inside ++ [t])).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro anywhere
    exact (List.mem_append.mp anywhere).elim notSource (fun atEnd =>
      distinct (List.mem_singleton.mp atEnd))
  · exact List.nodup_append.mpr ⟨interiorUnique, by simp, fun v mem z last eq =>
      notTarget ((eq.trans (List.mem_singleton.mp last)) ▸ mem)⟩

/-- A walk between distinct endpoints is m-active exactly when a simple
m-active path exists for those endpoints. The constructed path may have
different endpoint marks. -/
theorem active_walk_iff_mconnected (g : Diagram V) (condition : V → Prop) (s t : V)
    (different : s ≠ t) : ActiveWalk g condition s t ↔ MConnected g condition s t := by
  classical
  constructor
  · rintro ⟨start, finish, interior, active⟩
    suffices simplify : ∀ size, ∀ (a b : Bool) (inside : List V),
        inside.length = size → MixedWalk g (ActiveAt g condition) s a t b inside →
        MConnected g condition s t from simplify interior.length start finish interior rfl active
    intro size
    refine Nat.lt_wfRel.wf.induction (C := fun len => ∀ (a b : Bool) (inside : List V),
      inside.length = len → MixedWalk g (ActiveAt g condition) s a t b inside →
      MConnected g condition s t) size ?_
    intro len ih a b inside count walk
    by_cases revisitsStart : s ∈ inside
    · obtain ⟨i, o, front, back, split, earlier, turn, later⟩ := walk.split revisitsStart
      apply ih back.length ?_ o b back rfl later
      change back.length < len
      rw [← count, split, List.length_append, List.length_cons]
      omega
    by_cases reachesEndEarly : t ∈ inside
    · obtain ⟨i, o, front, back, split, earlier, turn, later⟩ := walk.split reachesEndEarly
      apply ih front.length ?_ a i front rfl earlier
      change front.length < len
      rw [← count, split, List.length_append, List.length_cons]
      omega
    by_cases unique : inside.Nodup
    · exact ⟨a, b, inside, walk, vertex_list_nodup different revisitsStart reachesEndEarly unique⟩
    obtain ⟨repeated, front, cycleInner, back, shape⟩ := duplicate_split unique
    have original : MixedWalk g (ActiveAt g condition) s a t b
        (front ++ repeated :: (cycleInner ++ repeated :: back)) := shape ▸ walk
    obtain ⟨i, o, initial, firstTurn, later⟩ :=
      MixedWalk.splitAt front (cycleInner ++ repeated :: back) original
    obtain ⟨i', o', loop, secondTurn, final⟩ := MixedWalk.splitAt cycleInner back later
    have splice := initial.join (active_turn_of_removing_cycle firstTurn secondTurn loop) final
    apply ih (front ++ repeated :: back).length ?_ a b (front ++ repeated :: back) rfl splice
    change (front ++ repeated :: back).length < len
    rw [← count, shape]
    simp only [List.length_append, List.length_cons]
    omega
  · rintro ⟨a, b, inside, active, _⟩
    exact ⟨a, b, inside, active⟩

#print axioms two_tails_activate_source
#print axioms active_turn_of_removing_cycle
#print axioms active_walk_iff_mconnected

end CtfLean.MActiveWalks
