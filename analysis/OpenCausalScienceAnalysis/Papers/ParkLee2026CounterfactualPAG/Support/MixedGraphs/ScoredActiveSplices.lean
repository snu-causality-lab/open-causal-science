import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MinimalPathOrdered

/-! Splicing marked active routes with exact length and collider scores. -/

namespace CtfLean.ScoredActiveSplices

open BowDownward MSeparation MActiveWalks ClosestActivePaths

variable {V : Type} {g : Diagram V} {condition : V → Prop}

noncomputable def turnCost (g : Diagram V) (condition : V → Prop)
    (v : V) (incoming outgoing : Bool) : Nat :=
  if incoming && outgoing then activationDistance g condition v else 0

theorem turnCost_comm (g : Diagram V) (condition : V → Prop) (v : V) (a b : Bool) :
    turnCost g condition v a b = turnCost g condition v b a := by
  simp only [turnCost, Bool.and_comm]

theorem reverse_active_turn {x : V} {i j : Bool} (allowed : ActiveAt g condition x i j) :
    ActiveAt g condition x j i :=
  ⟨fun both => allowed.1 ⟨both.2, both.1⟩, fun missing => allowed.2 fun both => missing ⟨both.2, both.1⟩⟩

theorem flip_marked_edge {x y : V} {i j : Bool} (edge : markedEdge g x i y j) :
    markedEdge g y j x i := by
  rcases edge with ⟨rfl, rfl, forward⟩ | ⟨rfl, rfl, backward⟩ | ⟨rfl, rfl, spouse⟩
  · exact .inr (.inl ⟨rfl, rfl, forward⟩)
  · exact .inl ⟨rfl, rfl, backward⟩
  · exact .inr (.inr ⟨rfl, rfl, spouse.elim Or.inr Or.inl⟩)

theorem scored_join {x y z : V} {i arrive leave j : Bool}
    {before after : List V} {frontCost backCost : Nat}
    (first : ScoredActive g condition x i y arrive before frontCost)
    (turn : ActiveAt g condition y arrive leave)
    (last : ScoredActive g condition y leave z j after backCost) :
    ScoredActive g condition x i z j (before ++ y :: after)
      (frontCost + turnCost g condition y arrive leave + backCost) := by
  induction first with
  | direct e =>
    simpa only [Nat.zero_add, List.nil_append, turnCost] using ScoredActive.prepend e turn last
  | prepend e accepted _ ih =>
    simpa only [List.cons_append, Nat.add_assoc] using ScoredActive.prepend e accepted (ih turn last)

theorem scored_reverse {x y : V} {i j : Bool} {inside : List V} {cost : Nat}
    (path : ScoredActive g condition x i y j inside cost) :
    ScoredActive g condition y j x i inside.reverse cost := by
  induction path with
  | direct e => exact .direct (flip_marked_edge e)
  | prepend e allowed _ ih =>
    have reversed := scored_join ih (reverse_active_turn allowed) (.direct (flip_marked_edge e))
    rw [turnCost_comm] at reversed
    simpa only [List.reverse_cons, Nat.add_zero, Nat.zero_add, Nat.add_comm, turnCost] using reversed

theorem scored_split_at {s t x : V} {i j : Bool} {total : Nat}
    (before after : List V) (path : ScoredActive g condition s i t j (before ++ x :: after) total) :
    ∃ incoming outgoing leftCost rightCost,
      ScoredActive g condition s i x incoming before leftCost ∧ ActiveAt g condition x incoming outgoing ∧
      ScoredActive g condition x outgoing t j after rightCost ∧
      total = leftCost + turnCost g condition x incoming outgoing + rightCost := by
  induction before generalizing s i total with
  | nil =>
    cases path with
    | prepend e accepted suffix =>
      exact ⟨_, _, 0, _, .direct e, accepted, suffix, by simp only [Nat.zero_add, turnCost]⟩
  | cons v earlier ih =>
    cases path with
    | prepend e accepted suffix =>
      obtain ⟨incoming, outgoing, leftCost, rightCost, initial, turn, after, sum⟩ := ih suffix
      exact ⟨incoming, outgoing, _, rightCost, .prepend e accepted initial, turn, after, by
        simp only [sum, Nat.add_assoc]⟩

private theorem repeat_split {inside : List V} (repeated : ¬ inside.Nodup) :
    ∃ v before loop after, inside = before ++ v :: (loop ++ v :: after) := by
  classical
  induction inside with
  | nil => exact (repeated List.nodup_nil).elim
  | cons h rest ih =>
    by_cases present : h ∈ rest
    · obtain ⟨before, after, form⟩ := List.append_of_mem present
      exact ⟨h, [], before, after, congrArg (List.cons h) form⟩
    · have leftovers : ¬ rest.Nodup := fun simple =>
        repeated (List.nodup_cons.mpr ⟨present, simple⟩)
      obtain ⟨v, before, loop, after, shape⟩ := ih leftovers
      exact ⟨v, h :: before, loop, after, congrArg (List.cons h) shape⟩

theorem repeated_active_walk_has_shorter_walk {s t : V} {i j : Bool} {inside : List V}
    (path : MixedWalk g (ActiveAt g condition) s i t j inside) (distinct : s ≠ t)
    (repeated : ¬ (s :: (inside ++ [t])).Nodup) :
    ∃ i' j' shorter, MixedWalk g (ActiveAt g condition) s i' t j' shorter ∧
      shorter.length < inside.length := by
  classical
  by_cases sRecur : s ∈ inside
  · obtain ⟨head, tail, before, after, form, first, turn, later⟩ := path.split sRecur
    refine ⟨tail, j, after, later, ?_⟩
    rw [form, List.length_append, List.length_cons]
    omega
  by_cases tRecur : t ∈ inside
  · obtain ⟨head, tail, before, after, form, first, turn, later⟩ := path.split tRecur
    refine ⟨i, head, before, first, ?_⟩
    rw [form, List.length_append, List.length_cons]
    omega
  have innerRepeat : ¬ inside.Nodup := by
    intro simple
    apply repeated
    refine List.nodup_cons.mpr ⟨fun e => (List.mem_append.mp e).elim sRecur
      (fun eq => distinct (List.mem_singleton.mp eq)), ?_⟩
    exact List.nodup_append.mpr ⟨simple, by simp, fun _ mem _ eqList equal =>
      tRecur ((equal.trans (List.mem_singleton.mp eqList)) ▸ mem)⟩
  obtain ⟨v, before, loop, after, insideShape⟩ := repeat_split innerRepeat
  obtain ⟨head, tail, first, turn, later⟩ := MixedWalk.splitAt before (loop ++ v :: after) (insideShape ▸ path)
  obtain ⟨inAgain, outAgain, cycle, again, finish⟩ := MixedWalk.splitAt loop after later
  have removed := first.join (active_turn_of_removing_cycle turn again cycle) finish
  refine ⟨i, j, before ++ v :: after, removed, ?_⟩
  rw [insideShape]
  simp only [List.length_append, List.length_cons]
  omega

theorem active_walk_has_simple_path_of_no_greater_length
    {s t : V} {i j : Bool} {inside : List V} (distinct : s ≠ t)
    (walk : MixedWalk g (ActiveAt g condition) s i t j inside) :
    ∃ i' j' shorter, MixedWalk g (ActiveAt g condition) s i' t j' shorter ∧
      (s :: (shorter ++ [t])).Nodup ∧ shorter.length ≤ inside.length := by
  classical
  generalize size : inside.length = n
  induction n using Nat.strongRecOn generalizing i j inside with
  | ind n ih =>
    by_cases simple : (s :: (inside ++ [t])).Nodup
    · exact ⟨i, j, inside, walk, simple, Nat.le_of_eq size⟩
    · obtain ⟨i', j', shortened, route, shorter⟩ :=
        repeated_active_walk_has_shorter_walk walk distinct simple
      obtain ⟨a, b, short, actual, distinctVertices, le⟩ := ih shortened.length
        (size ▸ shorter) route rfl
      exact ⟨a, b, short, actual, distinctVertices, Nat.le_trans le (Nat.le_of_lt (size ▸ shorter))⟩

/-- A proposed alternative which is no longer than a closest path
cannot repeat a vertex. A repeated vertex could be removed, contradicting
the length half of closest-path minimality. -/
theorem closest_path_forbids_nonsimple_alternatives
    {s t : V} {i j i' j' : Bool} {inside proposed : List V} {cost : Nat}
    (closest : ClosestActive g condition s i t j inside cost)
    (route : MixedWalk g (ActiveAt g condition) s i' t j' proposed)
    (shortEnough : proposed.length ≤ inside.length) :
    (s :: (proposed ++ [t])).Nodup := by
  classical
  apply Classical.byContradiction
  intro repeats
  have distinct : s ≠ t := fun eq =>
    (List.nodup_cons.mp closest.simple).1 (List.mem_append_right _ (List.mem_singleton.mpr eq))
  obtain ⟨l, r, reduced, shortened, strict⟩ := repeated_active_walk_has_shorter_walk route distinct repeats
  obtain ⟨l', r', proposal, actual, simple, noGrow⟩ :=
    active_walk_has_simple_path_of_no_greater_length distinct shortened
  obtain ⟨otherScore, scored⟩ := active_path_has_score actual
  have lower := (closest.least l' r' proposal otherScore scored simple).1
  omega

#print axioms scored_join
#print axioms scored_reverse
#print axioms scored_split_at
#print axioms closest_path_forbids_nonsimple_alternatives

end CtfLean.ScoredActiveSplices
