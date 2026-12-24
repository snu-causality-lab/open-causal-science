import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ShortestDirectedRoutes

/-! Shortcut obstruction on a minimal m-connecting path,
following Ali–Richardson–Spirtes (2009), Lemma 3.19. -/

namespace CtfLean.MinimalActiveSplices

open BowDownward LatentProjection MSeparation MActiveWalks ShortestDirectedRoutes

variable {V : Type} {g : Diagram V} {condition : V → Prop}

structure MinimalActive (g : Diagram V) (condition : V → Prop) (s t : V) (inside : List V) : Prop where
  simple : (s :: (inside ++ [t])).Nodup
  active : ∃ i j, MixedWalk g (ActiveAt g condition) s i t j inside
  minimum : ∀ smaller i j, smaller.Sublist inside → smaller.length < inside.length →
    ¬ MixedWalk g (ActiveAt g condition) s i t j smaller

theorem minimal_active_exists {s t : V} (connected : MConnected g condition s t) :
    ∃ inside, MinimalActive g condition s t inside := by
  let admits (n : Nat) := ∃ (i j : Bool) (inside : List V),
    MixedWalk g (ActiveAt g condition) s i t j inside ∧
      (s :: (inside ++ [t])).Nodup ∧ inside.length = n
  obtain ⟨i, j, inside, path, simple⟩ := connected
  have someLength : ∃ n, admits n := ⟨inside.length, i, j, inside, path, simple, rfl⟩
  obtain ⟨n, ⟨l, r, chosen, witness, noRepeat, length⟩, least⟩ := nat_minimum someLength
  refine ⟨chosen, ⟨noRepeat, ⟨l, r, witness⟩, ?_⟩⟩
  intro smaller i j subsequence strict path
  have smallerSimple := ((subsequence.append (List.Sublist.refl [t])).cons_cons s).nodup noRepeat
  have enough := least smaller.length ⟨i, j, smaller, path, smallerSimple, rfl⟩
  omega

/-- A path prefix whose last vertex is either the source itself or an
interior vertex with an active turn. The stored list includes that vertex
only in the interior case. -/
inductive Before (g : Diagram V) (condition : V → Prop) :
    V → V → List V → Bool → Prop
  | atEndpoint (v : V) (mark : Bool) : Before g condition v v [] mark
  | atInterior : MixedWalk g (ActiveAt g condition) s i x incoming earlier →
      ActiveAt g condition x incoming outgoing →
      Before g condition s x (earlier ++ [x]) outgoing

def ConditionedColliderBefore (g : Diagram V) (condition : V → Prop)
    (s x : V) (earlier : List V) (departure : Bool) : Prop :=
  ∃ inner mark, earlier = inner ++ [x] ∧
    MixedWalk g (ActiveAt g condition) s mark x true inner ∧ departure = true ∧ condition x

private theorem forbidden_head_at_ancestor (mag : BaseMAG g) {x y : V} {mark : Bool}
    (head : markedEdge g x true y mark) : ¬ Ancestor g.directed x y := by
  rcases head with ⟨no, _⟩ | ⟨_, _, backward⟩ | ⟨_, _, spouse⟩
  · cases no
  · exact mag.acyclic y x backward
  · exact (mag.ancestral x y spouse).1

private theorem marked_flip {x y : V} {i j : Bool} (edge : markedEdge g x i y j) :
    markedEdge g y j x i := by
  rcases edge with ⟨rfl, rfl, direct⟩ | ⟨rfl, rfl, backward⟩ | ⟨rfl, rfl, spouses⟩
  · exact .inr (.inl ⟨rfl, rfl, direct⟩)
  · exact .inl ⟨rfl, rfl, backward⟩
  · exact .inr (.inr ⟨rfl, rfl, spouses.elim Or.inr Or.inl⟩)

private theorem from_tail_directed {x y : V} {mark : Bool}
    (edge : markedEdge g x false y mark) : g.directed x y := by
  rcases edge with ⟨_, _, direct⟩ | ⟨no, _⟩ | ⟨no, _⟩
  · exact direct
  · cases no
  · cases no

private theorem chord_available {x y : V} (adjacent : GraphAdj g x y) :
    ∃ i j, markedEdge g x i y j := by
  rcases adjacent with direct | backward | spouse
  · exact ⟨false, true, .inl ⟨rfl, rfl, direct⟩⟩
  · exact ⟨true, false, .inr (.inl ⟨rfl, rfl, backward⟩)⟩
  · exact ⟨true, true, .inr (.inr ⟨rfl, rfl, spouse⟩)⟩

private theorem boundary_or_collider_parent (mag : BaseMAG g)
    {s x y : V} {inside between : List V} {oldLeave newLeave oldArrival newArrival : Bool}
    (before : Before g condition s x inside oldLeave)
    (middle : MixedWalk g (ActiveAt g condition) x oldLeave y oldArrival between)
    (chord : markedEdge g x newLeave y newArrival) :
    Before g condition s x inside newLeave ∨
      (ConditionedColliderBefore g condition s x inside oldLeave ∧ g.directed x y) := by
  classical
  cases before with
  | atEndpoint _ => exact .inl (.atEndpoint _ newLeave)
  | atInterior preceding oldTurn =>
    rename_i start incoming earlier
    by_cases works : ActiveAt g condition x incoming newLeave
    · exact .inl (.atInterior preceding works)
    right
    have notNewCollider : ¬ (incoming = true ∧ newLeave = true) := by
      rintro ⟨rfl, rfl⟩
      have canOpen : ¬ AncestorOfCondition g condition x := fun existsCondition =>
        works ⟨fun _ => existsCondition, fun notBoth => (notBoth ⟨rfl, rfl⟩).elim⟩
      have oldLeavesTail : oldLeave = false := by
        cases oldLeave
        · rfl
        · exact (canOpen (oldTurn.1 ⟨rfl, rfl⟩)).elim
      have reaches := (tail_reaches_endpoint_or_condition middle oldLeavesTail).resolve_right canOpen
      exact forbidden_head_at_ancestor mag chord reaches
    have atX : condition x := Classical.byContradiction fun absent =>
      works ⟨fun both => (notNewCollider both).elim, fun _ => absent⟩
    have oldBoth : incoming = true ∧ oldLeave = true := Classical.byContradiction fun notBoth =>
      oldTurn.2 notBoth atX
    obtain ⟨rfl, rfl⟩ := oldBoth
    have tail : newLeave = false := by
      cases newLeave
      · rfl
      · exact (notNewCollider ⟨rfl, rfl⟩).elim
    subst newLeave
    exact ⟨⟨earlier, start, rfl, preceding, rfl, atX⟩, from_tail_directed chord⟩

private theorem attach_left
    {s x y : V} {earlier between : List V} {leave arrive : Bool}
    (left : Before g condition s x earlier leave)
    (route : MixedWalk g (ActiveAt g condition) x leave y arrive between) :
    ∃ start, MixedWalk g (ActiveAt g condition) s start y arrive (earlier ++ between) := by
  cases left with
  | atEndpoint _ => exact ⟨leave, route⟩
  | atInterior initial acceptable =>
    exact ⟨_, by
      simpa only [List.append_assoc, List.singleton_append] using initial.join acceptable route⟩

/-- An adjacent nonconsecutive pair cuts a minimal active path only if
one of the two boundary vertices is a conditioned collider and a parent
of the other endpoint of the shortcut. The path is supplied at the two
cuts, allowing either cut to be an endpoint. -/
theorem shortcut_requires_conditioned_collider_parent (mag : BaseMAG g)
    {s t x y : V} {earlier between later : List V} {departure arrival : Bool}
    (least : MinimalActive g condition s t (earlier ++ between ++ later))
    (left : Before g condition s x earlier departure)
    (middle : MixedWalk g (ActiveAt g condition) x departure y arrival between)
    (right : Before g condition t y later.reverse arrival)
    (nonconsecutive : between ≠ []) (adjacent : GraphAdj g x y) :
    (ConditionedColliderBefore g condition s x earlier departure ∧ g.directed x y) ∨
      (ConditionedColliderBefore g condition t y later.reverse arrival ∧ g.directed y x) := by
  obtain ⟨newLeave, newArrival, chord⟩ := chord_available adjacent
  rcases boundary_or_collider_parent mag left middle chord with newLeft | badLeft
  · rcases boundary_or_collider_parent mag right middle.reverse_active (marked_flip chord) with
    newRight | badRight
    · have backwards : MixedWalk g (ActiveAt g condition) y newArrival x newLeave [] :=
        .edge (marked_flip chord)
      obtain ⟨atT, fromT⟩ := attach_left newRight backwards
      have suffix : MixedWalk g (ActiveAt g condition) x newLeave t atT later := by
        simpa only [List.append_nil, List.reverse_reverse] using fromT.reverse_active
      obtain ⟨atS, shorter⟩ := attach_left newLeft suffix
      have skip : (earlier ++ later).Sublist (earlier ++ between ++ later) := by
        rw [List.append_assoc]
        exact (List.Sublist.refl earlier).append (List.sublist_append_right between later)
      have shorterLen : (earlier ++ later).length < (earlier ++ between ++ later).length := by
        cases between with
        | nil => exact (nonconsecutive rfl).elim
        | cons first rest =>
          simp only [List.length_append, List.length_cons]
          omega
      exact (least.minimum _ atS atT skip shorterLen shorter).elim
    · exact .inr badRight
  · exact .inl badLeft

theorem shortcut_parent_direction_unique (mag : BaseMAG g) {x y : V}
    (direction : g.directed x y) : ¬ g.directed y x :=
  fun reversed => mag.acyclic x y direction (.tail (.refl y) reversed)

#print axioms minimal_active_exists
#print axioms shortcut_requires_conditioned_collider_parent
#print axioms shortcut_parent_direction_unique

end CtfLean.MinimalActiveSplices
