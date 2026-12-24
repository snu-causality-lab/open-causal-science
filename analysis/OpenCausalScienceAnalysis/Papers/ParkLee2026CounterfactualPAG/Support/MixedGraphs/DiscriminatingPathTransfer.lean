import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGMarkEquivalence

/-! Transfer of the parent edges on a fixed discriminating path.
The induction follows Ali–Richardson–Spirtes (2009), Lemma 3.10. -/

namespace CtfLean.DiscriminatingPathTransfer

open BowDownward LatentProjection MSeparation MActiveWalks LEGMarkSelection LEGMarkEquivalence

variable {V : Type} {g h : Diagram V}

/-- Test the consecutive triples in the vertex sequence
`source :: (inside ++ [endpoint])`. -/
def Triples (check : V → V → V → Prop) (source : V) (inside : List V) (endpoint : V) : Prop :=
  match inside with
  | [] => True
  | center :: rest => check source center (rest.headD endpoint) ∧ Triples check center rest endpoint

theorem Triples.imp {p q : V → V → V → Prop} (preserves : ∀ x y z, p x y z → q x y z)
    {s t : V} {inside : List V} (all : Triples p s inside t) : Triples q s inside t := by
  induction inside generalizing s with
  | nil => trivial
  | cons center rest ih => exact ⟨preserves _ _ _ all.1, ih all.2⟩

private def WalkAdjacency (g : Diagram V) (source : V) (inside : List V) (target : V) : Prop :=
  match inside with
  | [] => GraphAdj g source target
  | vertex :: rest => GraphAdj g source vertex ∧ WalkAdjacency g vertex rest target

private theorem edge_has_adjacency {graph : Diagram V} {x y : V} {i j : Bool}
    (marks : markedEdge graph x i y j) : GraphAdj graph x y := by
  rcases marks with ⟨_, _, direct⟩ | ⟨_, _, reverse⟩ | ⟨_, _, spouses⟩
  · exact .inl direct
  · exact .inr (.inl reverse)
  · exact .inr (.inr spouses)

private theorem walk_has_adjacency {graph : Diagram V} {check : V → Bool → Bool → Prop}
    {s t : V} {i j : Bool} {inside : List V}
    (walk : MixedWalk graph check s i t j inside) : WalkAdjacency graph s inside t := by
  induction walk with
  | edge step => exact edge_has_adjacency step
  | prepend step _ _ ih => exact ⟨edge_has_adjacency step, ih⟩

private theorem adjacency_has_marks {graph : Diagram V} {x y : V}
    (adjacent : GraphAdj graph x y) : ∃ i j, markedEdge graph x i y j := by
  rcases adjacent with direct | reverse | spouses
  · exact ⟨false, true, .inl ⟨rfl, rfl, direct⟩⟩
  · exact ⟨true, false, .inr (.inl ⟨rfl, rfl, reverse⟩)⟩
  · exact ⟨true, true, .inr (.inr ⟨rfl, rfl, spouses⟩)⟩

private theorem directed_opposes_head {graph : Diagram V} (mag : BaseMAG graph) {x y : V}
    (directed : graph.directed y x) (head : HeadInto graph x y) : False := by
  rcases head with forward | spouses
  · exact mag.acyclic y x directed (.tail (.refl x) forward)
  · exact (mag.ancestral x y spouses).2 (.tail (.refl y) directed)

private theorem marked_destination_head {graph : Diagram V} (mag : BaseMAG graph)
    {x y : V} {i j : Bool} (marks : markedEdge graph x i y j) (head : HeadInto graph x y) :
    j = true := by
  rcases marks with ⟨_, eq, _⟩ | ⟨_, _, directed⟩ | ⟨_, eq, _⟩
  · exact eq
  · exact (directed_opposes_head mag directed head).elim
  · exact eq

private theorem marked_origin_head {graph : Diagram V} (mag : BaseMAG graph)
    {x y : V} {i j : Bool} (marks : markedEdge graph x i y j) (head : HeadInto graph y x) :
    i = true := by
  rcases marks with ⟨_, _, directed⟩ | ⟨eq, _, _⟩ | ⟨eq, _, _⟩
  · exact (directed_opposes_head mag directed head).elim
  · exact eq
  · exact eq

private theorem head_of_marked_destination {graph : Diagram V} {x y : V} {i : Bool}
    (marks : markedEdge graph x i y true) : HeadInto graph x y := by
  rcases marks with ⟨_, _, directed⟩ | ⟨_, impossible, _⟩ | ⟨_, _, spouse⟩
  · exact .inl directed
  · cases impossible
  · exact .inr spouse

private theorem head_of_walk_arrival {graph : Diagram V} {check : V → Bool → Bool → Prop}
    {s t last : V} {i : Bool} {earlier : List V}
    (walk : MixedWalk graph check s i t true (earlier ++ [last])) :
    HeadInto graph last t := by
  induction earlier generalizing s i with
  | nil =>
    cases walk with
    | prepend _ _ suffix => cases suffix with | edge step => exact head_of_marked_destination step
  | cons _ rest ih =>
    cases walk with
    | prepend _ _ suffix => exact ih suffix

private theorem walk_routes_outgoing_head {graph : Diagram V}
    (mag : BaseMAG graph) {check : V → Bool → Bool → Prop}
    {s t : V} {i j : Bool} {inside : List V} (walk : MixedWalk graph check s i t j inside)
    (head : HeadInto graph (inside.headD t) s) : i = true := by
  cases walk with
  | edge marks => exact marked_origin_head mag marks head
  | prepend marks _ _ => exact marked_origin_head mag marks head

private theorem mark_collider_walk {graph : Diagram V} (mag : BaseMAG graph) {s t : V}
    {inside : List V} (adj : WalkAdjacency graph s inside t)
    (triples : Triples (TripleCollider graph) s inside t) :
    ∃ i j, MixedWalk graph (ColliderAt (fun _ => True)) s i t j inside := by
  induction inside generalizing s with
  | nil =>
    obtain ⟨i, j, edge⟩ := adjacency_has_marks adj
    exact ⟨i, j, .edge edge⟩
  | cons center rest ih =>
    obtain ⟨i, arrive, edge⟩ := adjacency_has_marks adj.1
    obtain ⟨depart, j, tail⟩ := ih adj.2 triples.2
    have intoCenter : arrive = true := marked_destination_head mag edge triples.1.1
    have fromCenter : depart = true := walk_routes_outgoing_head mag tail triples.1.2
    exact ⟨i, j, .prepend edge ⟨intoCenter, fromCenter, trivial⟩ tail⟩

private theorem adjacency_transfer {s t : V} {inside : List V}
    (skeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (walk : WalkAdjacency g s inside t) : WalkAdjacency h s inside t := by
  induction inside generalizing s with
  | nil => exact (skeleton _ _).mp walk
  | cons _ _ ih => exact ⟨(skeleton _ _).mp walk.1, ih walk.2⟩

private theorem directed_if_no_head_at_origin {graph : Diagram V} {x y : V}
    (edge : GraphAdj graph x y) (noHead : ¬ HeadInto graph y x) : graph.directed x y := by
  rcases edge with direct | reverse | spouses
  · exact direct
  · exact (noHead (.inl reverse)).elim
  · exact (noHead (.inr (spouses.elim Or.inr Or.inl))).elim

private theorem prefix_simple {source center endpoint q : V} {prior later : List V}
    (whole : (source :: ((prior ++ q :: later) ++ [center, endpoint])).Nodup) :
    (source :: (prior ++ [q, endpoint])).Nodup := by
  apply List.Sublist.nodup _ whole
  apply List.Sublist.cons_cons
  rw [List.append_assoc]
  apply List.Sublist.append (List.Sublist.refl prior)
  apply List.Sublist.cons_cons
  exact ((List.Sublist.refl [endpoint]).cons center).trans
    (List.sublist_append_right later [center, endpoint])

private theorem is_snoc {l : List V} (nonempty : l ≠ []) : ∃ front last, l = front ++ [last] := by
  induction l with
  | nil => exact (nonempty rfl).elim
  | cons x tail ih =>
    by_cases empty : tail = []
    · subst tail
      exact ⟨[], x, rfl⟩
    · obtain ⟨front, last, same⟩ := ih empty
      exact ⟨x :: front, last, congrArg (List.cons x) same⟩

def AgreesOnDiscriminatedTriples (g h : Diagram V) : Prop :=
  ∀ s p y t earlier, Discriminates g s p y t earlier → Discriminates h s p y t earlier →
    (TripleCollider g p y t ↔ TripleCollider h p y t)

private theorem parent_status_from_collider_agreement (mag : BaseMAG g)
    (skeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (unshielded : ∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z)
    (agrees : AgreesOnDiscriminatedTriples g h)
    {s p c t : V} {pre : List V} (path : Discriminates g s p c t pre)
    {oldStart oldEnd newStart newEnd : Bool}
    (old : MixedWalk g (ParentCollider g t) s oldStart c oldEnd (pre ++ [p]))
    (new : MixedWalk h (ColliderAt (fun _ => True)) s newStart c newEnd (pre ++ [p])) :
    ∀ q ∈ pre ++ [p], h.directed q t := by
  have byPrefix (n : Nat) : ∀ (prior : List V) (q : V) (later : List V),
      prior.length = n → pre ++ [p] = prior ++ q :: later → h.directed q t := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro prior q later size shape
      obtain ⟨i, j, oldUntil, ⟨rfl, _, oldParent⟩, _⟩ :=
        MixedWalk.splitAt prior later (shape ▸ old)
      obtain ⟨k, l, newUntil, ⟨rfl, _, _⟩, _⟩ :=
        MixedWalk.splitAt prior later (shape ▸ new)
      have gAdjacent : GraphAdj g q t := .inl oldParent
      have hAdjacent := (skeleton q t).mp gAdjacent
      have qTail : ¬ HeadInto g t q := directed_opposes_head mag oldParent
      have shortSimple : (s :: (prior ++ [q, t])).Nodup := by
        apply prefix_simple (center := c) (later := later)
        rw [← shape]
        simpa only [List.append_assoc, List.singleton_append] using path.simple
      have missing : ¬ GraphAdj h s t := fun e => path.nonadjacent ((skeleton s t).mpr e)
      apply directed_if_no_head_at_origin hAdjacent
      by_cases noneBefore : prior = []
      · subst prior
        have incoming : HeadInto h s q := by
          cases newUntil with
          | edge edge => exact head_of_marked_destination edge
        have separated : s ≠ t := fun eq =>
          (List.nodup_cons.mp shortSimple).1 (List.mem_cons_of_mem _ (List.mem_singleton.mpr eq))
        intro fromTarget
        have newTriple : UnshieldedCollider h s q t :=
          ⟨separated, missing, incoming, fromTarget⟩
        exact qTail ((unshielded _ _ _).mpr newTriple).2.2.2
      · have prevParents : ∀ v ∈ prior, h.directed v t := by
          intro v present
          obtain ⟨front, back, split⟩ := List.append_of_mem present
          have shorter : front.length < n := by
            rw [← size, split, List.length_append, List.length_cons]
            omega
          exact ih front.length shorter front v (back ++ q :: later) rfl
            (by simpa only [split, List.append_assoc, List.cons_append] using shape)
        have directedLinks : MixedWalk h (ParentCollider h t) s newStart q true prior := by
          apply newUntil.mapInterior
          intro v present i j accepted
          exact ⟨accepted.1, accepted.2.1, prevParents v present⟩
        obtain ⟨front, prev, form⟩ := is_snoc noneBefore
        subst prior
        have sameSimple : (s :: (front ++ [prev, q, t])).Nodup := by
          simpa only [List.append_assoc, List.singleton_append] using shortSimple
        have oldDisc : Discriminates g s prev q t front :=
          ⟨sameSimple, path.nonadjacent, ⟨oldStart, true, oldUntil⟩, gAdjacent⟩
        have newDisc : Discriminates h s prev q t front :=
          ⟨sameSimple, missing, ⟨newStart, true, directedLinks⟩, hAdjacent⟩
        intro fromTarget
        have collider : TripleCollider h prev q t := ⟨head_of_walk_arrival newUntil, fromTarget⟩
        exact qTail ((agrees s prev q t front oldDisc newDisc).mpr collider).2
  intro q present
  obtain ⟨prior, later, shape⟩ := List.append_of_mem present
  exact byPrefix prior.length prior q later rfl shape

/-- A discriminating path transfers when its parent-collider triples stay
colliders and the two graphs agree on the unshielded and commonly
discriminated triples. The parent arrows in the second graph are derived. -/
theorem discriminating_path_transfer (mag : BaseMAG g) (other : BaseMAG h)
    (skeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (unshielded : ∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z)
    (agrees : AgreesOnDiscriminatedTriples g h)
    {s p c t : V} {pre : List V} (path : Discriminates g s p c t pre)
    (colliderTriples : Triples (TripleCollider h) s (pre ++ [p]) c) :
    Discriminates h s p c t pre := by
  obtain ⟨oldStart, oldEnd, old⟩ := path.route
  obtain ⟨newStart, newEnd, new⟩ := mark_collider_walk other
    (adjacency_transfer skeleton (walk_has_adjacency old)) colliderTriples
  have parents := parent_status_from_collider_agreement mag skeleton unshielded agrees path old new
  have current : MixedWalk h (ParentCollider h t) s newStart c newEnd (pre ++ [p]) := by
    apply new.mapInterior
    intro q present i j marks
    exact ⟨marks.1, marks.2.1, parents q present⟩
  exact ⟨path.simple, fun adjacent => path.nonadjacent ((skeleton s t).mpr adjacent),
    ⟨newStart, newEnd, current⟩, (skeleton c t).mp path.final⟩

#print axioms discriminating_path_transfer

end CtfLean.DiscriminatingPathTransfer
