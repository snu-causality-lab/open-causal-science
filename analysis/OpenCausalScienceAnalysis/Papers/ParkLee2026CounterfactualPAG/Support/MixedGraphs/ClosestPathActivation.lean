import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ParentRunBypass

/-! Ordered activation on every closest m-connecting path.
This discharges Lemma 3.25 of Ali–Richardson–Spirtes (2009). -/

namespace CtfLean.ClosestPathActivation

open BowDownward LatentProjection MSeparation
open LEGMarkEquivalence DiscriminatingPathTransfer OrderedMAGTriples OrderedActivePathTransfer
open MinimalDiscrimination DiscriminatingSectionPositions DiscriminatingPathGeometry MinimalPathOrdered
open ShortestDirectedRoutes ClosestActivePaths ScoredActiveSplices ParentRunBypass

variable {V : Type} {g : Diagram V} {condition : V → Prop}

private theorem flipped_nodup {whole : List V} (simple : whole.Nodup) : whole.reverse.Nodup :=
  List.pairwise_reverse.mpr (simple.imp (fun e => Ne.symm e))

private theorem ordered_reversed {x y z : V} (old : ∃ n, OrderedAtMost g n x y z) :
    ∃ n, OrderedAtMost g n z y x := by
  obtain ⟨n, proof⟩ := old
  exact ⟨n, reverse_ordered_triple proof⟩

private theorem center_in_path_interior [DecidableEq V] {s t x b y : V} {inside : List V}
    (simple : (s :: (inside ++ [t])).Nodup) (part : SectionOf (s :: (inside ++ [t])) [x,b,y]) :
    b ∈ inside := by
  let full := s :: (inside ++ [t])
  have member : b ∈ full := section_member part (by simp)
  have positions := triple_positions simple part
  change full.idxOf x + 1 = full.idxOf b ∧ full.idxOf b + 1 = full.idxOf y at positions
  have bound : full.idxOf y < full.length := List.idxOf_lt_length_of_mem (section_member part (by simp))
  have final : full.idxOf t = (s :: inside).length :=
    index_of_window_start (main := []) (suffix := []) simple (by
      rw [List.append_nil]
      rfl)
  have equates : full.length = (s :: inside).length + 1 := by
    simp only [full, List.length_cons, List.length_append, List.length_nil]
  rcases List.mem_cons.mp member with first | between
  · have zero : full.idxOf s = 0 := List.idxOf_cons_self
    rw [first] at positions
    omega
  · rcases List.mem_append.mp between with insideMem | last
    · exact insideMem
    · rw [List.mem_singleton.mp last] at positions
      omega

private theorem section_ordered [DecidableEq V] {s t x b y : V} {inside : List V}
    (simple : (s :: (inside ++ [t])).Nodup)
    (orders : Triples (fun x y z => ∃ n, OrderedAtMost g n x y z) s inside t)
    (part : SectionOf (s :: (inside ++ [t])) [x,b,y]) : ∃ n, OrderedAtMost g n x b y := by
  obtain ⟨actualX, actualY, rank, actual⟩ := triple_for_member orders (center_in_path_interior simple part)
  obtain ⟨rfl, rfl⟩ := neighbors_unique simple part actual
  exact rank

private theorem preceding_pair_indices [DecidableEq V] {whole : List V} {x b : V}
    (simple : whole.Nodup) (part : SectionOf whole [x,b]) :
    whole.idxOf x + 1 = whole.idxOf b := by
  obtain ⟨initial, final, shape⟩ := part
  have first := index_of_window_start simple shape
  have nextShape : whole = (initial ++ [x]) ++ [b] ++ final := by
    simpa only [List.append_assoc, List.singleton_append] using shape
  have next := index_of_window_start simple nextShape
  simp only [List.length_append, List.length_cons, List.length_nil] at next
  omega

private theorem preceding_pair_unique [DecidableEq V] {whole : List V} {x x' b : V}
    (simple : whole.Nodup) (first : SectionOf whole [x,b]) (second : SectionOf whole [x',b]) :
    x = x' := by
  have firstIdx := preceding_pair_indices simple first
  have secondIdx := preceding_pair_indices simple second
  exact index_unique (section_member first List.mem_cons_self) (section_member second List.mem_cons_self) (by omega)

private theorem walk_arrival_edge {s b : V} {i j : Bool} {inside : List V}
    (walk : MixedWalk g (ActiveAt g condition) s i b j inside) :
    ∃ x mark, markedEdge g x mark b j ∧ SectionOf (s :: (inside ++ [b])) [x,b] := by
  induction walk with
  | edge e => exact ⟨_, _, e, [], [], rfl⟩
  | @prepend startVertex next lastVertex _ _ _ _ rest _ _ _ ih =>
    obtain ⟨x, mark, last, part⟩ := ih
    have trimmed : SectionOf (startVertex :: ((next :: rest) ++ [lastVertex])) (next :: (rest ++ [lastVertex])) :=
      ⟨[startVertex], [], by rw [List.append_nil]; rfl⟩
    exact ⟨x, mark, last, sections_compose trimmed part⟩

private theorem actual_mark_if_head {x b : V} {i j : Bool} (mag : BaseMAG g)
    (edge : markedEdge g x i b j) (head : HeadInto g x b) : j = true := by
  rcases edge with ⟨_, known, _⟩ | ⟨_, _, contrary⟩ | ⟨_, known, _⟩
  · exact known
  · exact False.elim (by
      rcases head with directed | spouse
      · exact mag.acyclic b x contrary (.tail (.refl x) directed)
      · exact (mag.ancestral x b spouse).2 (.tail (.refl b) contrary))
  · exact known

private theorem take_prefix_at_center {s t b : V} {before after : List V} :
    SectionOf (s :: ((before ++ b :: after) ++ [t])) (s :: (before ++ [b])) := by
  refine ⟨[], after ++ [t], ?_⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem both_replacements_impossible
    {s t b next target : V} {i j : Bool} {before after rest : List V}
    {originalCost leftCost rightCost : Nat}
    (closest : ClosestActive g condition s i t j (before ++ b :: after) originalCost)
    (short : ShortestTo g condition b (next :: rest) target)
    (cost : originalCost = leftCost + activationDistance g condition b + rightCost)
    (first : HeadedReplacement g condition s next before.length leftCost)
    (second : HeadedReplacement g condition t next after.length rightCost) : False := by
  obtain ⟨l, left, cheapLeft, replacedLeft, shortLeft, lessLeft⟩ := first
  obtain ⟨r, right, cheapRight, replacedRight, shortRight, lessRight⟩ := second
  have openNext : AncestorOfCondition g condition next := by
    cases short.route with
    | step _ tail => exact ⟨target, short.target, tail.ancestor⟩
  have turn : ActiveAt g condition next true true :=
    ⟨fun _ => openNext, fun impossible => (impossible ⟨rfl, rfl⟩).elim⟩
  have newPath := scored_join replacedLeft turn (scored_reverse replacedRight)
  have newLen : (left ++ next :: right.reverse).length ≤ (before ++ b :: after).length := by
    simp only [List.length_append, List.length_reverse, List.length_cons]
    omega
  have newSimple := closest_path_forbids_nonsimple_alternatives closest newPath.active newLen
  obtain ⟨le, cheapest⟩ := closest.least l r _ _ newPath newSimple
  have nowEqual : (before ++ b :: after).length = (left ++ next :: right.reverse).length :=
    Nat.le_antisymm le newLen
  have penalized := cheapest nowEqual
  have exactDrop := activationDistance_next short
  simp only [turnCost, Bool.and_self, ite_true] at penalized
  omega

/-- For the two turns at a closest-path collider, at least one is an
ordered noncollider when continued along its shortest directed route. -/
theorem closest_path_collider_ordered_activation [DecidableEq V]
    {s t x b y : V} {i j : Bool} {inside : List V} {cost : Nat}
    (mag : BaseMAG g) (closest : ClosestActive g condition s i t j inside cost)
    (localTriple : SectionOf (s :: (inside ++ [t])) [x,b,y])
    (collider : TripleCollider g x b y) : HasOrderedActivation g condition x b y := by
  classical
  by_cases ready : condition b
  · exact .inl ready
  have bMember := center_in_path_interior closest.simple localTriple
  obtain ⟨before, after, form⟩ := List.append_of_mem bMember
  subst inside
  let full := s :: ((before ++ b :: after) ++ [t])
  have ordered := minimal_active_path_triples_have_order mag closest.minimal
  have given : ∀ x b y, SectionOf full [x,b,y] → ∃ n, OrderedAtMost g n x b y :=
    fun _ _ _ placed => section_ordered closest.simple ordered placed
  have givenRev : ∀ x b y, SectionOf full.reverse [x,b,y] → ∃ n, OrderedAtMost g n x b y := by
    intro a c d placed
    apply ordered_reversed (x := d) (z := a)
    apply given d c a
    simpa only [List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append] using reverse_section placed
  have onLeft : SectionOf full (s :: (before ++ [b])) := take_prefix_at_center
  have onRight : SectionOf full.reverse (t :: (after.reverse ++ [b])) := by
    unfold full
    have first := take_prefix_at_center (s := t) (t := s) (b := b)
      (before := after.reverse) (after := before.reverse)
    simpa only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.append_assoc,
      List.singleton_append, List.nil_append, List.cons_append] using first
  have leftPair : SectionOf full [x,b] :=
    sections_compose localTriple ⟨[], [y], rfl⟩
  have rightPair : SectionOf full.reverse [y,b] := by
    have pair : SectionOf full [b,y] := sections_compose localTriple ⟨[x], [], rfl⟩
    simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] using reverse_section pair
  obtain ⟨incoming, outgoing, leftCost, rightCost, left, oldTurn, right, sums⟩ :=
    scored_split_at before after closest.path
  obtain ⟨leftNeighbor, leftMark, arrivedFromLeft, foundLeft⟩ := walk_arrival_edge left.active
  obtain ⟨rightNeighbor, rightMark, arrivedFromRight, foundRight⟩ :=
    walk_arrival_edge (scored_reverse right).active
  have leftSame := preceding_pair_unique closest.simple leftPair (sections_compose onLeft foundLeft)
  have simpleReverse := flipped_nodup closest.simple
  have rightSame := preceding_pair_unique simpleReverse rightPair (sections_compose onRight foundRight)
  have markLeft : incoming = true :=
    actual_mark_if_head mag arrivedFromLeft (leftSame ▸ collider.1)
  have markRight : outgoing = true :=
    actual_mark_if_head mag arrivedFromRight (rightSame ▸ collider.2)
  subst incoming
  subst outgoing
  have openB := oldTurn.1 ⟨rfl, rfl⟩
  obtain ⟨directedInside, target, shortest⟩ := shortest_directed_route_exists condition openB
  cases directedInside with
  | nil =>
    have reaches := shortest.route
    cases reaches with
    | here => exact (ready shortest.target).elim
  | cons next rest =>
    have firstArrow : g.directed b next := by cases shortest.route with | step edge _ => exact edge
    have leftOutcome := left_path_can_move_or_order_initial_turn mag closest.simple given left firstArrow onLeft
    have rightOutcome := left_path_can_move_or_order_initial_turn mag simpleReverse givenRev
      (scored_reverse right) firstArrow onRight
    rcases leftOutcome with moveLeft | ⟨w, occurs, n, hasOrder⟩
    · rcases rightOutcome with moveRight | ⟨w, occurs, n, hasOrder⟩
      · have costEq : cost = leftCost + activationDistance g condition b + rightCost := by
          exact sums
        have rightLength : HeadedReplacement g condition t next after.length rightCost := by
          simpa only [List.length_reverse] using moveRight
        exact (both_replacements_impossible closest shortest costEq moveLeft rightLength).elim
      · have same := preceding_pair_unique simpleReverse occurs rightPair
        exact .inr ⟨next, rest, target, n, shortest, .inr (same ▸ hasOrder)⟩
    · have same := preceding_pair_unique closest.simple occurs leftPair
      exact .inr ⟨next, rest, target, n, shortest, .inl (same ▸ hasOrder)⟩

theorem closest_path_colliders_have_ordered_activation : ClosestPathCollidersHaveOrderedActivation V := by
  classical
  intro graph mag cond s i t j inside cost closest
  apply all_triples_of_sections
  intro x b y located collider
  exact closest_path_collider_ordered_activation mag closest located collider

/-- The general equivalence criterion in Ali–Richardson–Spirtes (2009),
Theorem 4.1, for directed/bidirected maximal ancestral graphs. -/
theorem common_discriminating_paths_sufficient : CommonDiscriminatingPathCriterion V :=
  common_discriminating_paths_sufficient_given_activation closest_path_colliders_have_ordered_activation

theorem local_mark_sufficiency : LEGMarkSchedule.LocalMarkSufficiency V :=
  local_sufficiency_of_common_discriminating_paths common_discriminating_paths_sufficient

#print axioms closest_path_collider_ordered_activation
#print axioms common_discriminating_paths_sufficient
#print axioms local_mark_sufficiency

end CtfLean.ClosestPathActivation
