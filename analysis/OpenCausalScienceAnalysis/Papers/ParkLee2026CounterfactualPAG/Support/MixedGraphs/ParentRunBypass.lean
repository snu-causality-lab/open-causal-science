import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ScoredActiveSplices

/-! One side of Ali–Richardson–Spirtes (2009), Lemma 3.25.
A parent run either orders the initial turn to the conditioning route
or gives an active replacement ending at that route's first vertex. -/

namespace CtfLean.ParentRunBypass

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open LEGMarkSelection LEGMarkEquivalence DiscriminatingPathTransfer OrderedMAGTriples
open MinimalDiscrimination MinimalPathTriples DiscriminatingSectionPositions DiscriminatingPathGeometry
open ClosestActivePaths ScoredActiveSplices

variable {V : Type} {g : Diagram V} {condition : V → Prop}

/-- A collider run read toward the original collider. Its nonfinal
vertices are parents of the proposed replacement collider. -/
inductive ParentRun (g : Diagram V) (target origin : V) : V → List V → Prop
  | atOrigin : ParentRun g target origin origin []
  | prepend : markedEdge g current true next true → g.directed current target →
      ParentRun g target origin next rest → ParentRun g target origin current (next :: rest)

private theorem run_has_parent {target origin current x : V} {after : List V}
    (run : ParentRun g target origin current after) (originParent : g.directed origin target)
    (member : x ∈ current :: after) : g.directed x target := by
  induction run with
  | atOrigin =>
    have same := List.mem_singleton.mp member
    exact same ▸ originParent
  | prepend _ currentParent _ ih =>
    rcases List.mem_cons.mp member with rfl | remaining
    · exact currentParent
    · exact ih remaining

private theorem adjoining_run {target origin current start : V} {after : List V} {mark : Bool}
    (run : ParentRun g target origin current after)
    (edge : markedEdge g start mark current true) :
    ∃ inside, current :: after = inside ++ [origin] ∧
      MixedWalk g (ParentCollider g target) start mark origin true inside := by
  induction run generalizing start mark with
  | atOrigin => exact ⟨[], rfl, .edge edge⟩
  | prepend adjacent parent rest ih =>
    obtain ⟨inside, content, suffix⟩ := ih adjacent
    exact ⟨_ :: inside, congrArg (List.cons _) content,
      .prepend edge ⟨rfl, rfl, parent⟩ suffix⟩

private theorem marked_adjacency {x y : V} {i j : Bool} (edge : markedEdge g x i y j) :
    GraphAdj g x y := by
  rcases edge with ⟨_, _, forward⟩ | ⟨_, _, backward⟩ | ⟨_, _, spouse⟩
  · exact .inl forward
  · exact .inr (.inl backward)
  · exact .inr (.inr spouse)

private theorem ancestor_blocks_origin_head {x y : V} {j : Bool} (mag : BaseMAG g)
    (edge : markedEdge g x true y j) (ancestral : Ancestor g.directed x y) : False := by
  rcases edge with ⟨impossible, _⟩ | ⟨_, _, reverse⟩ | ⟨_, _, spouse⟩
  · cases impossible
  · exact mag.acyclic y x reverse ancestral
  · exact (mag.ancestral x y spouse).1 ancestral

private theorem incoming_from_tail {x y : V} (tail : markedEdge g x false y true) : g.directed x y := by
  rcases tail with ⟨_, _, e⟩ | ⟨impossible, _⟩ | ⟨impossible, _⟩
  · exact e
  · cases impossible
  · cases impossible

private theorem candidate_not_target {candidate current target : V} {mark : Bool} (mag : BaseMAG g)
    (edge : markedEdge g candidate mark current true) (parent : g.directed current target) :
    candidate ≠ target := fun same =>
  ancestor_blocks_origin_head mag (flip_marked_edge edge) (same.symm ▸ .tail (.refl current) parent)

private theorem candidate_mark {candidate current target : V} {mark : Bool} (mag : BaseMAG g)
    (edge : markedEdge g candidate mark current true) (parent : g.directed current target)
    (adj : GraphAdj g candidate target) :
    g.directed candidate target ∨ (mark = true ∧ markedEdge g candidate true target true) := by
  rcases adj with direct | backward | spouse
  · exact .inl direct
  · exact (ancestor_blocks_origin_head mag (flip_marked_edge edge)
      (.tail (.tail (.refl current) parent) backward)).elim
  · have marks : mark = true := by
      cases mark with
      | false => exact ((mag.ancestral candidate target spouse).1
          (.tail (.tail (.refl candidate) (incoming_from_tail edge)) parent)).elim
      | true => rfl
    exact .inr ⟨marks, .inr (.inr ⟨rfl, rfl, spouse⟩)⟩

def OrderedInitialTurn (g : Diagram V) (whole : List V) (origin target : V) : Prop :=
  ∃ before, SectionOf whole [before, origin] ∧ ∃ n, OrderedAtMost g n before origin target

private theorem nonadjacent_orders_initial_turn {whole after : List V}
    {candidate current target origin : V} {mark : Bool} (mag : BaseMAG g)
    (simple : whole.Nodup)
    (allOrders : ∀ x y z, SectionOf whole [x,y,z] → ∃ n, OrderedAtMost g n x y z)
    (originParent : g.directed origin target) (currentParent : g.directed current target)
    (run : ParentRun g target origin current after)
    (step : markedEdge g candidate mark current true) (notAdjacent : ¬ GraphAdj g candidate target)
    (linear : SectionOf whole (candidate :: current :: after)) :
    OrderedInitialTurn g whole origin target := by
  obtain ⟨inside, shape, route⟩ := adjoining_run run step
  have simpleHere := section_nodup linear simple
  have targetAway : target ∉ candidate :: current :: after := by
    intro present
    rcases List.mem_cons.mp present with same | rest
    · exact candidate_not_target mag step currentParent same.symm
    · exact mag.acyclic target target (run_has_parent run originParent rest) (.refl target)
  cases inside with
  | nil =>
    have currentOrigin : current = origin := (List.cons.inj shape).1
    have restEmpty : after = [] := (List.cons.inj shape).2
    subst current
    subst after
    exact ⟨candidate, linear, 0, marked_adjacency step, .inl originParent,
      candidate_not_target mag step currentParent, notAdjacent⟩
  | cons first others =>
    have hasLast : ∃ earlier before, first :: others = earlier ++ [before] := by
      cases h : (first :: others).reverse with
      | nil =>
        have reverse := congrArg List.reverse h
        simp at reverse
      | cons before tail =>
        have reverse := congrArg List.reverse h
        rw [List.reverse_reverse, List.reverse_cons] at reverse
        exact ⟨tail.reverse, before, reverse⟩
    obtain ⟨earlier, before, final⟩ := hasLast
    have prefixForm : candidate :: current :: after = candidate :: (earlier ++ [before, origin]) := by
      rw [shape, final]
      simp only [List.append_assoc, List.singleton_append]
    have expanded : (candidate :: (earlier ++ [before, origin, target])).Nodup := by
      have withTarget : ((candidate :: current :: after) ++ [target]).Nodup :=
        List.nodup_append.mpr ⟨simpleHere, by simp, fun x member y isTarget same =>
          targetAway ((same.trans (List.mem_singleton.mp isTarget)) ▸ member)⟩
      rw [prefixForm] at withTarget
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using withTarget
    have witness : Discriminates g candidate before origin target earlier :=
      ⟨expanded, notAdjacent, ⟨mark, true, final ▸ route⟩, .inl originParent⟩
    have prefixAlong : SectionOf whole (candidate :: ((earlier ++ [before]) ++ [origin])) := by
      rw [prefixForm] at linear
      simpa only [List.append_assoc, List.singleton_append] using linear
    have allPrior : Triples (fun x y z => ∃ n, OrderedAtMost g n x y z)
        candidate (earlier ++ [before]) origin :=
      all_triples_of_sections fun x y z piece => allOrders x y z (sections_compose prefixAlong piece)
    have lastTwo : SectionOf whole [before, origin] := sections_compose prefixAlong
      ⟨candidate :: earlier, [], by simp only [List.append_assoc,
        List.append_nil, List.cons_append, List.nil_append]⟩
    exact ⟨before, lastTwo, order_from_ordered_discriminating_prefix witness allPrior⟩

def HeadedReplacement (g : Diagram V) (condition : V → Prop) (source target : V)
    (length score : Nat) : Prop :=
  ∃ mark inside cost, ScoredActive g condition source mark target true inside cost ∧
    inside.length ≤ length ∧ cost ≤ score

private theorem scan_parent_run {whole : List V} {oriented target origin current : V}
    {revpre after : List V} {firstMark : Bool} {score : Nat}
    (mag : BaseMAG g) (simple : whole.Nodup)
    (allOrders : ∀ x y z, SectionOf whole [x,y,z] → ∃ n, OrderedAtMost g n x y z)
    (originParent : g.directed origin target) (currentParent : g.directed current target)
    (run : ParentRun g target origin current after)
    (backwards : ScoredActive g condition current true oriented firstMark revpre score)
    (window : SectionOf whole (oriented :: (revpre.reverse ++ current :: after))) :
    HeadedReplacement g condition oriented target revpre.length score ∨
      OrderedInitialTurn g whole origin target := by
  classical
  generalize nEq : revpre.length = size
  induction size using Nat.strongRecOn generalizing current revpre after firstMark score with
  | ind size ih =>
    cases backwards with
    | direct back =>
      have step := flip_marked_edge back
      have part : SectionOf whole (oriented :: current :: after) := by
        simpa only [List.reverse_nil, List.nil_append] using window
      by_cases adjacent : GraphAdj g oriented target
      · left
        rcases candidate_mark mag step currentParent adjacent with newDir | ⟨_, attached⟩
        · exact ⟨false, [], 0, .direct (.inl ⟨rfl, rfl, newDir⟩), Nat.zero_le _, Nat.le_refl 0⟩
        · exact ⟨true, [], 0, .direct attached, Nat.zero_le _, Nat.le_refl 0⟩
      · exact .inr (nonadjacent_orders_initial_turn mag simple allOrders originParent currentParent
          run step adjacent part)
    | prepend back turn further =>
      rename_i candidate towardCurrent towardOutside rest remainingScore
      have sizeEq : size = rest.length + 1 := nEq.symm
      have step := flip_marked_edge back
      have part : SectionOf whole (candidate :: current :: after) := by
        apply sections_compose window
        exact ⟨oriented :: rest.reverse, [], by
          simp only [List.reverse_cons, List.append_assoc,
            List.append_nil, List.cons_append, List.nil_append]⟩
      by_cases adjacent : GraphAdj g candidate target
      · rcases candidate_mark mag step currentParent adjacent with newDir | ⟨rfl, attached⟩
        · by_cases collider : towardCurrent = true ∧ towardOutside = true
          · obtain ⟨rfl, rfl⟩ := collider
            have newRun : ParentRun g target origin candidate (current :: after) :=
              .prepend step newDir run
            have nextShape : SectionOf whole (oriented :: (rest.reverse ++ candidate :: current :: after)) := by
              simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using window
            have strict : rest.length < size := by rw [← nEq]; simp
            rcases ih rest.length strict newDir newRun further nextShape rfl with found | ordered
            · obtain ⟨mark, short, cost, found, shortLen, affordable⟩ := found
              exact .inl ⟨mark, short, cost, found, by omega, by omega⟩
            · exact .inr ordered
          · have outside : ¬ condition candidate := turn.2 collider
            have safe : ActiveAt g condition candidate towardOutside false :=
              ⟨fun both => Bool.noConfusion both.2, fun _ => outside⟩
            have newEdge : markedEdge g candidate false target true := .inl ⟨rfl, rfl, newDir⟩
            have replaced := scored_join (scored_reverse further) safe (.direct newEdge)
            left
            refine ⟨firstMark, rest.reverse ++ [candidate], _, replaced, ?_, ?_⟩
            · simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
              omega
            · simp only [turnCost, Bool.and_false, Bool.false_eq_true, ite_false, Nat.add_zero]
              omega
        · have safe := reverse_active_turn turn
          have replaced := scored_join (scored_reverse further) safe (.direct attached)
          left
          refine ⟨firstMark, rest.reverse ++ [candidate], _, replaced, ?_, ?_⟩
          · simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
            omega
          · simp only [turnCost, Bool.and_true, Bool.true_and, Nat.add_zero]
            omega
      · exact .inr (nonadjacent_orders_initial_turn mag simple allOrders originParent currentParent
          run step adjacent part)

theorem left_path_can_move_or_order_initial_turn {whole leftInside : List V} {source origin target : V}
    {firstMark : Bool} {score : Nat} (mag : BaseMAG g) (simple : whole.Nodup)
    (orders : ∀ x y z, SectionOf whole [x,y,z] → ∃ n, OrderedAtMost g n x y z)
    (route : ScoredActive g condition source firstMark origin true leftInside score)
    (beginsDirected : g.directed origin target)
    (prefixOfWhole : SectionOf whole (source :: (leftInside ++ [origin]))) :
    HeadedReplacement g condition source target leftInside.length score ∨
      OrderedInitialTurn g whole origin target := by
  have reverse := scored_reverse route
  have result := scan_parent_run mag simple orders beginsDirected beginsDirected ParentRun.atOrigin reverse
    (by simpa only [List.reverse_reverse] using prefixOfWhole)
  simpa only [List.length_reverse] using result

#print axioms left_path_can_move_or_order_initial_turn

end CtfLean.ParentRunBypass
