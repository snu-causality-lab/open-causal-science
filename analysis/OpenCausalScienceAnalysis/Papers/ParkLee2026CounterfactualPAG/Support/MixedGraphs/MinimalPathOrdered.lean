import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DiscriminatingPathGeometry

/-! Every triple on a minimal m-connecting path has order,
as in Ali–Richardson–Spirtes (2009), Lemma 3.21. -/

namespace CtfLean.MinimalPathOrdered

open BowDownward LatentProjection
open LEGMarkEquivalence DiscriminatingPathTransfer OrderedMAGTriples
open MinimalActiveSplices MinimalDiscrimination MinimalPathTriples
open DiscriminatingIntervalOrder DiscriminatingSectionPositions DiscriminatingPathGeometry
open OrderedActivePathTransfer

variable {V : Type} {g : Diagram V} {condition : V → Prop}

private theorem flipped_adjacency {a b : V} (e : GraphAdj g a b) : GraphAdj g b a := by
  rcases e with forward | backward | spouse
  · exact .inr (.inl forward)
  · exact .inl backward
  · exact .inr (.inr (spouse.elim Or.inr Or.inl))

theorem reverse_ordered_triple {a b c : V} {n : Nat} (span : OrderedAtMost g n a b c) :
    OrderedAtMost g n c b a := by
  induction n with
  | zero =>
    obtain ⟨left, right, separate, missing⟩ := span
    exact ⟨flipped_adjacency right, flipped_adjacency left, Ne.symm separate,
      fun edge => missing (flipped_adjacency edge)⟩
  | succ n ih =>
    rcases span with prev | ⟨source, before, endpoint, earlier, orient, witness, heads⟩
    · exact .inl (ih prev)
    · have swapped : (c = before ∧ a = endpoint) ∨ (c = endpoint ∧ a = before) :=
        orient.elim (fun e => .inr ⟨e.2, e.1⟩) (fun e => .inl ⟨e.2, e.1⟩)
      exact .inr ⟨source, before, endpoint, earlier, swapped, witness, heads⟩

private theorem reverse_has_order {a b c : V} (span : ∃ n, OrderedAtMost g n a b c) :
    ∃ n, OrderedAtMost g n c b a := by
  obtain ⟨n, span⟩ := span
  exact ⟨n, reverse_ordered_triple span⟩

private theorem triple_middle_internal [DecidableEq V] {a b c s t : V} {inside : List V}
    (simple : (s :: (inside ++ [t])).Nodup)
    (placed : SectionOf (s :: (inside ++ [t])) [a,b,c]) : b ∈ inside := by
  let full := s :: (inside ++ [t])
  have vMem : b ∈ full := section_member placed (by simp)
  have ending : full.idxOf t = (s :: inside).length := by
    apply index_of_window_start (x := t) (main := []) (suffix := []) simple
    simp only [List.append_nil, List.cons_append]
  have positions := triple_positions simple placed
  change full.idxOf a + 1 = full.idxOf b ∧ full.idxOf b + 1 = full.idxOf c at positions
  have cMem : c ∈ full := section_member placed (by simp)
  have cInBounds := List.idxOf_lt_length_of_mem cMem
  have count : full.length = (s :: inside).length + 1 := by
    simp only [full, List.length_cons, List.length_append, List.length_nil]
  rcases List.mem_cons.mp vMem with atSource | present
  · have starts : full.idxOf s = 0 := List.idxOf_cons_self
    rw [atSource] at positions
    omega
  · rcases List.mem_append.mp present with member | atStop
    · exact member
    · have same := List.mem_singleton.mp atStop
      rw [same] at positions
      omega

private theorem prefix_piece_in_full [DecidableEq V] {whole earlier : List V}
    {source before center endpoint x b y : V}
    (path : Along g whole source before center endpoint earlier)
    (piece : SectionOf (source :: ((earlier ++ [before]) ++ [center])) [x,b,y]) :
    b ∈ earlier ++ [before] ∧ (SectionOf whole [x,b,y] ∨ SectionOf whole [y,b,x]) := by
  have discriminatingPrefix : SectionOf (source :: (earlier ++ [before,center,endpoint]))
      (source :: ((earlier ++ [before]) ++ [center])) := by
    refine ⟨[], [endpoint], ?_⟩
    simp only [List.nil_append, List.cons_append, List.append_assoc]
  have isSimple := section_nodup discriminatingPrefix path.route.simple
  refine ⟨triple_middle_internal isSimple piece, ?_⟩
  have retained := sections_compose discriminatingPrefix piece
  rcases path.location with onward | back
  · exact .inl (sections_compose onward retained)
  · exact .inr (by
      simpa only [List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append] using reverse_section (sections_compose back retained))

private structure MissingOrder [DecidableEq V] (g : Diagram V) (s t : V)
    (inside : List V) (index : Nat) where
  left : V
  center : V
  right : V
  insidePath : center ∈ inside
  located : ((s :: (inside ++ [t])).idxOf center) = index
  consecutive : SectionOf (s :: (inside ++ [t])) [left,center,right]
  absent : ¬ ∃ n, OrderedAtMost g n left center right

private structure DiscFor (g : Diagram V) (whole : List V) (left center right : V) where
  source : V
  before : V
  endpoint : V
  earlier : List V
  orient : (before = left ∧ endpoint = right) ∨ (before = right ∧ endpoint = left)
  route : Along g whole source before center endpoint earlier

private theorem witness_for_missing_order [DecidableEq V] {s t : V} {inside : List V} {index : Nat}
    (mag : BaseMAG g) (minimal : MinimalActive g condition s t inside)
    (missing : MissingOrder g s t inside index) :
    Nonempty (DiscFor g (s :: (inside ++ [t])) missing.left missing.center missing.right) := by
  obtain ⟨left, right, front, back, shape, first, second, says⟩ :=
    any_minimal_active_center_unshielded_or_discriminated mag minimal missing.insidePath
  have samePlace : SectionOf (s :: (inside ++ [t])) [left, missing.center, right] := ⟨front, back, shape⟩
  obtain ⟨rfl, rfl⟩ := neighbors_unique minimal.simple samePlace missing.consecutive
  rcases says with openEnds | ⟨source, earlier, witness, here⟩ | ⟨source, earlier, witness, back⟩
  · have distinct : missing.left ≠ missing.right := by
      intro eq
      have localDistinct := section_nodup missing.consecutive minimal.simple
      exact (List.nodup_cons.mp localDistinct).1 (by simp [eq])
    exact (missing.absent ⟨0, first, second, distinct, openEnds⟩).elim
  · exact ⟨⟨source, missing.left, missing.right, earlier, .inl ⟨rfl, rfl⟩, witness, .inl here⟩⟩
  · exact ⟨⟨source, missing.right, missing.left, earlier, .inr ⟨rfl, rfl⟩, witness, .inr back⟩⟩

/-- The full Lemma 3.21. Suppose an unordered triple remained. Every such
position has a discriminating section and an unordered parent triple
strictly between its source and center. A bounded set of such positions
would have reciprocal intervals, impossible in a MAG. -/
theorem minimal_active_path_triples_have_order {s t : V} {inside : List V}
    (mag : BaseMAG g) (minimal : MinimalActive g condition s t inside) :
    Triples (fun x y z => ∃ n, OrderedAtMost g n x y z) s inside t := by
  classical
  let full := s :: (inside ++ [t])
  let missing (index : Nat) := Nonempty (MissingOrder g s t inside index)
  let assigned (index : Nat) (broken : missing index) : MissingOrder g s t inside index :=
    Classical.choice broken
  let disc (index : Nat) (broken : missing index) :=
    Classical.choice (witness_for_missing_order mag minimal (assigned index broken))
  let start (index : Nat) : Nat :=
    if broken : missing index then full.idxOf (disc index broken).source else index
  have startFrom (index : Nat) (broken : missing index) :
      start index = full.idxOf (disc index broken).source := dite_eq_left broken
  have inBounds (index : Nat) (broken : missing index) : index ≤ full.length := by
    rw [← (assigned index broken).located]
    exact List.idxOf_le_length
  have different (index : Nat) (broken : missing index) : start index ≠ index := by
    have placed := (along_positions minimal.simple (disc index broken).route).1
    rw [startFrom index broken]
    intro same
    have contradiction := same.trans (assigned index broken).located.symm
    rcases placed with ⟨less, _⟩ | ⟨greater, _⟩
    · exact (Nat.ne_of_lt less) contradiction
    · exact (Nat.ne_of_lt greater) contradiction.symm
  have allHaveEarlier (index : Nat) (broken : missing index) :
      ∃ other, missing other ∧ StrictlyBetween (start index) other index := by
    apply Classical.byContradiction
    intro blocked
    let problem := assigned index broken
    let witness := disc index broken
    have orders : Triples (fun x y z => ∃ n, OrderedAtMost g n x y z)
        witness.source (witness.earlier ++ [witness.before]) problem.center := by
      apply all_triples_of_sections
      intro x b y place
      apply Classical.byContradiction
      intro noOrder
      obtain ⟨insideParents, forward | reverse⟩ := prefix_piece_in_full witness.route place
      · have inPath := triple_middle_internal minimal.simple forward
        have absent : missing (full.idxOf b) := ⟨⟨x, b, y, inPath, rfl, forward, noOrder⟩⟩
        have ranks := (along_positions minimal.simple witness.route).2 b
          (section_member forward (by simp))
        apply blocked
        refine ⟨full.idxOf b, absent, ?_⟩
        rw [startFrom index broken]
        have within := ranks.mp insideParents
        simpa only [(assigned index broken).located] using within
      · have inPath := triple_middle_internal minimal.simple reverse
        have absent : missing (full.idxOf b) :=
          ⟨⟨y, b, x, inPath, rfl, reverse, fun ordered => noOrder (reverse_has_order ordered)⟩⟩
        have ranks := (along_positions minimal.simple witness.route).2 b
          (section_member reverse (by simp))
        apply blocked
        refine ⟨full.idxOf b, absent, ?_⟩
        rw [startFrom index broken]
        have within := ranks.mp insideParents
        simpa only [(assigned index broken).located] using within
    have ordered := order_from_ordered_discriminating_prefix witness.route.route orders
    rcases witness.orient with ⟨left, right⟩ | ⟨right, left⟩
    · rw [left, right] at ordered
      exact problem.absent ordered
    · rw [right, left] at ordered
      exact problem.absent (reverse_has_order ordered)
  have none : ∀ index, ¬ missing index := by
    intro index bad
    obtain ⟨a, b, badA, badB, mutualA, mutualB⟩ := opposite_interval_dependencies missing start full.length
      inBounds ⟨index, bad⟩ different allHaveEarlier
    have firstWithin : StrictlyBetween (full.idxOf (disc b badB).source)
        (full.idxOf (assigned a badA).center) (full.idxOf (assigned b badB).center) := by
      rw [← startFrom b badB]
      change StrictlyBetween (start b) ((s :: (inside ++ [t])).idxOf (assigned a badA).center)
        ((s :: (inside ++ [t])).idxOf (assigned b badB).center)
      rw [(assigned a badA).located, (assigned b badB).located]
      exact mutualA
    have secondWithin : StrictlyBetween (full.idxOf (disc a badA).source)
        (full.idxOf (assigned b badB).center) (full.idxOf (assigned a badA).center) := by
      rw [← startFrom a badA]
      change StrictlyBetween (start a) ((s :: (inside ++ [t])).idxOf (assigned b badB).center)
        ((s :: (inside ++ [t])).idxOf (assigned a badA).center)
      rw [(assigned a badA).located, (assigned b badB).located]
      exact mutualB
    exact reciprocal_along_impossible minimal.simple mag (disc a badA).route (disc b badB).route
      secondWithin firstWithin
  apply all_triples_of_sections
  intro x b y located
  apply Classical.byContradiction
  intro notOrdered
  have realInterior := triple_middle_internal minimal.simple located
  exact none (full.idxOf b) ⟨⟨x, b, y, realInterior, rfl, located, notOrdered⟩⟩

theorem closest_path_triples_have_order : ClosestPathTriplesHaveOrder V := by
  intro graph mag cond s i t j inside cost closest
  exact minimal_active_path_triples_have_order mag closest.minimal

theorem common_discriminating_paths_sufficient_given_activation
    (activation : ClosestPathCollidersHaveOrderedActivation V) :
    CommonDiscriminatingPathCriterion V :=
  common_discriminating_paths_sufficient_given_closest_path_orders closest_path_triples_have_order activation

#print axioms minimal_active_path_triples_have_order
#print axioms common_discriminating_paths_sufficient_given_activation

end CtfLean.MinimalPathOrdered
