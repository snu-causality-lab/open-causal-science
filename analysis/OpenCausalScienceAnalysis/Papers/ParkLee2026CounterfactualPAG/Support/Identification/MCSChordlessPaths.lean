import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IntrinsicSinks

/-! A finite graph with a collider-free acyclic orientation has the
induced-path property used in the maximum-cardinality-search proof.
A vertex outside an induced path adjacent to both endpoints is adjacent
to every interior vertex. -/

namespace CtfLean.MCSChordlessPaths

abbrev Rel (V : Type) := V → V → Prop

variable {V : Type} {adjacent : Rel V}

/-- A rank from an acyclic orientation whose incoming neighbors are
pairwise adjacent. Adjacent ranks must be distinct. -/
structure ColliderFreeRank (adjacent : Rel V) where
  rank : V → Nat
  distinct : ∀ {x y}, adjacent x y → rank x ≠ rank y
  clique : ∀ {x y z}, x ≠ z → adjacent x y → adjacent z y →
    rank x < rank y → rank z < rank y → adjacent x z

/-- A nonempty path, represented by endpoints and its interior list. -/
inductive Chordless (adjacent : Rel V) : V → List V → V → Prop
  | single : adjacent x z → Chordless adjacent x [] z
  | prepend : adjacent x y → x ≠ z → ¬ adjacent x z →
      (∀ v ∈ middle, x ≠ v ∧ ¬ adjacent x v) →
      Chordless adjacent y middle z → Chordless adjacent x (y :: middle) z

private theorem strict_neighbor {ranked : ColliderFreeRank adjacent} {x y : V}
    (edge : adjacent x y) (bound : ranked.rank x ≤ ranked.rank y) :
    ranked.rank x < ranked.rank y :=
  Nat.lt_of_le_of_ne bound (ranked.distinct edge)

private theorem step_increases (ranked : ColliderFreeRank adjacent)
    (symm : ∀ {x y}, adjacent x y → adjacent y x) {p x y : V}
    (inEdge : adjacent p x) (outEdge : adjacent x y)
    (noChord : p ≠ y ∧ ¬ adjacent p y) (up : ranked.rank p < ranked.rank x) :
    ranked.rank x < ranked.rank y := by
  by_cases upward : ranked.rank x < ranked.rank y
  · exact upward
  · exact (noChord.2 (ranked.clique noChord.1 inEdge (symm outEdge) up
      (strict_neighbor (symm outEdge) (Nat.le_of_not_gt upward)))).elim

private theorem ascent_to_endpoint (ranked : ColliderFreeRank adjacent)
    (symm : ∀ {x y}, adjacent x y → adjacent y x)
    {x endAt : V} {interior : List V} (path : Chordless adjacent x interior endAt)
    {previous : V} (incoming : adjacent previous x)
    (noChords : ∀ u ∈ interior ++ [endAt], previous ≠ u ∧ ¬ adjacent previous u)
    (rising : ranked.rank previous < ranked.rank x) : ranked.rank x < ranked.rank endAt := by
  induction path generalizing previous with
  | single last =>
    exact step_increases ranked symm incoming last (noChords _ List.mem_cons_self) rising
  | @prepend x y z middle step different absent untouched tail ih =>
    have movesUp := step_increases ranked symm incoming step (noChords _ List.mem_cons_self) rising
    have noFurtherChords (u : V) (listed : u ∈ middle ++ [z]) : x ≠ u ∧ ¬ adjacent x u := by
      rcases List.mem_append.mp listed with inside | final
      · exact untouched u inside
      · have same := List.mem_singleton.mp final
        subst u
        exact ⟨different, absent⟩
    exact Nat.lt_trans movesUp (ih step noFurtherChords movesUp)

private theorem intermediate_rank_bound (ranked : ColliderFreeRank adjacent)
    (symm : ∀ {x y}, adjacent x y → adjacent y x)
    {start endAt : V} {interior : List V} (path : Chordless adjacent start interior endAt) :
    ∀ u ∈ interior, ranked.rank u ≤ max (ranked.rank start) (ranked.rank endAt) := by
  induction path with
  | single _ => exact fun _ absent => (List.not_mem_nil absent).elim
  | @prepend x y z middle edge different absent untouched rest ih =>
    have nextBound : ranked.rank y ≤ max (ranked.rank x) (ranked.rank z) := by
      by_cases stays : ranked.rank y ≤ ranked.rank x
      · exact Nat.le_trans stays (Nat.le_max_left _ _)
      · have rising := Nat.lt_of_not_ge stays
        have noChords (u) (listed : u ∈ middle ++ [z]) : x ≠ u ∧ ¬ adjacent x u := by
          rcases List.mem_append.mp listed with inside | final
          · exact untouched u inside
          · have same := List.mem_singleton.mp final
            subst u
            exact ⟨different, absent⟩
        exact Nat.le_trans (Nat.le_of_lt (ascent_to_endpoint ranked symm rest edge noChords rising))
          (Nat.le_max_right _ _)
    intro u listed
    rcases List.mem_cons.mp listed with rfl | inside
    · exact nextBound
    · exact Nat.le_trans (ih u inside) (Nat.max_le.mpr ⟨nextBound, Nat.le_max_right _ _⟩)

theorem last_neighbor {x endAt : V} {inside : List V}
    (path : Chordless adjacent x inside endAt) :
    inside = [] ∨ ∃ prev ∈ inside, adjacent prev endAt := by
  induction path with
  | single _ => exact Or.inl rfl
  | prepend _ _ _ _ rest ih =>
    rcases ih with empty | ⟨prev, listed, last⟩
    · subst empty
      cases rest with
      | single last => exact Or.inr ⟨_, List.mem_cons_self, last⟩
    · exact Or.inr ⟨prev, List.mem_cons_of_mem _ listed, last⟩

private theorem no_induced_gap (ranked : ColliderFreeRank adjacent)
    (symm : ∀ {x y}, adjacent x y → adjacent y x)
    {external start finish : V} {inner : List V}
    (path : Chordless adjacent start inner finish) (nonempty : inner ≠ [])
    (opening : adjacent external start) (closing : adjacent external finish)
    (outside : ∀ x ∈ inner, external ≠ x)
    (noNeighbor : ∀ x ∈ inner, ¬ adjacent external x) : False := by
  cases path with
  | single _ => exact nonempty rfl
  | prepend incoming endsDistinct noShortcut untouched rest =>
    rename_i next middle
    have full : Chordless adjacent start (next :: middle) finish :=
      .prepend incoming endsDistinct noShortcut untouched rest
    have bounds := intermediate_rank_bound ranked symm full
    have aboveExternal : ranked.rank external < max (ranked.rank start) (ranked.rank finish) := by
      by_cases firstHigher : ranked.rank external < ranked.rank start
      · exact Nat.lt_of_lt_of_le firstHigher (Nat.le_max_left _ _)
      · by_cases lastHigher : ranked.rank external < ranked.rank finish
        · exact Nat.lt_of_lt_of_le lastHigher (Nat.le_max_right _ _)
        · exact (noShortcut (ranked.clique endsDistinct (symm opening) (symm closing)
            (strict_neighbor (symm opening) (Nat.le_of_not_gt firstHigher))
            (strict_neighbor (symm closing) (Nat.le_of_not_gt lastHigher)))).elim
    by_cases firstMax : ranked.rank finish ≤ ranked.rank start
    · rw [Nat.max_eq_left firstMax] at aboveExternal bounds
      have nextBelow := strict_neighbor (symm incoming) (bounds next List.mem_cons_self)
      exact noNeighbor next List.mem_cons_self
        (ranked.clique (outside next List.mem_cons_self) opening (symm incoming) aboveExternal nextBelow)
    · have lastMax : ranked.rank start ≤ ranked.rank finish := Nat.le_of_lt (Nat.lt_of_not_ge firstMax)
      rw [Nat.max_eq_right lastMax] at aboveExternal bounds
      obtain ⟨prev, listed, edge⟩ := (last_neighbor full).resolve_left (List.cons_ne_nil _ _)
      have lastBelow := strict_neighbor edge (bounds prev listed)
      exact noNeighbor prev listed (ranked.clique (outside prev listed) closing edge aboveExternal lastBelow)

private theorem prefix_to_first_neighbor {start endAt : V} {interior : List V}
    (path : Chordless adjacent start interior endAt) {accepts : V → Prop} (hit : accepts endAt) :
    ∃ last segment, Chordless adjacent start segment last ∧ accepts last ∧
      (∀ x ∈ segment, ¬ accepts x) ∧ (∀ x ∈ segment, x ∈ interior) ∧
      (last = endAt ∨ last ∈ interior) := by
  classical
  induction path with
  | single first =>
    exact ⟨_, [], .single first, hit, fun _ absent => (List.not_mem_nil absent).elim,
      fun _ absent => (List.not_mem_nil absent).elim, Or.inl rfl⟩
  | @prepend x y z middle edge distinct noShortcut untouched rest ih =>
    by_cases immediate : accepts y
    · exact ⟨y, [], .single edge, immediate, fun _ absent => (List.not_mem_nil absent).elim,
        fun _ absent => (List.not_mem_nil absent).elim, Or.inr List.mem_cons_self⟩
    · obtain ⟨last, segment, found, passed, noEarlier, contained, endOrInside⟩ := ih hit
      have ends : x ≠ last ∧ ¬ adjacent x last := endOrInside.elim
        (fun same => same.symm ▸ ⟨distinct, noShortcut⟩) (untouched last)
      have untouchedPrefix (u) (inside : u ∈ segment) := untouched u (contained u inside)
      refine ⟨last, y :: segment, .prepend edge ends.1 ends.2 untouchedPrefix found, passed, ?_, ?_, ?_⟩
      · intro u occurs
        exact (List.mem_cons.mp occurs).elim (fun same => same.symm ▸ immediate) (noEarlier u)
      · intro u occurs
        exact (List.mem_cons.mp occurs).elim (fun same => same.symm ▸ List.mem_cons_self)
          (fun inside => List.mem_cons_of_mem _ (contained u inside))
      · exact endOrInside.imp_right (List.mem_cons_of_mem _)

theorem outside_neighbor_of_endpoints (ranked : ColliderFreeRank adjacent)
    (symm : ∀ {x y}, adjacent x y → adjacent y x)
    {external start finish : V} {interior : List V}
    (path : Chordless adjacent start interior finish)
    (first : adjacent external start) (last : adjacent external finish)
    (outside : ∀ u ∈ interior, external ≠ u) :
    ∀ u ∈ interior, adjacent external u := by
  classical
  induction path with
  | single _ => exact fun _ absent => (List.not_mem_nil absent).elim
  | @prepend x y z middle edge distinct absent untouched rest ih =>
    by_cases next : adjacent external y
    · intro u listed
      rcases List.mem_cons.mp listed with rfl | inside
      · exact next
      · exact ih next last (fun u listed => outside u (List.mem_cons_of_mem _ listed)) u inside
    · obtain ⟨ending, segment, found, hit, noEarlier, contained, ends⟩ :=
        prefix_to_first_neighbor rest last
      have noShortcut : x ≠ ending ∧ ¬ adjacent x ending := ends.elim
        (fun same => same.symm ▸ ⟨distinct, absent⟩) (untouched ending)
      have noPrefixChord (u) (inside : u ∈ segment) := untouched u (contained u inside)
      have gap : Chordless adjacent x (y :: segment) ending :=
        .prepend edge noShortcut.1 noShortcut.2 noPrefixChord found
      have keepsOutside (u) (listed : u ∈ y :: segment) : external ≠ u := by
        rcases List.mem_cons.mp listed with rfl | inside
        · exact outside _ List.mem_cons_self
        · exact outside u (List.mem_cons_of_mem _ (contained u inside))
      have missing (u) (listed : u ∈ y :: segment) : ¬ adjacent external u := by
        rcases List.mem_cons.mp listed with rfl | inside
        · exact next
        · exact noEarlier u inside
      exact (no_induced_gap ranked symm gap (List.cons_ne_nil _ _) first hit keepsOutside missing).elim

#print axioms outside_neighbor_of_endpoints

end CtfLean.MCSChordlessPaths
