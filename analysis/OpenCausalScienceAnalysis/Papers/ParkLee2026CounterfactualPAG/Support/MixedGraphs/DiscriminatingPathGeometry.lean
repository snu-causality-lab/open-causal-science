import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DiscriminatingSectionPositions

/-! Discriminating sections of the same simple route cannot have
reciprocal dependencies. -/

namespace CtfLean.DiscriminatingPathGeometry

open BowDownward LatentProjection
open LEGMarkEquivalence DiscriminatingPathTransfer MinimalDiscrimination MinimalPathTriples
open DiscriminatingIntervalOrder ReciprocalDiscriminatingPaths DiscriminatingSectionPositions

variable {V : Type} {g : Diagram V}

structure Along (g : Diagram V) (whole : List V) (source before center endpoint : V)
    (earlier : List V) : Prop where
  route : Discriminates g source before center endpoint earlier
  location : SectionOf whole (source :: (earlier ++ [before, center, endpoint])) ∨
    SectionOf whole.reverse (source :: (earlier ++ [before, center, endpoint]))

private theorem reverse_simple {whole : List V} (simple : whole.Nodup) : whole.reverse.Nodup :=
  List.pairwise_reverse.mpr (simple.imp (fun e => Ne.symm e))

theorem along_member {whole earlier : List V} {source before center endpoint x : V}
    (path : Along g whole source before center endpoint earlier)
    (inside : x ∈ source :: (earlier ++ [before, center, endpoint])) : x ∈ whole := by
  rcases path.location with given | backwards
  · exact section_member given inside
  · exact List.mem_reverse.mp (section_member backwards inside)

private theorem forward_positions [DecidableEq V] {whole earlier : List V}
    {source before center endpoint : V} (simple : whole.Nodup)
    (contains : SectionOf whole (source :: (earlier ++ [before, center, endpoint]))) :
    whole.idxOf source < whole.idxOf center ∧ whole.idxOf endpoint = whole.idxOf center + 1 ∧
      (∀ x, x ∈ earlier ++ [before] ↔
        whole.idxOf source < whole.idxOf x ∧ whole.idxOf x < whole.idxOf center) := by
  apply section_positions simple
  simpa only [List.append_assoc, List.singleton_append] using contains

theorem along_positions [DecidableEq V] {whole earlier : List V} {source before center endpoint : V}
    (simple : whole.Nodup) (path : Along g whole source before center endpoint earlier) :
    ((whole.idxOf source < whole.idxOf center ∧ whole.idxOf endpoint = whole.idxOf center + 1) ∨
      (whole.idxOf center < whole.idxOf source ∧ whole.idxOf endpoint + 1 = whole.idxOf center)) ∧
    ∀ x ∈ whole, x ∈ earlier ++ [before] ↔
      StrictlyBetween (whole.idxOf source) (whole.idxOf x) (whole.idxOf center) := by
  rcases path.location with given | backwards
  · obtain ⟨start, finish, exactly⟩ := forward_positions simple given
    refine ⟨.inl ⟨start, finish⟩, ?_⟩
    intro x _
    exact ⟨fun e => .inl ((exactly x).mp e), fun inner => (exactly x).mpr (inner.resolve_right
      (fun opposite => Nat.not_lt_of_ge (Nat.le_of_lt start) (Nat.lt_trans opposite.1 opposite.2)))⟩
  · obtain ⟨start, finish, exactly⟩ := forward_positions (reverse_simple simple) backwards
    have idxS := index_of_reverse simple (along_member path (List.mem_cons_self : source ∈ _))
    have idxC := index_of_reverse simple (along_member path
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) :
        center ∈ _))
    have idxE := index_of_reverse simple (along_member path
      (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) :
          endpoint ∈ _))
    refine ⟨.inr ⟨by omega, by omega⟩, ?_⟩
    intro x belongs
    have idxX := index_of_reverse simple belongs
    rw [exactly x]
    constructor
    · rintro ⟨_, _⟩
      exact .inr ⟨by omega, by omega⟩
    · rintro (⟨_, _⟩ | ⟨_, _⟩)
      · omega
      · exact ⟨by omega, by omega⟩

theorem triple_positions [DecidableEq V] {whole : List V} {x y z : V}
    (simple : whole.Nodup) (present : SectionOf whole [x, y, z]) :
    whole.idxOf x + 1 = whole.idxOf y ∧ whole.idxOf y + 1 = whole.idxOf z := by
  obtain ⟨front, after, shape⟩ := present
  have xIndex := index_of_window_start simple shape
  have yShape : whole = (front ++ [x]) ++ [y, z] ++ after := by
    simpa only [List.append_assoc, List.singleton_append] using shape
  have zShape : whole = (front ++ [x, y]) ++ [z] ++ after := by
    simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using shape
  have yIndex := index_of_window_start simple yShape
  have zIndex := index_of_window_start simple zShape
  simp only [List.length_append, List.length_cons, List.length_nil] at yIndex zIndex
  omega

theorem neighbors_unique [DecidableEq V] {whole : List V} {x x' y z z' : V}
    (simple : whole.Nodup) (first : SectionOf whole [x, y, z]) (second : SectionOf whole [x', y, z']) :
    x = x' ∧ z = z' := by
  have ⟨before, after⟩ := triple_positions simple first
  have ⟨before', after'⟩ := triple_positions simple second
  constructor
  · exact index_unique (section_member first List.mem_cons_self)
      (section_member second List.mem_cons_self) (by omega)
  · have last {a b c : V} : c ∈ [a,b,c] := by simp
    exact index_unique (section_member first last) (section_member second last) (by omega)

private theorem final_triple_forward {whole earlier : List V} {source before center endpoint : V}
    (path : Along g whole source before center endpoint earlier) :
    SectionOf whole [before,center,endpoint] ∨ SectionOf whole [endpoint,center,before] := by
  have shorter : SectionOf (source :: (earlier ++ [before,center,endpoint])) [before,center,endpoint] :=
    ⟨source :: earlier, [], by simp only [List.cons_append, List.append_nil]⟩
  rcases path.location with forward | backwards
  · exact .inl (sections_compose forward shorter)
  · exact .inr (by simpa only [List.reverse_reverse, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append] using reverse_section (sections_compose backwards shorter))

theorem triple_for_member {p : V → V → V → Prop} {source stop x : V} {inside : List V}
    (all : Triples p source inside stop) (mem : x ∈ inside) :
    ∃ left right, p left x right ∧ SectionOf (source :: (inside ++ [stop])) [left, x, right] := by
  induction inside generalizing source with
  | nil => exact (List.not_mem_nil mem).elim
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · cases tail with
      | nil => exact ⟨source, stop, all.1, [], [], rfl⟩
      | cons next later => exact ⟨source, next, all.1, [], later ++ [stop], rfl⟩
    · obtain ⟨left, right, evidence, contained⟩ := ih all.2 rest
      have smaller : SectionOf (source :: ((head :: tail) ++ [stop])) (head :: (tail ++ [stop])) :=
        ⟨[source], [], by rw [List.append_nil]; rfl⟩
      exact ⟨left, right, evidence, sections_compose smaller contained⟩

theorem all_triples_of_sections {p : V → V → V → Prop} {source stop : V} {inside : List V}
    (all : ∀ x y z, SectionOf (source :: (inside ++ [stop])) [x,y,z] → p x y z) :
    Triples p source inside stop := by
  induction inside generalizing source with
  | nil => trivial
  | cons head tail ih =>
    have first : p source head (tail.headD stop) := by
      apply all
      cases tail with
      | nil => exact ⟨[], [], rfl⟩
      | cons next later => exact ⟨[], later ++ [stop], rfl⟩
    exact ⟨first, ih (fun x y z piece => all x y z
      (sections_compose ⟨[source], [], by rw [List.append_nil]; rfl⟩
        piece))⟩

private theorem parent_in_along_is_path_collider {whole earlier : List V}
    {source before center endpoint x : V}
    (path : Along g whole source before center endpoint earlier) (inside : x ∈ earlier ++ [before]) :
    ∃ left right, TripleCollider g left x right ∧ SectionOf whole [left,x,right] := by
  obtain ⟨_, _, route⟩ := path.route.route
  obtain ⟨left, right, labels, subsection⟩ := triple_for_member (all_parent_triples_are_colliders route) inside
  have containsRun : SectionOf (source :: (earlier ++ [before,center,endpoint]))
      (source :: ((earlier ++ [before]) ++ [center])) :=
    ⟨[], [endpoint], by
      simp only [List.nil_append, List.cons_append, List.append_assoc]⟩
  have current := sections_compose containsRun subsection
  rcases path.location with fwd | rev
  · exact ⟨left, right, labels, sections_compose fwd current⟩
  · exact ⟨right, left, ⟨labels.2, labels.1⟩, by
      simpa only [List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append] using reverse_section (sections_compose rev current)⟩

theorem second_run_makes_first_center_collider [DecidableEq V] {whole : List V}
    {source₁ before₁ center₁ endpoint₁ source₂ before₂ center₂ endpoint₂ : V} {earlier₁ earlier₂ : List V}
    (simple : whole.Nodup) (first : Along g whole source₁ before₁ center₁ endpoint₁ earlier₁)
    (second : Along g whole source₂ before₂ center₂ endpoint₂ earlier₂)
    (included : center₁ ∈ earlier₂ ++ [before₂]) : TripleCollider g before₁ center₁ endpoint₁ := by
  obtain ⟨left, right, isCollider, whereAlong⟩ := parent_in_along_is_path_collider second included
  rcases final_triple_forward first with start | backward
  · obtain ⟨rfl, rfl⟩ := neighbors_unique simple start whereAlong
    exact isCollider
  · obtain ⟨rfl, rfl⟩ := neighbors_unique simple backward whereAlong
    exact ⟨isCollider.2, isCollider.1⟩

/-- Reciprocal interval dependencies cannot arise from discriminating
sections of one simple path in a maximal ancestral graph. -/
theorem reciprocal_along_impossible [DecidableEq V] {whole : List V} (simple : whole.Nodup)
    (mag : BaseMAG g)
    {s₁ p₁ c₁ y₁ s₂ p₂ c₂ y₂ : V} {earlier₁ earlier₂ : List V}
    (first : Along g whole s₁ p₁ c₁ y₁ earlier₁) (second : Along g whole s₂ p₂ c₂ y₂ earlier₂)
    (inside₂ : StrictlyBetween (whole.idxOf s₁) (whole.idxOf c₂) (whole.idxOf c₁))
    (inside₁ : StrictlyBetween (whole.idxOf s₂) (whole.idxOf c₁) (whole.idxOf c₂)) : False := by
  obtain ⟨one, memOne⟩ := along_positions simple first
  obtain ⟨two, memTwo⟩ := along_positions simple second
  have belongs₁ : c₁ ∈ whole := along_member first (by simp)
  have belongs₂ : c₂ ∈ whole := along_member second (by simp)
  have inFirst := (memOne c₂ belongs₂).mpr inside₂
  have inSecond := (memTwo c₁ belongs₁).mpr inside₁
  have collider₁ := second_run_makes_first_center_collider simple first second inSecond
  have collider₂ := second_run_makes_first_center_collider simple second first inFirst
  apply reciprocal_discriminating_sections_impossible mag first.route second.route
    collider₁ collider₂ inSecond inFirst
  · have endIn : y₁ ∈ whole := along_member first (by simp)
    have sourceIn : s₂ ∈ whole := along_member second (by simp)
    by_cases samePos : whole.idxOf y₁ = whole.idxOf s₂
    · exact .inl (index_unique endIn sourceIn samePos)
    · apply Or.inr
      apply (memTwo y₁ endIn).mpr
      rcases one with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases two with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases inside₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases inside₂ with ⟨_, _⟩ | ⟨_, _⟩
      all_goals first | omega | exact .inl ⟨by omega, by omega⟩ | exact .inr ⟨by omega, by omega⟩
  · have endIn : y₂ ∈ whole := along_member second (by simp)
    have sourceIn : s₁ ∈ whole := along_member first (by simp)
    by_cases samePos : whole.idxOf y₂ = whole.idxOf s₁
    · exact .inl (index_unique endIn sourceIn samePos)
    · apply Or.inr
      apply (memOne y₂ endIn).mpr
      rcases one with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases two with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases inside₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases inside₂ with ⟨_, _⟩ | ⟨_, _⟩
      all_goals first | omega | exact .inl ⟨by omega, by omega⟩ | exact .inr ⟨by omega, by omega⟩

#print axioms reciprocal_along_impossible

end CtfLean.DiscriminatingPathGeometry
