import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleMAGBow

/-! Split an inducing path at the one added bow. Its two old pieces
can be joined after a shortcut into the bow's child. -/

namespace CtfLean.InvisibleMAGBowProjection

open BowDownward LatentProjection MaximalProjectionCompletion InvisibleMAGBow

variable {V : Type} {g : Diagram V} {ok : V → Prop}

def BowAt (a b : V) (s t : V) : Prop := s = a ∧ t = b

private def BowEndpoints (a b s t : V) : Prop :=
  (s = a ∧ t = b) ∨ (s = b ∧ t = a)

private def OnPath (s t : V) (internal : List V) (x : V) : Prop :=
  x = s ∨ x = t ∨ x ∈ internal

private theorem on_tail_on_path {s u t : V} {internal : List V}
    {x : V} (present : OnPath u t internal x) : OnPath s t (u :: internal) x := by
  rcases present with first | last | contained
  · exact .inr (.inr (List.mem_cons.mpr (.inl first)))
  · exact .inr (.inl last)
  · exact .inr (.inr (List.mem_cons.mpr (.inr contained)))

private theorem prepend_vertex_not_on_tail {s u t : V} {inside : List V}
    (next : s ≠ u) (last : s ≠ t) (simple : s ∉ inside) :
    ¬ OnPath u t inside s := by
  rintro (same | same | member)
  · exact next same
  · exact last same
  · exact simple member

private theorem path_endpoints_distinct {s t : V} {first last : Bool} {inside : List V}
    (path : ColliderPath g ok s first t last inside) : s ≠ t := by
  cases path with
  | single distinct _ => exact distinct
  | prepend _ distinct _ _ _ _ => exact distinct

private theorem path_start_not_inside {s t : V} {first last : Bool} {inside : List V}
    (path : ColliderPath g ok s first t last inside) : s ∉ inside := by
  cases path with
  | single _ _ => exact List.not_mem_nil
  | prepend distinct _ fresh _ _ _ =>
    exact fun found => (List.mem_cons.mp found).elim distinct fresh

private theorem walk_of_collider_path {s t : V} {first last : Bool} {inside : List V}
    (path : ColliderPath g ok s first t last inside) : ColliderWalk g ok s first t last inside := by
  induction path with
  | single _ edge => exact .single edge
  | prepend _ _ _ edge admissible _ ih => exact .prepend edge admissible ih

private theorem classify_added_mark {a b s t : V} {first last : Bool}
    (edge : markedEdge (addBows g (BowAt a b)) s first t last) :
    markedEdge g s first t last ∨ BowEndpoints a b s t := by
  rcases edge with direct | reverse | ⟨h₁, h₂, (old | new) | (old | new)⟩
  · exact .inl (.inl direct)
  · exact .inl (.inr (.inl reverse))
  · exact .inl (.inr (.inr ⟨h₁, h₂, .inl old⟩))
  · exact .inr (.inl new)
  · exact .inl (.inr (.inr ⟨h₁, h₂, .inr old⟩))
  · exact .inr (.inr ⟨new.2, new.1⟩)

private theorem unchanged_mark_if_missing {a b omitted s t : V} {first last : Bool}
    (endpoint : omitted = a ∨ omitted = b)
    (notFirst : omitted ≠ s) (notLast : omitted ≠ t)
    (edge : markedEdge (addBows g (BowAt a b)) s first t last) :
    markedEdge g s first t last := by
  rcases classify_added_mark edge with old | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact old
  · exact (endpoint.elim notFirst notLast).elim
  · exact (endpoint.elim notLast notFirst).elim

private theorem old_path_if_missing {a b omitted s t : V} {first last : Bool} {inside : List V}
    (endpoint : omitted = a ∨ omitted = b)
    (path : ColliderPath (addBows g (BowAt a b)) ok s first t last inside) :
    ¬ OnPath s t inside omitted → ColliderPath g ok s first t last inside := by
  induction path with
  | single distinct edge =>
    intro absent
    exact .single distinct (unchanged_mark_if_missing endpoint
      (fun same => absent (.inl same)) (fun same => absent (.inr (.inl same))) edge)
  | prepend next last fresh edge admissible _ ih =>
    intro absent
    have old := unchanged_mark_if_missing endpoint (fun same => absent (.inl same))
      (fun same => absent (.inr (.inr (List.mem_cons.mpr (.inl same))))) edge
    exact .prepend next last fresh old admissible (ih (fun found => absent (on_tail_on_path found)))

private structure UsesBow (g : Diagram V) (ok : V → Prop) (a b s t : V) (first last : Bool) : Prop where
  before : s = a ∨ ∃ inside, ColliderWalk g ok s first a true inside ∧
    s ≠ a ∧ s ≠ b ∧ a ∉ inside ∧ b ∉ inside
  after : t = b ∨ ∃ inside, ColliderWalk g ok b true t last inside ∧
    t ≠ a ∧ t ≠ b ∧ a ∉ inside ∧ b ∉ inside
  firstAllowed : s = a ∨ ok a
  secondAllowed : t = b ∨ ok b

private theorem UsesBow.reverse {a b s t : V} {firstMark lastMark : Bool}
    (used : UsesBow g ok a b s t firstMark lastMark) : UsesBow g ok b a t s lastMark firstMark := by
  refine ⟨?_, ?_, used.secondAllowed, used.firstAllowed⟩
  · rcases used.after with same | ⟨inside, walk, first, second, noFirst, noSecond⟩
    · exact .inl same
    · exact .inr ⟨inside.reverse, walk.reverse, second, first,
        fun member => noSecond (List.mem_reverse.mp member),
        fun member => noFirst (List.mem_reverse.mp member)⟩
  · rcases used.before with same | ⟨inside, walk, first, second, noFirst, noSecond⟩
    · exact .inl same
    · exact .inr ⟨inside.reverse, walk.reverse, second, first,
        fun member => noSecond (List.mem_reverse.mp member),
        fun member => noFirst (List.mem_reverse.mp member)⟩

private theorem prepend_old_mark_to_bow_use {a b s u t : V} {first last : Bool}
    (edge : markedEdge g s first u true) (admissible : ok u) (notA : s ≠ a) (notB : s ≠ b)
    (used : UsesBow g ok a b u t true last) : UsesBow g ok a b s t first last := by
  refine ⟨.inr ?_, used.after, .inr (used.firstAllowed.elim (fun same => same ▸ admissible) id),
    used.secondAllowed⟩
  rcases used.before with rfl | ⟨inside, path, differentA, differentB, noA, noB⟩
  · exact ⟨[], .single edge, notA, notB, List.not_mem_nil, List.not_mem_nil⟩
  · exact ⟨u :: inside, .prepend edge admissible path, notA, notB,
      fun member => (List.mem_cons.mp member).elim (fun same => differentA same.symm) noA,
      fun member => (List.mem_cons.mp member).elim (fun same => differentB same.symm) noB⟩

private theorem bow_at_start {a b t : V} {first last : Bool} {inside : List V}
    (admissible : ok b) (absent : ¬ OnPath b t inside a)
    (suffix : ColliderPath g ok b true t last inside) : UsesBow g ok a b a t first last :=
  ⟨.inl rfl, .inr ⟨inside, walk_of_collider_path suffix,
      fun same => absent (.inr (.inl same.symm)), (path_endpoints_distinct suffix).symm,
      fun member => absent (.inr (.inr member)), path_start_not_inside suffix⟩,
    .inl rfl, .inr admissible⟩

private theorem split_added_bow {a b s t : V} {first last : Bool} {inside : List V}
    (path : ColliderPath (addBows g (BowAt a b)) ok s first t last inside) :
    ColliderPath g ok s first t last inside ∨
      ((UsesBow g ok a b s t first last ∨ UsesBow g ok b a s t first last) ∧ OnPath s t inside a ∧ OnPath s t inside b) := by
  induction path with
  | single distinct mark =>
    rcases classify_added_mark mark with prior | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (.single distinct prior)
    · exact .inr ⟨.inl ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl⟩, .inl rfl, .inr (.inl rfl)⟩
    · exact .inr ⟨.inr ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl⟩, .inr (.inl rfl), .inl rfl⟩
  | @prepend start nextVertex stop rest firstMark lastMark next finish fresh mark admitted suffix ih =>
    have notOnTail : ¬ OnPath nextVertex stop rest start := prepend_vertex_not_on_tail next finish fresh
    rcases classify_added_mark mark with old | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with unchanged | ⟨used, seenA, seenB⟩
      · exact .inl (.prepend next finish fresh old admitted unchanged)
      · have noA : start ≠ a := by
          intro same
          apply notOnTail
          rw [same]
          exact seenA
        have noB : start ≠ b := by
          intro same
          apply notOnTail
          rw [same]
          exact seenB
        exact .inr ⟨used.imp (prepend_old_mark_to_bow_use old admitted noA noB)
          (prepend_old_mark_to_bow_use old admitted noB noA),
          on_tail_on_path seenA, on_tail_on_path seenB⟩
    · exact .inr ⟨.inl (bow_at_start admitted notOnTail (old_path_if_missing (.inl rfl) suffix notOnTail)),
        .inl rfl, .inr (.inr List.mem_cons_self)⟩
    · exact .inr ⟨.inr (bow_at_start admitted notOnTail (old_path_if_missing (.inr rfl) suffix notOnTail)),
        .inr (.inr List.mem_cons_self), .inl rfl⟩

private theorem walk_to_internal_member {s t x : V} {first last : Bool} {inside : List V}
    (walk : ColliderWalk g ok s first t last inside) (member : x ∈ inside) :
    ok x ∧ ∃ prefixRoute, ColliderWalk g ok s first x true prefixRoute := by
  induction walk with
  | single _ => exact (List.not_mem_nil member).elim
  | prepend edge admitted _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨admitted, [], .single edge⟩
    · obtain ⟨selected, _, before⟩ := ih later
      exact ⟨selected, _, .prepend edge admitted before⟩

private theorem replace_one_forward_bow (mag : BaseMAG g) {a b s t : V} {firstMark lastMark : Bool}
    (invisible : InvisibleDirectedEdge g a b) (used : UsesBow g ok a b s t firstMark lastMark) :
    ∃ first last inside, ColliderWalk g ok s first t last inside := by
  classical
  have reachesChild : ∃ first inside, ColliderWalk g ok s first b true inside := by
    rcases used.before with rfl | ⟨inside, before, distinctA, distinctB, noA, noB⟩
    · exact ⟨false, [], .single (.inl ⟨rfl, rfl, invisible.1⟩)⟩
    · by_cases spouseShortcut : ∃ x ∈ inside, Spouses g x b
      · obtain ⟨x, member, paired⟩ := spouseShortcut
        obtain ⟨allowed, _, beginning⟩ := walk_to_internal_member before member
        exact ⟨firstMark, _, beginning.join rfl allowed (.single (.inr (.inr ⟨rfl, rfl, paired⟩)))⟩
      · have old := (invisible_prefix_parents mag before rfl distinctA noA b invisible distinctB noB
          (fun x member paired => spouseShortcut ⟨x, member, paired⟩)).2
        rcases old with arrow | paired
        · exact ⟨false, [], .single (.inl ⟨rfl, rfl, arrow⟩)⟩
        · exact ⟨true, [], .single (.inr (.inr ⟨rfl, rfl, paired⟩))⟩
  obtain ⟨first, _, before⟩ := reachesChild
  rcases used.after with rfl | ⟨_, after, _, different, _, _⟩
  · exact ⟨first, true, _, before⟩
  · have eligible := used.secondAllowed.resolve_left different
    exact ⟨first, lastMark, _, before.join rfl eligible after⟩

/-- Adding a bow at one invisible arrow preserves all inducing
adjacencies in the maximal no-selection projection. -/
theorem invisible_bow_projectedAdj_iff (mag : BaseMAG g) {a b : V}
    (invisible : InvisibleDirectedEdge g a b) (s t : V) :
    projectedAdj (addBows g (BowAt a b)) s t ↔ projectedAdj g s t := by
  constructor
  · rintro ⟨first, last, inside, route⟩
    have different := path_endpoints_distinct route
    rcases split_added_bow route with old | ⟨forward | reverse, _, _⟩
    · exact ⟨first, last, inside, old⟩
    · obtain ⟨_, _, _, walk⟩ := replace_one_forward_bow mag invisible forward
      obtain ⟨firstMark, lastMark, internal, resembles, _, _⟩ := simplify_collider_walk walk different
      exact ⟨firstMark, lastMark, internal, resembles⟩
    · obtain ⟨_, _, _, walk⟩ := replace_one_forward_bow mag invisible reverse.reverse
      obtain ⟨firstMark, lastMark, internal, resembles, _, _⟩ := simplify_collider_walk walk.reverse different
      exact ⟨firstMark, lastMark, internal, resembles⟩
  · rintro ⟨first, last, inside, route⟩
    exact ⟨first, last, inside, route.mono (by intro _ _ e; exact e) (by intro _ _ e; exact .inl e)⟩

theorem invisible_bow_dag_projects_back (mag : BaseMAG g) {a b : V}
    (invisible : InvisibleDirectedEdge g a b) :
    (∀ s t, DagProjectedAdj (addBows g (BowAt a b)) s t ↔ GraphAdj g s t) ∧
      (∀ s t, DagProjectedDirected (addBows g (BowAt a b)) s t ↔ g.directed s t) ∧
      (∀ s t, DagProjectedBidirected (addBows g (BowAt a b)) s t ↔ Spouses g s t) := by
  have preservesAdj (s t : V) :=
    (dagProjectedAdj_iff _ s t).trans ((invisible_bow_projectedAdj_iff mag invisible s t).trans
      ((dagProjectedAdj_iff _ s t).symm))
  have preservesMarks := dagBowDownward (small := BowAt a b) (large := BowAt a b)
    (by intro _ _ e; exact e) preservesAdj
  exact ⟨fun s t => (preservesAdj s t).trans (base_dag_adj_iff mag s t),
    fun s t => (preservesMarks.1 s t).trans (base_dag_directed_iff mag s t),
    fun s t => (preservesMarks.2 s t).trans (base_dag_bidirected_iff mag s t)⟩

#print axioms invisible_bow_projectedAdj_iff
#print axioms invisible_bow_dag_projects_back

end CtfLean.InvisibleMAGBowProjection
