import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGMarkAncestry
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGMarkSchedule

/-! Maximality after adding one arrowhead under the local mark conditions. -/

namespace CtfLean.LEGMarkMaximality

open BowDownward LatentProjection MaximalProjectionCompletion
open MAGMarkExtension MSeparation LEGMarkSelection LEGMarkAncestry

variable {V : Type} {g : Diagram V} {a b : V}

private theorem ancestry_forbidden_by_head
    (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    {x y : V} {mark : Bool} (edge : markedEdge g x mark y true) :
    ¬ Ancestor g.directed y x := by
  rcases edge with ⟨_, _, forward⟩ | ⟨_, no, _⟩ | ⟨_, _, spouse⟩
  · exact acyclic forward
  · cases no
  · exact (ancestral x y spouse).2

private theorem adj_of_marked {x y : V} {i j : Bool} (edge : markedEdge g x i y j) :
    GraphAdj g x y := by
  rcases edge with ⟨_, _, forward⟩ | ⟨_, _, backward⟩ | ⟨_, _, spouse⟩
  · exact .inl forward
  · exact .inr (.inl backward)
  · exact .inr (.inr spouse)

private theorem spouse_edge {x y : V} (spouse : Spouses g x y) : markedEdge g x true y true :=
  .inr (.inr ⟨rfl, rfl, spouse⟩)

private theorem ColliderWalk.toMixedParents {d t : V} {i j : Bool} {inside : List V}
    (walk : ColliderWalk g (fun x => g.directed x b) d i t j inside) :
    MixedWalk g (ParentCollider g b) d i t j inside := by
  induction walk with
  | single e => exact .edge e
  | prepend e parent _ ih => exact .prepend e ⟨rfl, rfl, parent⟩ ih

private theorem bypass_last_edge (parents : ParentsAndSpouses g a b)
    {d : V} {mark : Bool} (edge : markedEdge g d mark a true) :
    g.directed d b ∨ Spouses g d b := by
  rcases edge with ⟨_, _, incoming⟩ | ⟨_, no, _⟩ | ⟨_, _, spouse⟩
  · exact .inl (parents.parent d incoming)
  · cases no
  · exact parents.spouse d spouse

/-- Moving backward through an inducing path earlier ending at the changed
tail, one either finds a spouse of the new edge's head or reaches a parent
at the start. The retained earlier ends with an arrowhead at the head. -/
theorem collapse_parent_prefix (mag : BaseMAG g)
    (parents : ParentsAndSpouses g a b) (noDisc : ¬ HasDiscriminatingPath g a b)
    {ok : V → Prop} {d : V} {first : Bool} {inside : List V}
    (path : ColliderWalk g ok d first a true inside) (distinct : d ≠ b)
    (avoidsHead : ∀ x ∈ inside, x ≠ b) :
    (g.directed d b ∧ ColliderWalk g (fun x => g.directed x b) d first a true inside) ∨
    ∃ first' shorter, ColliderWalk g ok d first' b true shorter ∧ (first = true → first' = true) := by
  generalize sameA : a = last at path
  generalize sameMark : true = finish at path
  induction path with
  | @single d first last finish edge =>
    subst last
    subst finish
    rcases bypass_last_edge parents edge with direct | spouse
    · exact .inl ⟨direct, .single edge⟩
    · exact .inr ⟨true, [], .single (spouse_edge spouse), fun _ => rfl⟩
  | @prepend d first x last finish rest step xOK suffix ih =>
    subst last
    subst finish
    have different : x ≠ b := avoidsHead x List.mem_cons_self
    rcases ih different (fun v member => avoidsHead v (List.mem_cons_of_mem _ member)) rfl rfl with
      ⟨parentX, parentSuffix⟩ | ⟨opening, shorter, shortcut, preserves⟩
    · have parentWalk := ColliderWalk.prepend step parentX parentSuffix
      have adjacent : GraphAdj g d b := Classical.byContradiction fun absent =>
        noDisc ⟨d, first, true, x :: rest, distinct, absent, by simp,
          ColliderWalk.toMixedParents parentWalk⟩
      rcases adjacent with direct | backwards | spouse
      · exact .inl ⟨direct, parentWalk⟩
      · exact (ancestry_forbidden_by_head mag.acyclic mag.ancestral step
          (.tail (.tail (.refl x) parentX) backwards)).elim
      · exact .inr ⟨true, [], .single (spouse_edge spouse), fun _ => rfl⟩
    · have : opening = true := preserves rfl
      subst opening
      exact .inr ⟨first, x :: shorter, .prepend step xOK shortcut, id⟩

private theorem keep_edge_or_changed {x y : V} {i j : Bool}
    (edge : markedEdge (markChanged g a b) x i y j) :
    markedEdge g x i y j ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rcases edge with ⟨rfl, rfl, keep⟩ | ⟨rfl, rfl, keep⟩ |
    ⟨rfl, rfl, (keep | same) | (keep | same)⟩
  · exact .inl (.inl ⟨rfl, rfl, keep.1⟩)
  · exact .inl (.inr (.inl ⟨rfl, rfl, keep.1⟩))
  · exact .inl (spouse_edge (Or.inl keep))
  · exact .inr (.inl same)
  · exact .inl (spouse_edge (Or.inr keep))
  · exact .inr (.inr ⟨same.2, same.1⟩)

private theorem restore_walk_away_from_tail {ok : V → Prop} {x y : V} {i j : Bool}
    {inside : List V} (path : ColliderWalk (markChanged g a b) ok x i y j inside)
    (start : x ≠ a) (stop : y ≠ a) (avoid : a ∉ inside) :
    ColliderWalk g ok x i y j inside := by
  have keep {u v : V} {k l : Bool}
      (edge : markedEdge (markChanged g a b) u k v l) (uNe : u ≠ a) (vNe : v ≠ a) :
      markedEdge g u k v l := by
    rcases keep_edge_or_changed edge with old | ⟨first, _⟩ | ⟨_, last⟩
    · exact old
    · exact (uNe first).elim
    · exact (vNe last).elim
  induction path with
  | single edge => exact .single (keep edge start stop)
  | @prepend x i middle y j inside edge okMiddle _ ih =>
    have later : a ≠ middle ∧ a ∉ inside := by
      simpa only [List.mem_cons, not_or] using avoid
    exact .prepend (keep edge start (Ne.symm later.1)) okMiddle (ih (Ne.symm later.1) stop later.2)

private theorem scan_after_tail {ok : V → Prop} {t : V} {first endmark : Bool}
    {inside : List V} (path : ColliderWalk (markChanged g a b) ok a first t endmark inside)
    (distinct : a ≠ b) (stop : t ≠ a) (avoid : a ∉ inside) :
    ColliderWalk g ok a first t endmark inside ∨
      (t = b ∧ inside = []) ∨
      ∃ rest, inside = b :: rest ∧ ok b ∧ ColliderWalk g ok b true t endmark rest := by
  cases path with
  | single edge =>
    rcases keep_edge_or_changed edge with old | ⟨_, same⟩ | ⟨same, _⟩
    · exact .inl (.single old)
    · exact .inr (.inl ⟨same, rfl⟩)
    · exact (distinct same).elim
  | prepend edge atMiddle suffix =>
    rename_i middle rest
    have later : a ≠ middle ∧ a ∉ rest := by
      simpa only [List.mem_cons, not_or] using avoid
    have restored := restore_walk_away_from_tail suffix (Ne.symm later.1) stop later.2
    rcases keep_edge_or_changed edge with old | ⟨_, same⟩ | ⟨same, _⟩
    · exact .inl (.prepend old atMiddle restored)
    · subst middle
      exact .inr (.inr ⟨rest, rfl, atMiddle, restored⟩)
    · exact (distinct same).elim

private theorem restore_tail_endpoint (arrow : g.directed a b)
    {ok : V → Prop} {t : V} {first endmark : Bool}
    {inside : List V} (path : ColliderWalk (markChanged g a b) ok a first t endmark inside)
    (distinct : a ≠ b) (stop : t ≠ a) (avoid : a ∉ inside) :
    ∃ i j, ColliderWalk g ok a i t j inside := by
  have direct : markedEdge g a false b true := .inl ⟨rfl, rfl, arrow⟩
  rcases scan_after_tail path distinct stop avoid with kept | ⟨rfl, rfl⟩ | ⟨rest, rfl, okB, suffix⟩
  · exact ⟨_, _, kept⟩
  · exact ⟨_, _, .single direct⟩
  · exact ⟨_, _, .prepend direct okB suffix⟩

private theorem scan_keeps_when_head_absent
    {ok : V → Prop} {t : V} {first endmark : Bool} {inside : List V}
    (path : ColliderWalk (markChanged g a b) ok a first t endmark inside)
    (distinct : a ≠ b) (stop : t ≠ a) (avoid : a ∉ inside) (stopHead : t ≠ b)
    (avoidHead : ∀ x ∈ inside, x ≠ b) :
    ColliderWalk g ok a first t endmark inside := by
  rcases scan_after_tail path distinct stop avoid with kept | ⟨same, _⟩ | ⟨rest, rfl, _⟩
  · exact kept
  · exact (stopHead same).elim
  · exact (avoidHead b List.mem_cons_self rfl).elim

private theorem walks_of_inducing_path {n : Diagram V} {ok : V → Prop}
    {s t : V} {i j : Bool} {inside : List V}
    (path : ColliderPath n ok s i t j inside) :
    ColliderWalk n ok s i t j inside ∧
      (s :: (inside ++ [t])).Nodup := by
  induction path with
  | single distinct edge => exact ⟨.single edge, by simp [distinct]⟩
  | prepend hd last fresh edge okMiddle _ ih =>
    refine ⟨.prepend edge okMiddle ih.1, List.nodup_cons.mpr ⟨?_, ih.2⟩⟩
    intro present
    rcases List.mem_cons.mp present with first | later
    · exact hd first
    · exact (List.mem_append.mp later).elim fresh (fun h => last (List.mem_singleton.mp h))

private theorem ColliderWalk.mapKnown {n : Diagram V} {ok new : V → Prop}
    {s t : V} {i j : Bool} {inside : List V} (path : ColliderWalk n ok s i t j inside)
    (preserves : ∀ x, ok x → new x) :
    ColliderWalk n new s i t j inside := by
  induction path with
  | single step => exact .single step
  | prepend step acceptable _ ih => exact .prepend step (preserves _ acceptable) ih

private theorem split_at_collider {n : Diagram V} {ok : V → Prop} {s t x : V}
    {i j : Bool} {first last : List V}
    (path : ColliderWalk n ok s i t j (first ++ x :: last)) :
    ColliderWalk n ok s i x true first ∧ ok x ∧ ColliderWalk n ok x true t j last := by
  induction first generalizing s i with
  | nil =>
    cases path with
    | prepend step acceptable suffix => exact ⟨.single step, acceptable, suffix⟩
  | cons y earlier ih =>
    cases path with
    | prepend step acceptable suffix =>
      obtain ⟨earlier, atX, later⟩ := ih suffix
      exact ⟨.prepend step acceptable earlier, atX, later⟩

private theorem arrow_from_head_precludes_ancestry
    {n : Diagram V} (acyclic : Acyclic n)
    (ancestral : ∀ x y, Spouses n x y → ¬ Ancestor n.directed x y ∧ ¬ Ancestor n.directed y x)
    {s t : V} {i j : Bool} {inside : List V}
    (path : ColliderWalk n (EndpointAncestor n s t) s i t j inside)
    (nontrivial : inside ≠ []) : ¬ Ancestor n.directed s t := by
  intro connected
  have notEmpty : inside.reverse ≠ [] := by
    intro equal
    have eq := congrArg List.reverse equal
    exact nontrivial (by simpa using eq)
  have backwards := path.reverse
  generalize reverseShape : inside.reverse = reversed at backwards
  cases backwards with
  | single _ => exact notEmpty reverseShape
  | prepend edge midEarlier _ =>
    exact ancestry_forbidden_by_head acyclic ancestral edge
      (midEarlier.elim (fun before => ancestor_trans before connected) id)

private theorem restore_ancestor_at_marks {s t x : V} :
    EndpointAncestor (markChanged g a b) s t x → EndpointAncestor g s t x := by
  exact Or.imp (ancestor_mono (r := DeleteArrow g a b) (fun {_ _} e => e.1))
    (ancestor_mono (r := DeleteArrow g a b) (fun {_ _} e => e.1))

private theorem collapse_new_ancestral_break (mag : BaseMAG g) (arrow : g.directed a b)
    (noAlt : ¬ Ancestor (DeleteArrow g a b) a b) (parents : ParentsAndSpouses g a b)
    (noDisc : ¬ HasDiscriminatingPath g a b)
    {s t : V} {i j : Bool} {inside before after : List V}
    (whole : ColliderWalk (markChanged g a b) (EndpointAncestor (markChanged g a b) s t)
      s i t j inside) (nontrivial : inside ≠ []) (distinct : s ≠ t)
    (startAway : s ≠ a) (startNotHead : s ≠ b) (avoidHead : ∀ x ∈ before, x ≠ b)
    (earlier : ColliderWalk g (EndpointAncestor g s t) s i a true before)
    (remainder : t = b ∨
      (EndpointAncestor (markChanged g a b) s t b ∧
        ColliderWalk g (EndpointAncestor g s t) b true t j after)) :
    GraphAdj g s t := by
  rcases collapse_parent_prefix mag parents noDisc earlier startNotHead avoidHead with
    ⟨direct, _⟩ | ⟨i', shortened, newPrefix, _⟩
  · rcases remainder with same | ⟨atB, _⟩
    · exact .inl (same.symm ▸ direct)
    · have remain : (markChanged g a b).directed s b := ⟨direct, fun same => startAway same.1⟩
      have acyclic := markChanged_acyclic (g := g) (a := a) (b := b) mag.acyclic
      have ancestral := markChanged_ancestral mag arrow noAlt
      have toT := atB.resolve_left (acyclic remain)
      exact (arrow_from_head_precludes_ancestry acyclic ancestral whole nontrivial
        (ancestor_trans (.tail (.refl s) remain) toT)).elim
  · rcases remainder with same | ⟨atB, suffix⟩
    · subst t
      obtain ⟨f, l, rest, simple, _, _⟩ := simplify_collider_walk newPrefix distinct
      exact mag.maximal s b ⟨f, l, rest, simple⟩
    · have trimmed := newPrefix.join rfl (restore_ancestor_at_marks atB) suffix
      obtain ⟨f, l, rest, simple, _, _⟩ := simplify_collider_walk trimmed distinct
      exact mag.maximal s t ⟨f, l, rest, simple⟩

private theorem restore_when_break_right (mag : BaseMAG g) (arrow : g.directed a b)
    (noAlt : ¬ Ancestor (DeleteArrow g a b) a b) (parents : ParentsAndSpouses g a b)
    (noDisc : ¬ HasDiscriminatingPath g a b)
    {s t : V} {i j : Bool} {before after keptAfter : List V}
    (whole : ColliderWalk (markChanged g a b) (EndpointAncestor (markChanged g a b) s t)
      s i t j (before ++ a :: after)) (distinct : s ≠ t)
    (simple : (s :: ((before ++ a :: after) ++ [t])).Nodup)
    (headRight : b ∈ after ++ [t])
    (remainder : t = b ∨
      (EndpointAncestor (markChanged g a b) s t b ∧
        ColliderWalk g (EndpointAncestor g s t) b true t j keptAfter)) :
    GraphAdj g s t := by
  have divided : ((s :: before) ++ (a :: (after ++ [t]))).Nodup := by
    simpa only [List.cons_append, List.append_assoc] using simple
  have splitUnique := List.nodup_append.mp divided
  have headSeparate (x : V) (left : x ∈ s :: before) : x ≠ b :=
    splitUnique.2.2 x left b (List.mem_cons_of_mem _ headRight)
  have tailSeparate (x : V) (left : x ∈ s :: before) : x ≠ a :=
    splitUnique.2.2 x left a List.mem_cons_self
  have sourceAway : s ≠ a := tailSeparate s List.mem_cons_self
  have sourceHead : s ≠ b := headSeparate s List.mem_cons_self
  have avoidHead : ∀ x ∈ before, x ≠ b :=
    fun x mem => headSeparate x (List.mem_cons_of_mem _ mem)
  have avoidTail : a ∉ before :=
    fun mem => tailSeparate a (List.mem_cons_of_mem _ mem) rfl
  obtain ⟨oldLeft, _, _⟩ := split_at_collider whole
  have oldFirst : ColliderWalk g (EndpointAncestor g s t) s i a true before := by
    have weakened := ColliderWalk.mapKnown oldLeft
      (fun _ => restore_ancestor_at_marks (a := a) (b := b))
    have restored := scan_keeps_when_head_absent weakened.reverse
      (fun eq => mag.acyclic a b arrow (eq ▸ .refl a)) sourceAway
      (by simpa only [List.mem_reverse] using avoidTail) sourceHead
      (fun x has => avoidHead x (List.mem_reverse.mp has))
    simpa only [List.reverse_reverse] using restored.reverse
  have nontrivial : before ++ a :: after ≠ [] := by simp
  exact collapse_new_ancestral_break mag arrow noAlt parents noDisc whole nontrivial distinct
    sourceAway sourceHead avoidHead oldFirst remainder

private theorem swap_adjacency {n : Diagram V} {s t : V} (edge : GraphAdj n s t) :
    GraphAdj n t s := by
  rcases edge with fwd | rev | pair
  · exact .inr (.inl fwd)
  · exact .inl rev
  · exact .inr (.inr (pair.elim Or.inr Or.inl))

private theorem restore_internal_tail (mag : BaseMAG g) (arrow : g.directed a b)
    (noAlt : ¬ Ancestor (DeleteArrow g a b) a b) (parents : ParentsAndSpouses g a b)
    (noDisc : ¬ HasDiscriminatingPath g a b)
    {s t : V} {i j : Bool} {before after : List V}
    (whole : ColliderWalk (markChanged g a b) (EndpointAncestor (markChanged g a b) s t)
      s i t j (before ++ a :: after)) (distinct : s ≠ t)
    (simple : (s :: ((before ++ a :: after) ++ [t])).Nodup) :
    GraphAdj g s t := by
  have divided : ((s :: before) ++ (a :: (after ++ [t]))).Nodup := by
    simpa only [List.cons_append, List.append_assoc] using simple
  have splitUnique := List.nodup_append.mp divided
  have sourceAway : s ≠ a := splitUnique.2.2 s List.mem_cons_self a List.mem_cons_self
  have leftAway : a ∉ before := fun mem =>
    splitUnique.2.2 a (List.mem_cons_of_mem _ mem) a List.mem_cons_self rfl
  have rightAway := (List.nodup_cons.mp splitUnique.2.1).1
  have targetAway : t ≠ a := fun eq => rightAway
    (List.mem_append_right _ (List.mem_singleton.mpr eq.symm))
  have tailAwayHead : a ≠ b := fun eq => mag.acyclic a b arrow (eq ▸ .refl a)
  obtain ⟨first, atA, second⟩ := split_at_collider whole
  have leftCase := scan_after_tail first.reverse tailAwayHead sourceAway
    (by simpa only [List.mem_reverse] using leftAway)
  have rightCase := scan_after_tail second tailAwayHead targetAway
    (fun mem => rightAway (List.mem_append_left _ mem))
  have wholeReverse : ColliderWalk (markChanged g a b) (EndpointAncestor (markChanged g a b) t s)
      t j s i (after.reverse ++ a :: before.reverse) := by
    have flipped := ColliderWalk.mapKnown whole.reverse
      (fun _ h => h.elim Or.inr Or.inl :
        ∀ v, EndpointAncestor (markChanged g a b) s t v →
          EndpointAncestor (markChanged g a b) t s v)
    simpa only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
      using flipped
  have simpleReverse : (t :: ((after.reverse ++ a :: before.reverse) ++ [s])).Nodup := by
    have reverse : (s :: ((before ++ a :: after) ++ [t])).reverse.Nodup :=
      List.pairwise_reverse.mpr (simple.imp (fun different => Ne.symm different))
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
      List.singleton_append, List.nil_append, List.cons_append] using reverse
  have leftBreak {rest : List V} (headLeft : b ∈ before.reverse ++ [s])
      (remaining : s = b ∨
        (EndpointAncestor (markChanged g a b) t s b ∧
          ColliderWalk g (EndpointAncestor g t s) b true s i rest)) : GraphAdj g s t :=
    swap_adjacency (restore_when_break_right mag arrow noAlt parents noDisc wholeReverse
      distinct.symm simpleReverse headLeft remaining)
  have rightBreak {rest : List V} (headRight : b ∈ after ++ [t])
      (remaining : t = b ∨
        (EndpointAncestor (markChanged g a b) s t b ∧
          ColliderWalk g (EndpointAncestor g s t) b true t j rest)) : GraphAdj g s t :=
    restore_when_break_right mag arrow noAlt parents noDisc whole distinct simple headRight remaining
  rcases rightCase with keepRight | ⟨endsAtB, _⟩ | ⟨rest, form, atB, rightFromB⟩
  · rcases leftCase with keepLeft | ⟨startsAtB, _⟩ | ⟨rest, form, atB, leftFromB⟩
    · have kept := keepLeft.reverse.join rfl atA keepRight
      have restored := ColliderWalk.mapKnown kept
        (fun _ => restore_ancestor_at_marks (a := a) (b := b))
      obtain ⟨f, l, rest, path, _, _⟩ := simplify_collider_walk restored distinct
      exact mag.maximal s t ⟨f, l, rest, path⟩
    · exact leftBreak (rest := []) (List.mem_append_right _ (List.mem_singleton.mpr startsAtB.symm))
        (.inl startsAtB)
    · have headLeft : b ∈ before.reverse ++ [s] :=
        List.mem_append_left _ (form.symm ▸ List.mem_cons_self)
      have newAtB : EndpointAncestor (markChanged g a b) t s b := atB.elim Or.inr Or.inl
      have weakened := ColliderWalk.mapKnown leftFromB
        (fun v h => restore_ancestor_at_marks (a := a) (b := b)
          (h.elim Or.inr Or.inl : EndpointAncestor (markChanged g a b) t s v))
      exact leftBreak headLeft (.inr ⟨newAtB, weakened⟩)
  · exact rightBreak (rest := []) (List.mem_append_right _ (List.mem_singleton.mpr endsAtB.symm))
      (.inl endsAtB)
  · have headRight : b ∈ after ++ [t] :=
      List.mem_append_left _ (form.symm ▸ List.mem_cons_self)
    have restored := ColliderWalk.mapKnown rightFromB (fun _ => restore_ancestor_at_marks (a := a) (b := b))
    exact rightBreak headRight (.inr ⟨atB, restored⟩)

private theorem restore_inducing_adjacency (mag : BaseMAG g) (arrow : g.directed a b)
    (noAlt : ¬ Ancestor (DeleteArrow g a b) a b) (parents : ParentsAndSpouses g a b)
    (noDisc : ¬ HasDiscriminatingPath g a b)
    {s t : V} (adj : projectedAdj (markChanged g a b) s t) : GraphAdj g s t := by
  classical
  obtain ⟨i, j, inside, path⟩ := adj
  obtain ⟨walk, simple⟩ := walks_of_inducing_path path
  have noRepeatSource := (List.nodup_cons.mp simple).1
  have noRepeatTarget := (List.nodup_append.mp (List.nodup_cons.mp simple).2).2.2
  have distinct : s ≠ t :=
    fun eq => noRepeatSource (List.mem_append_right _ (List.mem_singleton.mpr eq))
  have restore {f l : Bool} {rest : List V}
      (old : ColliderWalk g (EndpointAncestor (markChanged g a b) s t) s f t l rest) :
      GraphAdj g s t := by
    have converted := ColliderWalk.mapKnown old
      (fun _ => restore_ancestor_at_marks (a := a) (b := b))
    obtain ⟨first, final, inside', trimmed, _, _⟩ := simplify_collider_walk converted distinct
    exact mag.maximal s t ⟨first, final, inside', trimmed⟩
  have unequal : a ≠ b := fun eq => mag.acyclic a b arrow (eq ▸ .refl a)
  by_cases atSource : s = a
  · subst s
    obtain ⟨f, l, old⟩ := restore_tail_endpoint arrow walk unequal distinct.symm
      (fun mem => noRepeatSource (List.mem_append_left _ mem))
    exact restore old
  by_cases atTarget : t = a
  · subst t
    obtain ⟨f, l, old⟩ := restore_tail_endpoint arrow walk.reverse unequal distinct
      (fun mem => noRepeatTarget a (List.mem_reverse.mp mem) a List.mem_cons_self rfl)
    exact restore old.reverse
  by_cases interior : a ∈ inside
  · obtain ⟨before, after, form⟩ := List.append_of_mem interior
    subst inside
    exact restore_internal_tail mag arrow noAlt parents noDisc walk distinct simple
  · exact restore (restore_walk_away_from_tail walk atSource atTarget interior)

theorem markChanged_preserves_maximality (mag : BaseMAG g) (arrow : g.directed a b)
    (noAlt : ¬ Ancestor (DeleteArrow g a b) a b) (parents : ParentsAndSpouses g a b)
    (noDisc : ¬ HasDiscriminatingPath g a b) : BaseMAG (markChanged g a b) := by
  refine ⟨fun _ _ h => markChanged_acyclic mag.acyclic h,
    markChanged_ancestral mag arrow noAlt, ?_⟩
  intro s t projected
  exact (LEGMarkSchedule.reverse_mark_change arrow).sameSkeleton s t |>.mpr
    (restore_inducing_adjacency mag arrow noAlt parents noDisc projected)

#print axioms collapse_parent_prefix
#print axioms markChanged_preserves_maximality

end CtfLean.LEGMarkMaximality
