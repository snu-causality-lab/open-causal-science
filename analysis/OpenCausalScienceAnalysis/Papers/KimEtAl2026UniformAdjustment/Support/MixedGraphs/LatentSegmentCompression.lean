import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.HiddenColliderDetours
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.ObservedProjection

/-!
# Compressing latent noncollider stretches

Between distinct observed vertices, a directed-DAG walk with only latent
noncolliders in its interior has one of three signed shapes: a forward
directed route, its reverse, or a hidden fork. A hidden fork yields a
simple bidirected trek in the ordinary projection of the promoted DAG.
-/

namespace CtfLean.LatentSegmentCompression

open BowDownward WorldTerms HiddenElimination ObservedProjection MSeparation
  MActiveWalks HiddenColliderDetours

variable {Node : Type} {graph : Graph Node} {visible condition : Node → Prop}

def SegmentAt (visible : Node → Prop) (vertex : Node) (incoming outgoing : Bool) : Prop :=
  ¬ visible vertex ∧ ¬ (incoming = true ∧ outgoing = true)

def SegmentShape (graph : Graph Node) (visible : Node → Prop) (x : Node) (a : Bool)
    (y : Node) (b : Bool) : Prop :=
  (a = false ∧ b = true ∧ ThroughHidden graph visible x y) ∨
  (a = true ∧ b = false ∧ ThroughHidden graph visible y x) ∨
  (a = true ∧ b = true ∧ ∃ common, ¬ visible common ∧
    HiddenRoute graph visible common x ∧ HiddenRoute graph visible common y)

private theorem dag_edge_cases {x y : Node} {a b : Bool}
    (mark : markedEdge (dagDiagram graph) x a y b) :
    (a = false ∧ b = true ∧ graph.parent x y) ∨
    (a = true ∧ b = false ∧ graph.parent y x) := by
  rcases mark with forward | backward | ⟨_, _, impossible⟩
  · exact Or.inl forward
  · exact Or.inr backward
  · exact (impossible.elim id id).elim

private theorem append_hidden_step {start middle finish : Node}
    (route : HiddenRoute graph visible start middle) (hidden : ¬ visible middle)
    (last : graph.parent middle finish) : HiddenRoute graph visible start finish := by
  induction route with
  | here => exact .prepend last hidden (.here _)
  | prepend first notVisible _ ih => exact .prepend first notVisible (ih hidden last)

/-- Inside a latent noncollider stretch, a forward edge cannot be
followed by a backward edge. -/
theorem classify_segment {x y : Node} {a b : Bool} {inside : List Node}
    (walk : MixedWalk (dagDiagram graph) (SegmentAt visible) x a y b inside) :
    SegmentShape graph visible x a y b := by
  induction walk with
  | @edge x y a b step =>
    rcases dag_edge_cases step with ⟨atStart, atEnd, goesForward⟩ | ⟨atStart, atEnd, goesBackward⟩
    · exact Or.inl ⟨atStart, atEnd, y, .here y, goesForward⟩
    · exact Or.inr (Or.inl ⟨atStart, atEnd, x, .here x, goesBackward⟩)
  | @prepend x mid stop a i o b inside step turn suffix ih =>
    rcases dag_edge_cases step with ⟨rfl, rfl, forward⟩ | ⟨rfl, rfl, backward⟩
    · rcases ih with ⟨rfl, atFinish, cursor, later, starts⟩ | ⟨heads, _⟩ | ⟨heads, _⟩
      · exact Or.inl ⟨rfl, atFinish, mid, .prepend starts turn.1 later, forward⟩
      · exact (turn.2 ⟨rfl, heads⟩).elim
      · exact (turn.2 ⟨rfl, heads⟩).elim
    · rcases ih with ⟨rfl, atFinish, cursor, later, starts⟩ | ⟨rfl, atFinish, cursor, later, starts⟩ |
        ⟨rfl, atFinish, common, hidden, reachesMid, reachesStop⟩
      · exact Or.inr (Or.inr ⟨rfl, atFinish, mid, turn.1,
          .prepend backward turn.1 (.here x), .prepend starts turn.1 later⟩)
      · exact Or.inr (Or.inl ⟨rfl, atFinish, cursor, append_hidden_step later turn.1 backward, starts⟩)
      · exact Or.inr (Or.inr ⟨rfl, atFinish, common, hidden,
          append_hidden_step reachesMid turn.1 backward, reachesStop⟩)

/-- Only pairs of observed vertices must be distinct. Hidden vertices may
still repeat on either side of an observed turn or inside a segment. -/
def ObservedUnique (visible : Node → Prop) (entries : List Node) : Prop :=
  entries.Pairwise (fun x y => visible x → visible y → x ≠ y)

private theorem split_member {T : Type} {xs : List T} {x : T} (inside : x ∈ xs) :
    ∃ before after, xs = before ++ x :: after := by
  induction xs with
  | nil => exact (List.not_mem_nil inside).elim
  | cons top rest ih =>
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨[], rest, rfl⟩
    · obtain ⟨front, back, equal⟩ := ih later
      exact ⟨top :: front, back, congrArg (List.cons top) equal⟩

private theorem split_duplicate_observed {xs : List Node} (repeats : ¬ ObservedUnique visible xs) :
    ∃ x, visible x ∧ ∃ before loop after, xs = before ++ x :: (loop ++ x :: after) := by
  classical
  induction xs with
  | nil => exact (repeats List.Pairwise.nil).elim
  | cons top rest ih =>
    by_cases repeated : visible top ∧ top ∈ rest
    · obtain ⟨loop, after, eq⟩ := split_member repeated.2
      exact ⟨top, repeated.1, [], loop, after, congrArg (List.cons top) eq⟩
    · have noDuplicateAtTop : ∀ b ∈ rest, visible top → visible b → top ≠ b := by
        intro b mem first _ equal
        exact repeated ⟨first, equal.symm ▸ mem⟩
      obtain ⟨x, seen, before, loop, after, shape⟩ :=
        ih (fun unique => repeats (List.pairwise_cons.mpr ⟨noDuplicateAtTop, unique⟩))
      exact ⟨x, seen, top :: before, loop, after, congrArg (List.cons top) shape⟩

private theorem observed_unique_with_ends {x y : Node} (different : x ≠ y) {inside : List Node}
    (firstNotRepeated : x ∉ inside) (lastNotRepeated : y ∉ inside)
    (interiorUnique : ObservedUnique visible inside) :
    ObservedUnique visible (x :: (inside ++ [y])) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_, List.pairwise_append.mpr ⟨interiorUnique, List.pairwise_singleton _ _, ?_⟩⟩
  · intro v mem _ _ equal
    subst v
    exact (List.mem_append.mp mem).elim firstNotRepeated
      (fun atEnd => different (List.mem_singleton.mp atEnd))
  · intro v mem w later _ _ equal
    exact lastNotRepeated ((equal.trans (List.mem_singleton.mp later)) ▸ mem)

/-- Remove cycles only at observed vertices so a new splice never creates a
latent collider. The only allowed cycles removed are inside a repaired walk
between distinct observed endpoints. -/
theorem erase_repeated_observed
    {x y : Node} (different : x ≠ y) {a b : Bool} {inside : List Node}
    (path : MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition)
      x a y b inside) :
    ∃ a' b' shorter, MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition)
      x a' y b' shorter ∧ ObservedUnique visible (x :: (shorter ++ [y])) := by
  classical
  suffices reduce : ∀ len, ∀ a b (inside : List Node), inside.length = len →
      MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition) x a y b inside →
      ∃ a' b' shorter, MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition)
        x a' y b' shorter ∧ ObservedUnique visible (x :: (shorter ++ [y])) from
    reduce inside.length a b inside rfl path
  intro len
  refine Nat.lt_wfRel.wf.induction (C := fun n => ∀ a b (inside : List Node), inside.length = n →
      MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition) x a y b inside →
      ∃ a' b' shorter, MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition)
        x a' y b' shorter ∧ ObservedUnique visible (x :: (shorter ++ [y]))) len ?_
  intro current ih a b interior count walk
  by_cases revisitsSource : x ∈ interior
  · obtain ⟨i, o, front, remaining, shape, before, turn, suffix⟩ := walk.split revisitsSource
    apply ih remaining.length ?_ o b remaining rfl suffix
    change remaining.length < current
    rw [← count, shape, List.length_append, List.length_cons]
    omega
  by_cases revisitsTarget : y ∈ interior
  · obtain ⟨i, o, remaining, after, shape, first, turn, last⟩ := walk.split revisitsTarget
    apply ih remaining.length ?_ a i remaining rfl first
    change remaining.length < current
    rw [← count, shape, List.length_append, List.length_cons]
    omega
  by_cases unique : ObservedUnique visible interior
  · exact ⟨a, b, interior, walk, observed_unique_with_ends different revisitsSource revisitsTarget unique⟩
  obtain ⟨pivot, seen, before, loopInner, after, shape⟩ := split_duplicate_observed unique
  have original : MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition)
      x a y b (before ++ pivot :: (loopInner ++ pivot :: after)) := shape ▸ walk
  obtain ⟨i, o, beginning, firstTurn, later⟩ :=
    MActiveWalks.MixedWalk.splitAt before (loopInner ++ pivot :: after) original
  obtain ⟨i', o', cycle, lastTurn, ending⟩ := MActiveWalks.MixedWalk.splitAt loopInner after later
  have activeCycle := cycle.mapInterior (fun _ _ _ _ both => both.1)
  have joint : LatentNoncolliderAt graph visible condition pivot i o' :=
    ⟨active_turn_of_removing_cycle firstTurn.1 lastTurn.1 activeCycle, fun _ => seen⟩
  have joined := beginning.join joint ending
  apply ih (before ++ pivot :: after).length ?_ a b (before ++ pivot :: after) rfl joined
  change (before ++ pivot :: after).length < current
  rw [← count, shape]
  simp only [List.length_append, List.length_cons]
  omega

/-- Split at the first observed interior vertex, if any. The first piece
contains only latent noncolliders. -/
theorem first_observed_split {x y : Node} {a b : Bool} {inside : List Node}
    (path : MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition)
      x a y b inside) :
    MixedWalk (dagDiagram graph) (SegmentAt visible) x a y b inside ∨
      ∃ (pivot : Node) (i o : Bool) (before after : List Node),
        visible pivot ∧ inside = before ++ pivot :: after ∧
        MixedWalk (dagDiagram graph) (SegmentAt visible) x a pivot i before ∧
        LatentNoncolliderAt graph visible condition pivot i o ∧
        MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition) pivot o y b after := by
  induction path with
  | edge mark => exact Or.inl (.edge mark)
  | @prepend x next stop a i o b inside mark turn suffix ih =>
    by_cases seen : visible next
    · exact Or.inr ⟨next, i, o, [], inside, seen, rfl, .edge mark, turn, suffix⟩
    · have unmarked : SegmentAt visible next i o := ⟨seen, fun heads => seen (turn.2 heads)⟩
      rcases ih with allHidden | ⟨pivot, incoming, outgoing, before, after, seen, shape,
        first, atObs, remainder⟩
      · exact Or.inl (.prepend mark unmarked allHidden)
      · exact Or.inr ⟨pivot, incoming, outgoing, next :: before, after, seen,
          congrArg (List.cons next) shape, .prepend mark unmarked first, atObs, remainder⟩

section PromotedDAG

universe v s

variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type s}
variable {fullGraph : Graph Full} {visible : Full → Prop}

def promotedCondition (visible : Full → Prop) (condition : Observed visible → Prop)
    (vertex : Sum Full Root) : Prop :=
  match vertex with
  | .inl node => ∃ seen : visible node, condition ⟨node, seen⟩
  | .inr _ => False

theorem promotedCondition_observed (given : Observed visible → Prop)
    (node : Sum Full Root) (provided : promotedCondition visible given node) :
    promotedVisible visible node := by
  cases node with
  | inl node => exact provided.choose
  | inr root => exact provided.elim

private theorem unpromote_hidden_route (scm : RootSCM Value RootValue fullGraph)
    {start finish : Sum Full Root}
    (path : HiddenRoute (promotedGraph scm) (promotedVisible visible) start finish) :
    ∀ x, start = .inl x →
      ∃ y, finish = .inl y ∧ HiddenRoute fullGraph visible x y := by
  induction path with
  | here vertex =>
    intro x eq
    exact ⟨x, eq, .here x⟩
  | @prepend p middle last edge hidden rest ih =>
    intro x eq
    subst p
    cases middle with
    | inl mid =>
      obtain ⟨y, equal, untranslated⟩ := ih mid rfl
      exact ⟨y, equal, .prepend edge hidden untranslated⟩
    | inr root => exact edge.elim

private theorem promoted_arrow_through_hidden (scm : RootSCM Value RootValue fullGraph)
    (x y : Observed visible)
    (through : ThroughHidden (promotedGraph scm) (promotedVisible visible)
      (.inl x.val) (.inl y.val)) :
    ObservedParent fullGraph visible x y := by
  obtain ⟨cursor, tail, first⟩ := through
  cases cursor with
  | inl next =>
    obtain ⟨target, eq, suffix⟩ := unpromote_hidden_route scm tail next rfl
    have same : target = y.val := (Sum.inl.inj eq).symm
    exact ⟨next, same ▸ suffix, first⟩
  | inr root => exact first.elim

private theorem segment_projected_marked (scm : RootSCM Value RootValue fullGraph)
    (x y : Observed visible) (different : x ≠ y) {a b : Bool} {inside : List (Sum Full Root)}
    (segment : MixedWalk (dagDiagram (promotedGraph scm)) (SegmentAt (promotedVisible visible))
      (.inl x.val) a (.inl y.val) b inside) :
    markedEdge (ordinaryProjection scm visible) x a y b := by
  rcases classify_segment segment with ⟨rfl, rfl, goesForward⟩ | ⟨rfl, rfl, goesBackward⟩ |
    ⟨rfl, rfl, common, hidden, left, right⟩
  · exact .inl ⟨rfl, rfl, promoted_arrow_through_hidden scm x y goesForward⟩
  · exact .inr (.inl ⟨rfl, rfl, promoted_arrow_through_hidden scm y x goesBackward⟩)
  · exact .inr (.inr ⟨rfl, rfl, Or.inl
      (simple_fork_of_hidden_fork scm visible ⟨different, common, hidden, left, right⟩)⟩)

private theorem active_observed_projects (scm : RootSCM Value RootValue fullGraph)
    (given : Observed visible → Prop) (x : Observed visible) (i o : Bool)
    (turn : ActiveAt (dagDiagram (promotedGraph scm)) (promotedCondition visible given) (.inl x.val) i o) :
    ActiveAt (ordinaryProjection scm visible) given x i o := by
  constructor
  · intro heads
    obtain ⟨node, member, reaches⟩ := turn.1 heads
    cases node with
    | inl y =>
      obtain ⟨seen, inCondition⟩ := member
      exact ⟨⟨y, seen⟩, inCondition, (observed_ancestry_iff_promoted scm visible x ⟨y, seen⟩).mpr reaches⟩
    | inr root => exact member.elim
  · intro noCollider member
    exact turn.2 noCollider ⟨x.property, member⟩

/-- Compress all latent-only segments in a repaired walk. Endpoint marks
are unchanged, and full directed ancestry transports collider activation. -/
theorem repaired_walk_projects (scm : RootSCM Value RootValue fullGraph)
    (given : Observed visible → Prop) (source target : Observed visible) {a b : Bool}
    {fullInterior : List (Sum Full Root)}
    (path : MixedWalk (dagDiagram (promotedGraph scm))
      (LatentNoncolliderAt (promotedGraph scm) (promotedVisible visible) (promotedCondition visible given))
        (.inl source.val) a (.inl target.val) b fullInterior)
    (unique : ObservedUnique (promotedVisible visible)
      (.inl source.val :: (fullInterior ++ [.inl target.val]))) :
    ∃ projectedInterior, MixedWalk (ordinaryProjection scm visible)
      (ActiveAt (ordinaryProjection scm visible) given) source a target b projectedInterior := by
  suffices complete : ∀ len, ∀ (first : Observed visible) (initial : Bool)
      (inside : List (Sum Full Root)), inside.length = len →
      MixedWalk (dagDiagram (promotedGraph scm))
        (LatentNoncolliderAt (promotedGraph scm) (promotedVisible visible) (promotedCondition visible given))
          (.inl first.val) initial (.inl target.val) b inside →
      ObservedUnique (promotedVisible visible) (.inl first.val :: (inside ++ [.inl target.val])) →
      ∃ projectedInterior, MixedWalk (ordinaryProjection scm visible)
        (ActiveAt (ordinaryProjection scm visible) given) first initial target b projectedInterior from
    complete fullInterior.length source a fullInterior rfl path unique
  intro length
  refine Nat.lt_wfRel.wf.induction (C := fun len => ∀ (first : Observed visible) (initial : Bool)
      (inside : List (Sum Full Root)), inside.length = len →
      MixedWalk (dagDiagram (promotedGraph scm))
        (LatentNoncolliderAt (promotedGraph scm) (promotedVisible visible) (promotedCondition visible given))
          (.inl first.val) initial (.inl target.val) b inside →
      ObservedUnique (promotedVisible visible) (.inl first.val :: (inside ++ [.inl target.val])) →
      ∃ projectedInterior, MixedWalk (ordinaryProjection scm visible)
        (ActiveAt (ordinaryProjection scm visible) given) first initial target b projectedInterior) length ?_
  intro length ih first initial inside count walk unique
  have uniqueTail := List.pairwise_cons.mp unique
  rcases first_observed_split walk with whole |
    ⟨pivot, incoming, outgoing, front, rest, atObserved, shape, start, turn, suffix⟩
  · have different : first ≠ target := fun eq => uniqueTail.1 (.inl target.val)
      (List.mem_append_right _ List.mem_cons_self) first.property target.property
        (congrArg (fun x : Observed visible => Sum.inl x.val) eq)
    exact ⟨[], .edge (segment_projected_marked scm first target different whole)⟩
  · cases pivot with
    | inr root => exact atObserved.elim
    | inl node =>
      let next : Observed visible := ⟨node, atObserved⟩
      have different : first ≠ next := by
        intro equal
        have member : (Sum.inl node : Sum Full Root) ∈ inside ++ [.inl target.val] := by
          exact List.mem_append_left _ (shape.symm ▸ List.mem_append_right _ List.mem_cons_self)
        exact uniqueTail.1 (.inl node) member first.property atObserved
          (congrArg (fun x : Observed visible => Sum.inl x.val) equal)
      have shorter : rest.length < length := by
        rw [← count, shape, List.length_append, List.length_cons]
        omega
      have newUnique : ObservedUnique (promotedVisible visible)
          (.inl node :: (rest ++ [.inl target.val])) := by
        have original := uniqueTail.2
        rw [shape, List.append_assoc] at original
        exact (List.pairwise_append.mp original).2.1
      obtain ⟨remaining, nextWalk⟩ := ih rest.length shorter next outgoing rest rfl suffix newUnique
      exact ⟨next :: remaining, .prepend (segment_projected_marked scm first next different start)
        (active_observed_projects scm given next incoming outgoing turn.1) nextWalk⟩

/-- Every observed m-connection in an arbitrary primitive-root promoted
full DAG holds in its ordinary latent projection, for any observed
conditioning set and without a bound on the hidden graph. -/
theorem full_mconnection_projects (scm : RootSCM Value RootValue fullGraph)
    (given : Observed visible → Prop) (source target : Observed visible)
    (connected : MConnected (dagDiagram (promotedGraph scm)) (promotedCondition visible given)
      (.inl source.val) (.inl target.val)) :
    MConnected (ordinaryProjection scm visible) given source target := by
  obtain ⟨a, b, _, walk, simple⟩ := connected
  have distinctFull : (Sum.inl source.val : Sum Full Root) ≠ .inl target.val :=
    fun equal => (List.nodup_cons.mp simple).1 (List.mem_append_right _ (List.mem_singleton.mpr equal))
  have distinct : source ≠ target := fun equal => distinctFull
    (congrArg (fun x : Observed visible => Sum.inl x.val) equal)
  obtain ⟨inside, repaired⟩ := remove_hidden_colliders (promotedCondition_observed given) walk
  obtain ⟨a', b', shortened, clean, unique⟩ := erase_repeated_observed distinctFull repaired
  obtain ⟨projected, active⟩ := repaired_walk_projects scm given source target clean unique
  exact (active_walk_iff_mconnected (ordinaryProjection scm visible) given source target distinct).mp
    ⟨a', b', projected, active⟩

end PromotedDAG

#print axioms classify_segment
#print axioms erase_repeated_observed
#print axioms first_observed_split
#print axioms repaired_walk_projects
#print axioms full_mconnection_projects

end CtfLean.LatentSegmentCompression
