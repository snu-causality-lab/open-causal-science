import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.BowDownward

/-!
# Canonical latent expansion of a directed–bidirected graph

Every unordered bidirected pair introduces one new root whose two children are
the incident observed vertices. The latent and observed types are disjoint.
Endpoint marks are retained on paths, and the interior lists are simple.
-/

namespace CtfLean.LatentProjection

open BowDownward

variable {V : Type}

def Spouses (g : Diagram V) (x y : V) : Prop :=
  g.bidirected x y ∨ g.bidirected y x

/-- Equality is extensional equality of the two-element child set. -/
def Hidden (g : Diagram V) :=
  {children : V → Prop // ∃ x y, x ≠ y ∧ Spouses g x y ∧ children = fun v => v = x ∨ v = y}

def hiddenPair (g : Diagram V) (x y : V) (distinct : x ≠ y) (pair : Spouses g x y) : Hidden g :=
  ⟨fun v => v = x ∨ v = y, ⟨x, y, distinct, pair, rfl⟩⟩

theorem hiddenPair_swap (g : Diagram V) (x y : V) (distinct : x ≠ y) (pair : Spouses g x y) :
    hiddenPair g x y distinct pair =
      hiddenPair g y x (Ne.symm distinct) (pair.elim Or.inr Or.inl) := by
  apply Subtype.ext
  funext v
  exact propext or_comm

abbrev Vertex (g : Diagram V) := Sum V (Hidden g)
abbrev observed {g : Diagram V} (x : V) : Vertex g := .inl x
abbrev latent {g : Diagram V} (h : Hidden g) : Vertex g := .inr h

def canonicalEdge (g : Diagram V) : Rel (Vertex g)
  | .inl x, .inl y => g.directed x y
  | .inr h, .inl y => h.val y
  | _, .inr _ => False

/-- A topological rank of the directed part extends by assigning all hidden
roots rank zero. In particular the resulting directed graph is acyclic. -/
def canonicalRank (g : Diagram V) (observedRank : V → Nat) : Vertex g → Nat
  | .inl v => observedRank v + 1
  | .inr _ => 0

theorem canonical_rank_increases (g : Diagram V) (rank : V → Nat)
    (increases : ∀ x y, g.directed x y → rank x < rank y)
    {x y : Vertex g} (edge : canonicalEdge g x y) :
    canonicalRank g rank x < canonicalRank g rank y := by
  cases x <;> cases y
  · exact Nat.succ_lt_succ (increases _ _ edge)
  · exact edge.elim
  · exact Nat.zero_lt_succ _
  · exact edge.elim

theorem ancestor_rank_le {W : Type} {r : Rel W} (rank : W → Nat)
    (increases : ∀ {x y}, r x y → rank x < rank y)
    {x y : W} (ancestry : Ancestor r x y) : rank x ≤ rank y := by
  induction ancestry with
  | refl => exact Nat.le_refl _
  | tail _ edge ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (increases edge))

theorem canonical_acyclic (g : Diagram V) (rank : V → Nat)
    (increases : ∀ x y, g.directed x y → rank x < rank y)
    {x y : Vertex g} (edge : canonicalEdge g x y) :
    ¬ Ancestor (canonicalEdge g) y x := by
  intro ancestor
  exact Nat.not_lt_of_ge
    (ancestor_rank_le (canonicalRank g rank) (canonical_rank_increases g rank increases) ancestor)
    (canonical_rank_increases g rank increases edge)

private theorem ancestor_observed_of (g : Diagram V) {x y : V} (old : Ancestor g.directed x y) :
    Ancestor (canonicalEdge g) (observed x) (observed y) := by
  induction old with
  | refl => exact .refl _
  | tail _ edge ih => exact .tail ih edge

private theorem ancestor_from_observed (g : Diagram V) (x : V) {vertex : Vertex g}
    (reach : Ancestor (canonicalEdge g) (observed x) vertex) :
    ∃ y, vertex = observed y ∧ Ancestor g.directed x y := by
  induction reach with
  | refl => exact ⟨x, rfl, .refl x⟩
  | @tail middle last _ edge ih =>
    obtain ⟨y, isObserved, reaches⟩ := ih
    subst middle
    cases last with
    | inl z => exact ⟨z, rfl, .tail reaches edge⟩
    | inr h => exact edge.elim

/-- There are no new directed ancestral relations between observed vertices. -/
theorem observed_ancestor_iff (g : Diagram V) (x y : V) :
    Ancestor (canonicalEdge g) (observed x) (observed y) ↔ Ancestor g.directed x y := by
  constructor
  · intro reach
    obtain ⟨z, same, ancestral⟩ := ancestor_from_observed g x reach
    exact (Sum.inl.inj same).symm ▸ ancestral
  · exact ancestor_observed_of g

/-- A DAG edge has exactly one tail. The booleans describe the actual
edge marks, including when the traversal goes against its direction. -/
inductive DagMark {W : Type} (edge : Rel W) : W → Bool → W → Bool → Prop
  | forward : edge x y → DagMark edge x false y true
  | backward : edge y x → DagMark edge x true y false

/-- A simple path with marks and a local condition on every interior vertex. -/
inductive MarkedPath {W : Type} (edge : Rel W) (allowed : W → Bool → Bool → Prop) :
    W → Bool → W → Bool → List W → Prop
  | single : x ≠ y → DagMark edge x a y b → MarkedPath edge allowed x a y b []
  | prepend : x ≠ y → x ≠ z → x ∉ internal →
      DagMark edge x a y incoming → allowed y incoming outgoing →
      MarkedPath edge allowed y outgoing z b internal →
      MarkedPath edge allowed x a z b (y :: internal)

theorem MarkedPath.mono {W : Type} {edge : Rel W} {allowed other : W → Bool → Bool → Prop}
    {x y : W} {a b : Bool} {internal : List W}
    (path : MarkedPath edge allowed x a y b internal)
    (preserves : ∀ v incoming outgoing, allowed v incoming outgoing → other v incoming outgoing) :
    MarkedPath edge other x a y b internal := by
  induction path with
  | single distinct step => exact .single distinct step
  | prepend firstDistinct lastDistinct fresh step admissible _ ih =>
    exact .prepend firstDistinct lastDistinct fresh step (preserves _ _ _ admissible) ih

def LiftedAllowed {g : Diagram V} (ok : V → Prop) (vertex : Vertex g)
    (incoming outgoing : Bool) : Prop :=
  match vertex with
  | .inl x => incoming = true ∧ outgoing = true ∧ ok x
  | .inr _ => incoming = false ∧ outgoing = false

private def Tracks {g : Diagram V} (first last : V) (old : List V) (new : List (Vertex g)) : Prop :=
  (∀ v, observed v ∈ new ↔ v ∈ old) ∧
  (∀ h, latent h ∈ new → ∀ v, h.val v → v = first ∨ v = last ∨ v ∈ old)

private theorem Tracks.prepend_observed {g : Diagram V} {x y z : V}
    {old : List V} {new : List (Vertex g)} (suffix : Tracks y z old new) :
    Tracks x z (y :: old) (observed y :: new) := by
  constructor
  · intro v
    simp only [List.mem_cons, Sum.inl.injEq, suffix.1]
  · intro h mem v child
    have later : latent h ∈ new := (List.mem_cons.mp mem).resolve_left (by simp)
    rcases suffix.2 h later v child with first | last | middle
    · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inl first)))
    · exact Or.inr (Or.inl last)
    · exact Or.inr (Or.inr (List.mem_cons_of_mem _ middle))

private theorem Tracks.prepend_hidden {g : Diagram V} {x y z : V}
    {old : List V} {new : List (Vertex g)} (suffix : Tracks x z (y :: old) new)
    (distinct : x ≠ y) (pair : Spouses g x y) :
    Tracks x z (y :: old) (latent (hiddenPair g x y distinct pair) :: new) := by
  constructor
  · intro v
    simp [suffix.1]
  · intro h mem v child
    rcases List.mem_cons.mp mem with same | later
    · have hSame : h = hiddenPair g x y distinct pair := Sum.inr.inj same
      subst h
      rcases child with isFirst | isSecond
      · exact Or.inl isFirst
      · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inl isSecond)))
    · exact suffix.2 h later v child

private theorem Tracks.fresh_parent {g : Diagram V} {x y z : V}
    {old : List V} {new : List (Vertex g)} (suffix : Tracks y z old new)
    (firstDistinct : x ≠ y) (lastDistinct : x ≠ z) (fresh : x ∉ old)
    (pair : Spouses g x y) : latent (hiddenPair g x y firstDistinct pair) ∉ new := by
  intro mem
  rcases suffix.2 _ mem x (Or.inl rfl) with first | last | middle
  · exact firstDistinct first
  · exact lastDistinct last
  · exact fresh middle

/-- The tracking assertion prevents reusing a hidden parent already on the
suffix. In particular this constructs paths, not merely walks. -/
private theorem expand_tracked {g : Diagram V} {ok : V → Prop} {first last : V}
    {a b : Bool} {internal : List V} (path : ColliderPath g ok first a last b internal) :
    ∃ expanded, MarkedPath (canonicalEdge g) (LiftedAllowed ok) (observed first) a
        (observed last) b expanded ∧ Tracks first last internal expanded := by
  induction path with
  | @single x y a b distinct edge =>
    have obsDistinct : (observed x : Vertex g) ≠ observed y := fun equal => distinct (Sum.inl.inj equal)
    rcases edge with ⟨rfl, rfl, forward⟩ | ⟨rfl, rfl, backward⟩ | ⟨rfl, rfl, pair⟩
    · exact ⟨[], .single obsDistinct (.forward forward), by constructor <;> simp⟩
    · exact ⟨[], .single obsDistinct (.backward backward), by constructor <;> simp⟩
    · let h := hiddenPair g x y distinct pair
      have start : DagMark (canonicalEdge g) (observed x) true (latent h) false :=
        .backward (Or.inl rfl)
      have stop : DagMark (canonicalEdge g) (latent h) false (observed y) true :=
        .forward (Or.inr rfl)
      refine ⟨[latent h], .prepend (by simp) obsDistinct (by simp) start ⟨rfl, rfl⟩
        (.single (by simp) stop), ?_⟩
      constructor
      · intro v
        simp
      · intro node mem v child
        have equal : node = h := Sum.inr.inj (List.mem_singleton.mp mem)
        subst node
        exact child.elim Or.inl (fun same => Or.inr (Or.inl same))
  | @prepend x y z internal a b firstDistinct lastDistinct fresh edge meets _ ih =>
    obtain ⟨expanded, suffixPath, tracks⟩ := ih
    have obsDistinct : (observed x : Vertex g) ≠ observed z := fun equal =>
      lastDistinct (Sum.inl.inj equal)
    have obsFresh : (observed x : Vertex g) ∉ expanded := fun mem => fresh ((tracks.1 x).mp mem)
    rcases edge with ⟨rfl, _, forward⟩ | ⟨_, impossible, _⟩ | ⟨rfl, _, pair⟩
    · exact ⟨observed y :: expanded, .prepend
        (fun equal => firstDistinct (Sum.inl.inj equal)) obsDistinct obsFresh (.forward forward)
        ⟨rfl, rfl, meets⟩ suffixPath, tracks.prepend_observed⟩
    · cases impossible
    · let h := hiddenPair g x y firstDistinct pair
      have hiddenFresh : latent h ∉ expanded :=
        tracks.fresh_parent firstDistinct lastDistinct fresh pair
      have observedHidden : (observed x : Vertex g) ∉ observed y :: expanded := by
        intro mem
        exact (List.mem_cons.mp mem).elim
          (fun equal => firstDistinct (Sum.inl.inj equal)) obsFresh
      have pathFromHidden : MarkedPath (canonicalEdge g) (LiftedAllowed ok)
          (latent h) false (observed z) b (observed y :: expanded) :=
        .prepend (by simp) (by simp) hiddenFresh (.forward (Or.inr rfl)) ⟨rfl, rfl, meets⟩ suffixPath
      exact ⟨latent h :: observed y :: expanded, .prepend (by simp) obsDistinct observedHidden
        (.backward (Or.inl rfl)) ⟨rfl, rfl⟩ pathFromHidden,
        tracks.prepend_observed.prepend_hidden firstDistinct pair⟩

def IsHidden {g : Diagram V} : Vertex g → Prop
  | .inl _ => False
  | .inr _ => True

/-- Standard no-selection inducing-path condition: every noncollider is
latent and every collider is an ancestor of an endpoint. -/
def InducingAt (g : Diagram V) (source target vertex : Vertex g)
    (incoming outgoing : Bool) : Prop :=
  (incoming = true ∧ outgoing = true →
    Ancestor (canonicalEdge g) vertex source ∨ Ancestor (canonicalEdge g) vertex target) ∧
  (¬ (incoming = true ∧ outgoing = true) → IsHidden vertex)

def DagProjectedAdj (g : Diagram V) (s t : V) : Prop :=
  ∃ a b internal,
    MarkedPath (canonicalEdge g) (InducingAt g (observed s) (observed t))
      (observed s) a (observed t) b internal

theorem expanded_inducingPath {g : Diagram V} {s t : V} {a b : Bool} {internal : List V}
    (path : ColliderPath g (fun v => Ancestor g.directed v s ∨ Ancestor g.directed v t)
      s a t b internal) :
    ∃ expanded, MarkedPath (canonicalEdge g) (InducingAt g (observed s) (observed t))
      (observed s) a (observed t) b expanded ∧ Tracks s t internal expanded := by
  obtain ⟨expanded, lifted, tracks⟩ := expand_tracked path
  refine ⟨expanded, lifted.mono ?_, tracks⟩
  intro vertex incoming outgoing allowed
  cases vertex with
  | inl v =>
    obtain ⟨rfl, rfl, ancestry⟩ := allowed
    exact ⟨fun _ => ancestry.imp (ancestor_observed_of g) (ancestor_observed_of g),
      fun impossible => impossible ⟨rfl, rfl⟩⟩
  | inr x =>
    obtain ⟨rfl, rfl⟩ := allowed
    constructor
    · intro collider
      cases collider.1
    · intro _
      trivial

/-- One direction of the latent-projection adapter. -/
theorem dagProjectedAdj_of_projectedAdj {g : Diagram V} {s t : V} (adjacent : projectedAdj g s t) :
    DagProjectedAdj g s t := by
  obtain ⟨a, b, internal, path⟩ := adjacent
  obtain ⟨expanded, induced, _⟩ := expanded_inducingPath path
  exact ⟨a, b, expanded, induced⟩

private theorem spouses_of_hidden (g : Diagram V) (h : Hidden g) {x y : V}
    (distinct : x ≠ y) (first : h.val x) (second : h.val y) : Spouses g x y := by
  obtain ⟨children, a, b, _, provided, shape⟩ := h
  change children x at first
  change children y at second
  rw [shape] at first second
  rcases first with first | first <;> rcases second with second | second
  · exact (distinct (first.trans second.symm)).elim
  · exact first.symm ▸ second.symm ▸ provided
  · exact first.symm ▸ second.symm ▸ (provided.elim Or.inr Or.inl)
  · exact (distinct (first.trans second.symm)).elim

private theorem marked_observed {g : Diagram V} {x y : V} {a b : Bool}
    (mark : DagMark (canonicalEdge g) (observed x) a (observed y) b) :
    markedEdge g x a y b := by
  cases mark with
  | forward directed => exact .inl ⟨rfl, rfl, directed⟩
  | backward directed => exact .inr (.inl ⟨rfl, rfl, directed⟩)

private theorem observed_to_hidden {g : Diagram V} {x : V} {h : Hidden g} {a b : Bool}
    (mark : DagMark (canonicalEdge g) (observed x) a (latent h) b) :
    a = true ∧ b = false ∧ h.val x := by
  cases mark with
  | forward impossible => exact impossible.elim
  | backward child => exact ⟨rfl, rfl, child⟩

private theorem hidden_to_observed {g : Diagram V} {x : V} {h : Hidden g} {a b : Bool}
    (mark : DagMark (canonicalEdge g) (latent h) a (observed x) b) :
    a = false ∧ b = true ∧ h.val x := by
  cases mark with
  | forward child => exact ⟨rfl, rfl, child⟩
  | backward impossible => exact impossible.elim

private theorem hidden_to_hidden {g : Diagram V} {h j : Hidden g} {a b : Bool}
    (mark : DagMark (canonicalEdge g) (latent h) a (latent j) b) : False := by
  cases mark <;> assumption

private theorem observed_inducingAt (g : Diagram V) (s t x : V) {a b : Bool}
    (allowed : InducingAt g (observed s) (observed t) (observed x) a b) :
    a = true ∧ b = true ∧ (Ancestor g.directed x s ∨ Ancestor g.directed x t) := by
  have collider : a = true ∧ b = true := Classical.byContradiction allowed.2
  exact ⟨collider.1, collider.2, (allowed.1 collider).imp (observed_ancestor_iff g x s).mp
    (observed_ancestor_iff g x t).mp⟩

/-- Project a path list onto its observed vertices, preserving order. -/
def observedInterior {g : Diagram V} (internal : List (Vertex g)) : List V :=
  internal.filterMap (fun
    | .inl x => some x
    | .inr _ => none)

private theorem observed_mem_interior {g : Diagram V} (internal : List (Vertex g)) (x : V) :
    x ∈ observedInterior internal ↔ observed x ∈ internal := by
  constructor
  · intro mem
    obtain ⟨vertex, occurs, image⟩ := List.mem_filterMap.mp mem
    cases vertex with
    | inl y =>
      change some y = some x at image
      cases image
      exact occurs
    | inr h => cases image
  · intro mem
    exact List.mem_filterMap.mpr ⟨observed x, mem, rfl⟩

private def LatentStart {g : Diagram V} (ok : V → Prop) (h : Hidden g) (a : Bool)
    (target : V) (b : Bool) (internal : List (Vertex g)) : Prop :=
  a = false ∧ ∃ y, h.val y ∧
    ((internal = [] ∧ y = target ∧ b = true) ∨
      ∃ rest, internal = observed y :: rest ∧ ok y ∧
        ColliderPath g ok y true target b (observedInterior rest))

private theorem compress_aux {g : Diagram V} (s t : V)
    {first last : Vertex g} {a b : Bool} {internal : List (Vertex g)}
    (path : MarkedPath (canonicalEdge g) (InducingAt g (observed s) (observed t))
      first a last b internal) :
    ∀ target, last = observed target →
      let ok := fun v => Ancestor g.directed v s ∨ Ancestor g.directed v t
      match first with
      | .inl x => ColliderPath g ok x a target b (observedInterior internal)
      | .inr h => LatentStart ok h a target b internal := by
  induction path with
  | @single x y a b distinct edge =>
    intro target same
    subst y
    cases x with
    | inl x =>
      exact .single (fun equal => distinct (congrArg observed equal)) (marked_observed edge)
    | inr h =>
      obtain ⟨rfl, rfl, child⟩ := hidden_to_observed edge
      exact ⟨rfl, target, child, .inl ⟨rfl, rfl, rfl⟩⟩
  | @prepend x y z internal a incoming outgoing b firstDistinct lastDistinct fresh edge allowed _ ih =>
    intro target same
    subst z
    specialize ih target rfl
    cases x with
    | inl x =>
      have finishDistinct : x ≠ target := fun equal => lastDistinct (congrArg observed equal)
      cases y with
      | inl y =>
        obtain ⟨rfl, rfl, ancestry⟩ := observed_inducingAt g s t y allowed
        exact .prepend (fun equal => firstDistinct (congrArg observed equal)) finishDistinct
          (fun mem => fresh ((observed_mem_interior _ _).mp mem))
          (marked_observed edge) ancestry ih
      | inr h =>
        obtain ⟨rfl, rfl, firstChild⟩ := observed_to_hidden edge
        obtain ⟨_, next, nextChild, last | hasSuffix⟩ := ih
        · obtain ⟨rfl, rfl, rfl⟩ := last
          exact .single finishDistinct (.inr (.inr ⟨rfl, rfl,
            spouses_of_hidden g h finishDistinct firstChild nextChild⟩))
        · obtain ⟨rest, rfl, ancestry, remainder⟩ := hasSuffix
          have nextDistinct : x ≠ next := fun equal =>
            fresh (List.mem_cons.mpr (.inl (congrArg observed equal)))
          have unused : x ∉ observedInterior rest := fun mem =>
            fresh (List.mem_cons_of_mem _ ((observed_mem_interior _ _).mp mem))
          exact .prepend nextDistinct finishDistinct unused (.inr (.inr ⟨rfl, rfl,
            spouses_of_hidden g h nextDistinct firstChild nextChild⟩)) ancestry remainder
    | inr h =>
      cases y with
      | inr j => exact (hidden_to_hidden edge).elim
      | inl y =>
        obtain ⟨rfl, rfl, child⟩ := hidden_to_observed edge
        obtain ⟨_, rfl, ancestry⟩ := observed_inducingAt g s t y allowed
        exact ⟨rfl, y, child, .inr ⟨internal, rfl, ancestry, ih⟩⟩

/-- Erasing the hidden roots of a DAG inducing path recovers a likewise
simple ADMG collider path with exactly the same endpoint marks. -/
theorem compressed_inducingPath {g : Diagram V} {s t : V} {a b : Bool}
    {internal : List (Vertex g)}
    (path : MarkedPath (canonicalEdge g) (InducingAt g (observed s) (observed t))
      (observed s) a (observed t) b internal) :
    ColliderPath g (fun v => Ancestor g.directed v s ∨ Ancestor g.directed v t)
      s a t b (observedInterior internal) :=
  compress_aux s t path t rfl

theorem dagProjectedAdj_iff (g : Diagram V) (s t : V) :
    DagProjectedAdj g s t ↔ projectedAdj g s t := by
  constructor
  · rintro ⟨a, b, _, path⟩
    exact ⟨a, b, _, compressed_inducingPath path⟩
  · exact dagProjectedAdj_of_projectedAdj

def DagProjectedDirected (g : Diagram V) (s t : V) : Prop :=
  DagProjectedAdj g s t ∧ Ancestor (canonicalEdge g) (observed s) (observed t)

def DagProjectedBidirected (g : Diagram V) (s t : V) : Prop :=
  DagProjectedAdj g s t ∧ ¬ Ancestor (canonicalEdge g) (observed s) (observed t) ∧
    ¬ Ancestor (canonicalEdge g) (observed t) (observed s)

theorem dagProjectedDirected_iff (g : Diagram V) (s t : V) :
    DagProjectedDirected g s t ↔ projectedDirected g s t :=
  and_congr (dagProjectedAdj_iff g s t) (observed_ancestor_iff g s t)

theorem dagProjectedBidirected_iff (g : Diagram V) (s t : V) :
    DagProjectedBidirected g s t ↔ projectedBidirected g s t :=
  and_congr (dagProjectedAdj_iff g s t)
    (and_congr (not_congr (observed_ancestor_iff g s t))
      (not_congr (observed_ancestor_iff g t s)))

/-- The DAG inducing-path version of compatibility monotonicity under
bow additions. The base projection is fixed when the larger one is fixed. -/
theorem dagBowDownward {g : Diagram V} {small large : Rel V} (contained : Subrel small large)
    (upper : ∀ s t, DagProjectedAdj (addBows g large) s t ↔ DagProjectedAdj g s t) :
    (∀ s t, DagProjectedDirected (addBows g small) s t ↔ DagProjectedDirected g s t) ∧
    (∀ s t, DagProjectedBidirected (addBows g small) s t ↔ DagProjectedBidirected g s t) := by
  obtain ⟨directed, bidirected⟩ := bowDownward g contained (fun s t =>
    (dagProjectedAdj_iff (addBows g large) s t).symm.trans
      ((upper s t).trans (dagProjectedAdj_iff g s t)))
  exact ⟨fun s t => (dagProjectedDirected_iff (addBows g small) s t).trans
      ((directed s t).trans (dagProjectedDirected_iff g s t).symm),
    fun s t => (dagProjectedBidirected_iff (addBows g small) s t).trans
      ((bidirected s t).trans (dagProjectedBidirected_iff g s t).symm)⟩

def GraphAdj (g : Diagram V) (s t : V) : Prop :=
  g.directed s t ∨ g.directed t s ∨ Spouses g s t

/-- The no-selection MAG conditions needed to identify its canonical
projection with its original marked edges. Maximality excludes an inducing
path between nonadjacent vertices. -/
structure BaseMAG (g : Diagram V) : Prop where
  acyclic : ∀ s t, g.directed s t → ¬ Ancestor g.directed t s
  ancestral : ∀ s t, Spouses g s t → ¬ Ancestor g.directed s t ∧ ¬ Ancestor g.directed t s
  maximal : ∀ s t, projectedAdj g s t → GraphAdj g s t

theorem base_dag_adj_iff {g : Diagram V} (mag : BaseMAG g) (s t : V) :
    DagProjectedAdj g s t ↔ GraphAdj g s t := by
  rw [dagProjectedAdj_iff]
  constructor
  · exact mag.maximal s t
  · rintro (directed | reversed | spouses)
    · have distinct : s ≠ t := by
        intro equal
        subst t
        exact mag.acyclic s s directed (.refl s)
      exact ⟨false, true, [], .single distinct (.inl ⟨rfl, rfl, directed⟩)⟩
    · have distinct : s ≠ t := by
        intro equal
        subst t
        exact mag.acyclic s s reversed (.refl s)
      exact ⟨true, false, [], .single distinct (.inr (.inl ⟨rfl, rfl, reversed⟩))⟩
    · have distinct : s ≠ t := by
        intro equal
        subst t
        exact (mag.ancestral s s spouses).1 (.refl s)
      exact ⟨true, true, [], .single distinct (.inr (.inr ⟨rfl, rfl, spouses⟩))⟩

theorem base_dag_directed_iff {g : Diagram V} (mag : BaseMAG g) (s t : V) :
    DagProjectedDirected g s t ↔ g.directed s t := by
  unfold DagProjectedDirected
  rw [base_dag_adj_iff mag, observed_ancestor_iff]
  constructor
  · rintro ⟨(directed | reversed | spouses), ancestor⟩
    · exact directed
    · exact (mag.acyclic t s reversed ancestor).elim
    · exact ((mag.ancestral s t spouses).1 ancestor).elim
  · intro directed
    exact ⟨.inl directed, .tail (.refl s) directed⟩

theorem base_dag_bidirected_iff {g : Diagram V} (mag : BaseMAG g) (s t : V) :
    DagProjectedBidirected g s t ↔ Spouses g s t := by
  unfold DagProjectedBidirected
  rw [base_dag_adj_iff mag, observed_ancestor_iff, observed_ancestor_iff]
  constructor
  · rintro ⟨(directed | reversed | spouses), noForward, noBackward⟩
    · exact (noForward (.tail (.refl s) directed)).elim
    · exact (noBackward (.tail (.refl t) reversed)).elim
    · exact spouses
  · intro spouses
    exact ⟨.inr (.inr spouses), mag.ancestral s t spouses⟩

/-- With the base MAG fixed, equality of the larger projected skeleton
suffices for equality of all projected marks after removing optional bows. -/
theorem dagBowDownward_to_base {g : Diagram V} (mag : BaseMAG g)
    {small large : Rel V} (contained : Subrel small large)
    (upper : ∀ s t, DagProjectedAdj (addBows g large) s t ↔ GraphAdj g s t) :
    (∀ s t, DagProjectedDirected (addBows g small) s t ↔ g.directed s t) ∧
    (∀ s t, DagProjectedBidirected (addBows g small) s t ↔ Spouses g s t) := by
  obtain ⟨directed, bidirected⟩ := dagBowDownward contained
    (fun s t => (upper s t).trans (base_dag_adj_iff mag s t).symm)
  exact ⟨fun s t => (directed s t).trans (base_dag_directed_iff mag s t),
    fun s t => (bidirected s t).trans (base_dag_bidirected_iff mag s t)⟩

#print axioms hiddenPair_swap
#print axioms canonical_acyclic
#print axioms observed_ancestor_iff
#print axioms expanded_inducingPath
#print axioms compressed_inducingPath
#print axioms dagProjectedAdj_iff
#print axioms dagBowDownward
#print axioms dagBowDownward_to_base

end CtfLean.LatentProjection
