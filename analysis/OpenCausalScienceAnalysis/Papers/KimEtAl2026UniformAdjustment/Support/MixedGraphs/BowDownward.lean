import Std

namespace CtfLean.BowDownward

abbrev Rel (V : Type) := V → V → Prop
def Subrel {V : Type} (a b : Rel V) : Prop := ∀ ⦃x y⦄, a x y → b x y

structure Diagram (V : Type) where
  directed : Rel V
  bidirected : Rel V

inductive Ancestor {V : Type} (r : Rel V) : V → V → Prop
  | refl (x : V) : Ancestor r x x
  | tail : Ancestor r x y → r y z → Ancestor r x z

/-- 'true' is an arrowhead at the specified endpoint. For a bidirected edge
    store both orders, or let this predicate symmetrize candidate incidences. -/
def markedEdge {V : Type} (g : Diagram V) (x : V) (a : Bool) (y : V) (b : Bool) : Prop :=
  (a = false ∧ b = true ∧ g.directed x y) ∨
  (a = true ∧ b = false ∧ g.directed y x) ∨
  (a = true ∧ b = true ∧ (g.bidirected x y ∨ g.bidirected y x))

/-- The list consists of the internal vertices and all vertices are distinct.
    Each internal vertex is a collider satisfying the given ancestry condition. -/
inductive ColliderPath {V : Type} (g : Diagram V) (ok : V → Prop) :
    V → Bool → V → Bool → List V → Prop
  | single : x ≠ y → markedEdge g x a y b → ColliderPath g ok x a y b []
  | prepend : x ≠ y → x ≠ z → x ∉ internal →
      markedEdge g x a y true → ok y → ColliderPath g ok y true z b internal →
      ColliderPath g ok x a z b (y :: internal)

theorem ColliderPath.mono {V : Type} {g h : Diagram V} {ok : V → Prop}
    (hd : Subrel g.directed h.directed) (hb : Subrel g.bidirected h.bidirected)
    {x y : V} {a b : Bool} {internal : List V}
    (hp : ColliderPath g ok x a y b internal) : ColliderPath h ok x a y b internal := by
  have liftEdge {s t : V} {c d : Bool}
      (he : markedEdge g s c t d) : markedEdge h s c t d := by
    rcases he with ⟨hc, hd', he⟩ | ⟨hc, hd', he⟩ | ⟨hc, hd', he | he⟩
    · exact Or.inl ⟨hc, hd', hd he⟩
    · exact Or.inr (Or.inl ⟨hc, hd', hd he⟩)
    · exact Or.inr (Or.inr ⟨hc, hd', Or.inl (hb he)⟩)
    · exact Or.inr (Or.inr ⟨hc, hd', Or.inr (hb he)⟩)
  induction hp with
  | single hne he => exact .single hne (liftEdge he)
  | prepend hxy hxz hxint he hok _ ih =>
    exact .prepend hxy hxz hxint (liftEdge he) hok ih

def projectedAdj {V : Type} (g : Diagram V) (s t : V) : Prop :=
  ∃ a b internal,
    ColliderPath g (fun v => Ancestor g.directed v s ∨ Ancestor g.directed v t)
      s a t b internal

def addBows {V : Type} (g : Diagram V) (b : Rel V) : Diagram V :=
  ⟨g.directed, fun x y => g.bidirected x y ∨ b x y⟩

theorem projectedAdj_mono_bows {V : Type} (g : Diagram V) {b₁ b₂ : Rel V}
    (hb : Subrel b₁ b₂) : Subrel (projectedAdj (addBows g b₁)) (projectedAdj (addBows g b₂)) := by
  intro s t h
  obtain ⟨a, b, internal, hp⟩ := h
  exact ⟨a, b, internal, hp.mono (by intro _ _ he; exact he)
    (by intro _ _ he; exact he.elim Or.inl (fun he => Or.inr (hb he)))⟩

/-- Recover endpoint marks of a no-selection maximal projection from ancestry. -/
def projectedDirected {V : Type} (g : Diagram V) (s t : V) : Prop :=
  projectedAdj g s t ∧ Ancestor g.directed s t

def projectedBidirected {V : Type} (g : Diagram V) (s t : V) : Prop :=
  projectedAdj g s t ∧ ¬ Ancestor g.directed s t ∧ ¬ Ancestor g.directed t s

/-- In the interval of bow additions, compatibility is downward closed.
    For a base MAG, its projected relations are its own relations. -/
theorem bowDownward {V : Type} (g : Diagram V) {b₁ b₂ : Rel V} (hb : Subrel b₁ b₂)
    (upper : ∀ s t, projectedAdj (addBows g b₂) s t ↔ projectedAdj g s t) :
    (∀ s t, projectedDirected (addBows g b₁) s t ↔ projectedDirected g s t) ∧
    (∀ s t, projectedBidirected (addBows g b₁) s t ↔ projectedBidirected g s t) := by
  have hadj (s t : V) : projectedAdj (addBows g b₁) s t ↔ projectedAdj g s t := by
    constructor
    · intro hp
      exact (upper s t).mp (projectedAdj_mono_bows g hb hp)
    · rintro ⟨a, b, internal, hp⟩
      exact ⟨a, b, internal, hp.mono (by intro _ _ he; exact he) (by intro _ _ he; exact Or.inl he)⟩
  exact ⟨fun s t => and_congr (hadj s t) Iff.rfl,
    fun s t => and_congr (hadj s t) Iff.rfl⟩

#print axioms ColliderPath.mono
#print axioms bowDownward

end CtfLean.BowDownward
