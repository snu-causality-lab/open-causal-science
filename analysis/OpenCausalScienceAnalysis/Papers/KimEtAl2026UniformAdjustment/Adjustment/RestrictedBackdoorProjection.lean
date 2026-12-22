import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.BowDownward

/-!
Graph layer of eq:restricted-projection. The same ordinary projection
witnesses are interpreted before and after restricting to the relevant
ancestor set and deleting causal first arrows. Bidirected edges use hidden
forks; the fork-cut at a common hidden vertex is immaterial to existence.
-/

namespace NPAdjustment.RestrictedBackdoorProjection

open CtfLean.BowDownward

variable {V : Type}

private theorem trans {e : Rel V} {x y z : V}
    (h : Ancestor e x y) (k : Ancestor e y z) : Ancestor e x z := by
  induction k with
  | refl => exact h
  | tail _ step ih => exact .tail ih step

private theorem once {e : Rel V} {x y : V} (h : e x y) : Ancestor e x y :=
  .tail (.refl x) h

private theorem rank_of_ancestor {e : Rel V} (rank : V → Nat)
    (ranked : ∀ {x y}, e x y → rank x < rank y) {x y : V} (h : Ancestor e x y) :
    rank x ≤ rank y := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ step ih => exact Nat.le_trans ih (Nat.le_of_lt (ranked step))

def CausalNode (e : Rel V) (a y w : V) : Prop :=
  w ≠ a ∧ Ancestor e a w ∧ Ancestor e w y

def Forbidden (e : Rel V) (a y v : V) : Prop :=
  v = a ∨ ∃ w, CausalNode e a y w ∧ Ancestor e w v

def Relevant (e : Rel V) (a y : V) (adjust : V → Prop) (v : V) : Prop :=
  Ancestor e v a ∨ Ancestor e v y ∨ ∃ z, adjust z ∧ Ancestor e v z

theorem relevant_ancestor_closed {e : Rel V} {a y x z : V} {adjust : V → Prop}
    (hx : Ancestor e x z) (hz : Relevant e a y adjust z) : Relevant e a y adjust x := by
  rcases hz with ha | hy | ⟨q, hq, hzq⟩
  · exact .inl (trans hx ha)
  · exact .inr (.inl (trans hx hy))
  · exact .inr (.inr ⟨q, hq, trans hx hzq⟩)

def Backdoor (e : Rel V) (a y : V) : Rel V :=
  fun x z => e x z ∧ ¬ (x = a ∧ Ancestor e z y)

def Induced (e : Rel V) (keep : V → Prop) : Rel V :=
  fun x y => keep x ∧ keep y ∧ e x y

/-- The initial vertex of a nonempty tail and every internal vertex
must be unobserved. The end is unrestricted. -/
inductive HiddenTail (e : Rel V) (observed : V → Prop) : V → V → Prop
  | here (x : V) : HiddenTail e observed x x
  | prepend {x w z : V} : ¬ observed x → e x w → HiddenTail e observed w z →
      HiddenTail e observed x z

def ProjDirected (e : Rel V) (observed : V → Prop) (x z : V) : Prop :=
  observed x ∧ observed z ∧ ∃ w, e x w ∧ HiddenTail e observed w z

def ProjBidirected (e : Rel V) (observed : V → Prop) (x z : V) : Prop :=
  observed x ∧ observed z ∧ x ≠ z ∧
    ∃ w, ¬ observed w ∧ HiddenTail e observed w x ∧ HiddenTail e observed w z

private theorem tail_ancestral {e : Rel V} {obs : V → Prop} {x z : V}
    (r : HiddenTail e obs x z) : Ancestor e x z := by
  induction r with
  | here => exact .refl _
  | prepend _ h _ ih => exact trans (once h) ih

private theorem tail_mono {e f : Rel V} {obs : V → Prop} {x z : V}
    (h : Subrel e f) (r : HiddenTail e obs x z) : HiddenTail f obs x z := by
  induction r with
  | here => exact .here _
  | prepend hn he _ ih => exact .prepend hn (h he) ih

private theorem retained_tail {e : Rel V} {obs adj : V → Prop} {a y x z : V}
    (ha : obs a) (hz : Relevant e a y adj z) (r : HiddenTail e obs x z) :
    HiddenTail (Induced (Backdoor e a y) (Relevant e a y adj)) obs x z := by
  induction r with
  | here => exact .here _
  | @prepend x w z hn he tail ih =>
    have hw := relevant_ancestor_closed (tail_ancestral tail) hz
    have hx := relevant_ancestor_closed (once he) hw
    exact .prepend hn ⟨hx, hw, he, fun hk => hn (hk.1.symm ▸ ha)⟩ (ih hz)

/-- The graph identity for arrows, on observed endpoints in the
relevant ancestor set. Every removed full-DAG first edge has a
causal-path continuation, even if its immediate head is hidden. -/
theorem restricted_directed {e : Rel V} {obs adj : V → Prop} {a y x z : V}
    (rank : V → Nat) (ranked : ∀ {u v}, e u v → rank u < rank v)
    (ha : obs a) (hx : Relevant e a y adj x) (hz : Relevant e a y adj z)
    (hvalid : ∀ w, adj w → ¬ Forbidden e a y w) :
    ProjDirected (Induced (Backdoor e a y) (Relevant e a y adj)) obs x z ↔
      ProjDirected e obs x z ∧ ¬ (x = a ∧ Ancestor e z y) := by
  constructor
  · rintro ⟨hox, hoz, w, hHead, hTail⟩
    have hTailFull : HiddenTail e obs w z :=
      tail_mono (fun {_ _} p => p.2.2.1) hTail
    refine ⟨⟨hox, hoz, w, hHead.2.2.1, hTailFull⟩, ?_⟩
    rintro ⟨hxa, hzy⟩
    exact hHead.2.2.2 ⟨hxa, trans (tail_ancestral hTailFull) hzy⟩
  · rintro ⟨⟨hox, hoz, w, hHead, hTail⟩, hProjected⟩
    have hw := relevant_ancestor_closed (tail_ancestral hTail) hz
    refine ⟨hox, hoz, w, ⟨hx, hw, hHead, ?_⟩, retained_tail ha hz hTail⟩
    rintro ⟨hxa, hwy⟩
    subst x
    have hRankW := ranked hHead
    have haw : w ≠ a := by
      intro heq
      exact (Nat.lt_irrefl _) (heq ▸ hRankW)
    have hWZ := tail_ancestral hTail
    rcases hz with hza | hzy | ⟨q, hq, hzq⟩
    · exact (Nat.not_lt_of_ge (rank_of_ancestor rank ranked hza))
        (Nat.lt_of_lt_of_le hRankW (rank_of_ancestor rank ranked hWZ))
    · exact hProjected ⟨rfl, hzy⟩
    · exact hvalid q hq (.inr ⟨w, ⟨haw, once hHead, hwy⟩, trans hWZ hzq⟩)

/-- No outgoing arrow of observed treatment occurs on either arm of a
hidden-only fork. Ancestral restriction retains the fork's vertices. -/
theorem restricted_bidirected {e : Rel V} {obs adj : V → Prop} {a y x z : V}
    (ha : obs a) (hx : Relevant e a y adj x) (hz : Relevant e a y adj z) :
    ProjBidirected (Induced (Backdoor e a y) (Relevant e a y adj)) obs x z ↔
      ProjBidirected e obs x z := by
  constructor
  · rintro ⟨hox, hoz, hne, w, hhidden, left, right⟩
    exact ⟨hox, hoz, hne, w, hhidden, tail_mono (fun {_ _} p => p.2.2.1) left,
      tail_mono (fun {_ _} p => p.2.2.1) right⟩
  · rintro ⟨hox, hoz, hne, w, hhidden, left, right⟩
    exact ⟨hox, hoz, hne, w, hhidden, retained_tail ha hx left,
      retained_tail ha hz right⟩

end NPAdjustment.RestrictedBackdoorProjection

#print axioms NPAdjustment.RestrictedBackdoorProjection.restricted_directed
#print axioms NPAdjustment.RestrictedBackdoorProjection.restricted_bidirected
