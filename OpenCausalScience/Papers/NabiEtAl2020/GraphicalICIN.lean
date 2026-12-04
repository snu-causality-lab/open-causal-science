module
public import OpenCausalScience.Graph.MixedSeparation
public import OpenCausalScience.Papers.NabiEtAl2020.ColludingPaths
public import OpenCausalScience.Papers.NabiEtAl2020.ICIN

/-! When all other nondeterministic vertices are conditioned on,
an active path to the corresponding response indicator has only
colliders as interior vertices. Deterministic proxy vertices can be
isolated in the supplied graph. -/

namespace OpenCausalScience.Papers.NabiEtAl2020.GraphicalICIN

open MixedGraph
open ColludingPaths

@[expose] public section

variable {n : Nat}

def otherEndpoints (x r : Fin n) (v : Fin n) : Bool := (v != x) && (v != r)

private theorem last_mem {G : MixedGraph n} {cond : Fin n → Bool}
    {start last : Arrival n} {visited : List (Fin n)} (walk : G.ActiveWalk cond start visited last) :
    last.1 ∈ start.1 :: visited := by
  induction walk with
  | nil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem conditioned_turn_has_heads {G : MixedGraph n} {cond : Fin n → Bool}
    {state : Arrival n} {outgoing : Bool} (observed : cond state.1 = true)
    (turn : G.openTurn cond state outgoing) : state.2 = true ∧ outgoing = true := by
  cases h : state.2 <;> cases outgoing <;> simp_all [openTurn]

private theorem colliding_tail {G : MixedGraph n} {x r : Fin n} {allowed : Fin n → Prop}
    (visible : ∀ u a v b, G.edge u a v b = true → allowed u)
    {start last : Arrival n} {visited : List (Fin n)}
    (walk : G.ActiveWalk (otherEndpoints x r) start visited last)
    (lastIsIndicator : last.1 = r) (hasTurn : visited ≠ [])
    (outside : x ∉ start.1 :: visited) (unique : (start.1 :: visited).Nodup) :
    start.2 = true ∧ ColliderTail G allowed r start.1 visited := by
  induction walk with
  | nil => contradiction
  | @cons start next last rest move tail ih =>
    obtain ⟨outgoing, edge, turn⟩ := move
    have outsideSource : start.1 ≠ x :=
      fun equality => outside (equality ▸ List.mem_cons_self)
    have outsideIndicator : start.1 ≠ r := by
      intro equality
      have included := last_mem tail
      rw [lastIsIndicator, ← equality] at included
      exact (List.nodup_cons.mp unique).1 included
    have observed : otherEndpoints x r start.1 = true := by
      simp [otherEndpoints, outsideSource, outsideIndicator]
    obtain ⟨arrivalHead, departureHead⟩ := conditioned_turn_has_heads observed turn
    have isAllowed := visible _ _ _ _ edge
    rw [departureHead] at edge
    refine ⟨arrivalHead, ?_⟩
    by_cases more : rest = []
    · subst rest
      cases tail with
      | nil =>
        simpa only [lastIsIndicator] using
          (ColliderTail.finish isAllowed edge : ColliderTail G allowed next.1 start.1 [next.1])
    · obtain ⟨nextHead, further⟩ := ih lastIsIndicator more
        (fun mem => outside (List.mem_cons_of_mem _ mem)) (List.nodup_cons.mp unique).2
      rw [nextHead] at edge
      exact .next isAllowed edge further

/-- Absence of a colluding path implies the separation used by the
itemwise conditional independence statement. The graph supplied here
has its deterministic proxy edges removed. -/
theorem separated_of_no_colluding_path (G : MixedGraph n) (x r : Fin n) (distinct : x ≠ r)
    (allowed : Fin n → Prop) (visible : ∀ u a v b, G.edge u a v b = true → allowed u)
    (noPath : ∀ path, ¬ ColludingPath G allowed x r path) :
    G.mSeparated (· == x) (· == r) (otherEndpoints x r) = true := by
  apply (G.m_separated_iff_no_path _ _ _
    (fun v h => by simp [show v = x by exact beq_iff_eq.mp h, otherEndpoints])
    (fun v h => by simp [show v = x by exact beq_iff_eq.mp h, distinct])).mpr
  rintro ⟨source, mark, first, visited, last, hs, edge, walk, endMark, simple⟩
  have same : source = x := beq_iff_eq.mp hs
  subst source
  have final : last.1 = r := beq_iff_eq.mp endMark
  apply noPath (x :: first.1 :: visited)
  refine ⟨simple, ?_⟩
  by_cases hasTurn : visited = []
  · subst visited
    cases walk with
    | nil =>
      exact .inl ⟨by rw [final], mark, first.2, by simpa only [final] using edge⟩
  · obtain ⟨head, tail⟩ := colliding_tail visible walk final hasTurn
      (List.nodup_cons.mp simple).1 (List.nodup_cons.mp simple).2
    exact .inr ⟨first.1, visited, mark, rfl, by simpa only [head] using edge, tail⟩

/-- The global Markov implication for each substantive and response pair
converts the graph criterion to the ICIN odds identities. The graph and
the conditional masses must use the same substantive and response indices. -/
theorem no_colluding_implies_icin {I P : Type} {A : I → Type}
    (G : MixedGraph n) (substantive response : I → Fin n)
    (distinct : ∀ i, substantive i ≠ response i)
    (allowed : Fin n → Prop) (visible : ∀ u a v b, G.edge u a v b = true → allowed u)
    (noPath : ∀ i path, ¬ ColludingPath G allowed (substantive i) (response i) path)
    (p : ICIN.ResponseMasks I P) (mass : P → ((i : I) → A i) → Rat)
    (support : ∀ s x, mass s x ≠ 0)
    (pairSupport : ∀ s i x, p.missing s i = true → mass s x + mass (p.erase s i) x ≠ 0)
    (markov : ∀ i, G.mSeparated (· == substantive i) (· == response i)
        (otherEndpoints (substantive i) (response i)) = true →
      ∀ s, p.missing s i = true → ∀ x y, (∀ j, j ≠ i → x j = y j) →
        mass s x / (mass s x + mass (p.erase s i) x) =
          mass s y / (mass s y + mass (p.erase s i) y)) :
    ICIN.HasICIN p mass := by
  apply ICIN.hasICIN_of_conditionals p mass support pairSupport
  intro s i missing x y agree
  exact markov i (separated_of_no_colluding_path G _ _ (distinct i) allowed visible (noPath i))
    s missing x y agree

end
end OpenCausalScience.Papers.NabiEtAl2020.GraphicalICIN
