module
public import OpenCausalScience.Graph.SigmaSeparation

/-! On a mixed graph with singleton directed strongly connected components,
the σ-open and ordinary open-walk criteria agree for disjoint unconditioned
query endpoints. This supplies the acyclic equality in Mooij–Claassen,
Proposition 2. -/

namespace OpenCausalScience.MixedGraph

@[expose] public section

variable {n : Nat}

private theorem sigma_turn_iff (G : MixedGraph n) (conditioning : Fin n → Bool)
    (singletons : ∀ u v, G.sameSCC u v → u = v)
    (s : SigmaArrival n) (next : Arrival n) (outgoing : Bool)
    (arrives : ∃ mark, G.edge s.1 mark s.2.1 s.2.2 = true)
    (leaves : G.edge s.2.1 outgoing next.1 next.2 = true) :
    G.sigmaOpenTurn conditioning s next.1 outgoing ↔ G.openTurn conditioning s.2 outgoing := by
  have prev : ¬ G.sameSCC s.2.1 s.1 := by
    rintro same
    obtain ⟨mark, edge⟩ := arrives
    rw [singletons _ _ same, G.loop_free] at edge
    contradiction
  have following : ¬ G.sameSCC s.2.1 next.1 := by
    rintro same
    rw [singletons _ _ same, G.loop_free] at leaves
    contradiction
  obtain ⟨previous, current, incoming⟩ := s
  cases incoming <;> cases outgoing <;>
    simp_all [sigmaOpenTurn, openTurn]

private theorem project_sigma_reach (G : MixedGraph n) (conditioning : Fin n → Bool)
    (singletons : ∀ u v, G.sameSCC u v → u = v) {first last : SigmaArrival n}
    (arrives : ∃ mark, G.edge first.1 mark first.2.1 first.2.2 = true)
    (reached : Reach (G.SigmaStep conditioning) first last) :
    (∃ mark, G.edge last.1 mark last.2.1 last.2.2 = true) ∧
      Reach (G.Step conditioning) first.2 last.2 := by
  induction reached with
  | refl => exact ⟨arrives, .refl _⟩
  | @extend middle next _ step ih =>
    obtain ⟨previous, outgoing, edge, turn⟩ := step
    exact ⟨⟨outgoing, previous.symm ▸ edge⟩,
      .extend ih.2 ⟨outgoing, edge,
        (sigma_turn_iff G conditioning singletons middle next.2 outgoing ih.1 edge).mp turn⟩⟩

private theorem lift_ordinary_reach (G : MixedGraph n) (conditioning : Fin n → Bool)
    (singletons : ∀ u v, G.sameSCC u v → u = v)
    {previous : Fin n} {first last : Arrival n}
    (arrives : ∃ mark, G.edge previous mark first.1 first.2 = true)
    (reached : Reach (G.Step conditioning) first last) :
    ∃ prev, (∃ mark, G.edge prev mark last.1 last.2 = true) ∧
      Reach (G.SigmaStep conditioning) (previous, first) (prev, last) := by
  induction reached with
  | refl => exact ⟨previous, arrives, .refl _⟩
  | @extend middle next _ step ih =>
    obtain ⟨prev, before, walk⟩ := ih
    obtain ⟨outgoing, edge, turn⟩ := step
    exact ⟨middle.1, ⟨outgoing, edge⟩, .extend walk
      ⟨rfl, outgoing, edge,
        (sigma_turn_iff G conditioning singletons (prev, middle) next outgoing before edge).mpr turn⟩⟩

theorem sigma_walk_connected_iff_of_singleton_scc (G : MixedGraph n)
    (left right conditioning : Fin n → Bool)
    (singletons : ∀ u v, G.sameSCC u v → u = v)
    (disjoint : ∀ v, left v = true → right v = false)
    (endpoints : ∀ v, left v = true ∨ right v = true → conditioning v = false) :
    G.SigmaWalkConnected left right conditioning ↔ G.WalkConnected left right conditioning := by
  constructor
  · rintro (⟨v, hl, hr, _⟩ | ⟨first, last, ⟨hl, arrives⟩, walk, _, hr, _⟩)
    · rw [disjoint v hl] at hr
      contradiction
    · obtain ⟨mark, edge⟩ := arrives
      exact ⟨first.2, last.2, ⟨first.1, mark, hl, edge⟩,
        (project_sigma_reach G conditioning singletons ⟨mark, edge⟩ walk).2, hr⟩
  · rintro ⟨first, last, ⟨source, mark, hl, edge⟩, walk, hr⟩
    obtain ⟨prev, _, reached⟩ := lift_ordinary_reach G conditioning singletons ⟨mark, edge⟩ walk
    exact .inr ⟨(source, first), (prev, last), ⟨hl, mark, edge⟩, reached,
      endpoints source (.inl hl), hr, endpoints last.1 (.inr hr)⟩

theorem sigma_separated_eq_of_singleton_scc (G : MixedGraph n)
    (left right conditioning : Fin n → Bool)
    (singletons : ∀ u v, G.sameSCC u v → u = v)
    (disjoint : ∀ v, left v = true → right v = false)
    (endpoints : ∀ v, left v = true ∨ right v = true → conditioning v = false) :
    G.sigmaSeparated left right conditioning = G.mSeparated left right conditioning := by
  apply Bool.eq_iff_iff.mpr
  rw [G.sigma_separated_iff_no_walk, G.m_separated_iff_no_walk,
    G.sigma_walk_connected_iff_of_singleton_scc left right conditioning singletons disjoint endpoints]

end
end OpenCausalScience.MixedGraph
