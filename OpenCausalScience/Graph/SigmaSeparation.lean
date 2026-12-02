module
public import OpenCausalScience.Graph.MixedSeparationExecutable

/-! # σ-separation in directed mixed graphs

A walk state records the previous vertex, the current vertex and the arrival
mark. At a conditioned noncollider, every tail at the current vertex must
point to a vertex in the same directed strongly connected component.

Source: Mooij and Claassen (2020), §2 and supplement, Definition 8.
-/

namespace OpenCausalScience.MixedGraph

@[expose] public section

variable {n : Nat}

def directedAncestor (G : MixedGraph n) (u v : Fin n) : Prop :=
  G.AncestorOf (· == v) u

def sameSCC (G : MixedGraph n) (u v : Fin n) : Prop :=
  G.directedAncestor u v ∧ G.directedAncestor v u

def directedAncestors (G : MixedGraph n) : Fin n → List (Fin n) :=
  fun v => G.ancestorVertices (· == v)

def sameSCCBool (ancestors : Fin n → List (Fin n)) (u v : Fin n) : Bool :=
  decide (u ∈ ancestors v) && decide (v ∈ ancestors u)

theorem sameSCCBool_iff (G : MixedGraph n) (u v : Fin n) :
    sameSCCBool G.directedAncestors u v = true ↔ G.sameSCC u v := by
  have ancestor (a b : Fin n) :
      decide (a ∈ G.directedAncestors b) = true ↔ G.directedAncestor a b :=
    ⟨fun h => (G.mem_ancestorVertices_iff _ a).mp (of_decide_eq_true h),
      fun h => decide_eq_true ((G.mem_ancestorVertices_iff _ a).mpr h)⟩
  simp only [sameSCCBool, Bool.and_eq_true, sameSCC, ancestor]

abbrev SigmaArrival (n : Nat) := Fin n × Fin n × Bool

def allSigmaArrivals (n : Nat) : List (SigmaArrival n) :=
  (List.finRange n).flatMap fun previous => (allArrivals n).map (previous, ·)

private theorem mem_allSigmaArrivals (s : SigmaArrival n) : s ∈ allSigmaArrivals n := by
  obtain ⟨previous, current, mark⟩ := s
  cases mark <;> simp [allSigmaArrivals, allArrivals, List.mem_map]

def SigmaSeed (G : MixedGraph n) (left : Fin n → Bool) (s : SigmaArrival n) : Prop :=
  left s.1 = true ∧ ∃ mark, G.edge s.1 mark s.2.1 s.2.2 = true

def sigmaSeeds (G : MixedGraph n) (left : Fin n → Bool) : List (SigmaArrival n) :=
  (allSigmaArrivals n).filter fun s =>
    left s.1 && (G.edge s.1 false s.2.1 s.2.2 || G.edge s.1 true s.2.1 s.2.2)

private theorem mem_sigmaSeeds_iff (G : MixedGraph n) (left : Fin n → Bool)
    (s : SigmaArrival n) : s ∈ G.sigmaSeeds left ↔ G.SigmaSeed left s := by
  simp only [sigmaSeeds, List.mem_filter, mem_allSigmaArrivals, true_and,
    Bool.and_eq_true, Bool.or_eq_true_iff, SigmaSeed]
  constructor
  · rintro ⟨source, edge | edge⟩
    · exact ⟨source, false, edge⟩
    · exact ⟨source, true, edge⟩
  · rintro ⟨source, mark, edge⟩
    cases mark
    · exact ⟨source, .inl edge⟩
    · exact ⟨source, .inr edge⟩

def sigmaOpenTurn (G : MixedGraph n) (conditioning : Fin n → Bool)
    (s : SigmaArrival n) (next : Fin n) (outgoing : Bool) : Prop :=
  if s.2.2 && outgoing then G.AncestorOf conditioning s.2.1
  else conditioning s.2.1 = false ∨
    (s.2.2 = true ∨ G.sameSCC s.2.1 s.1) ∧
    (outgoing = true ∨ G.sameSCC s.2.1 next)

def sigmaOpenTurnBool (ancestors : List (Fin n)) (sameComponent : Fin n → Fin n → Bool)
    (conditioning : Fin n → Bool) (s : SigmaArrival n) (next : Fin n) (outgoing : Bool) : Bool :=
  if s.2.2 && outgoing then decide (s.2.1 ∈ ancestors)
  else !conditioning s.2.1 ||
    ((s.2.2 || sameComponent s.2.1 s.1) && (outgoing || sameComponent s.2.1 next))

private theorem sigmaOpenTurnBool_iff (G : MixedGraph n) (conditioning : Fin n → Bool)
    (s : SigmaArrival n) (next : Fin n) (outgoing : Bool) :
    sigmaOpenTurnBool (G.ancestorVertices conditioning) (sameSCCBool G.directedAncestors)
        conditioning s next outgoing = true ↔ G.sigmaOpenTurn conditioning s next outgoing := by
  by_cases collider : (s.2.2 && outgoing) = true
  · simp [sigmaOpenTurnBool, sigmaOpenTurn, collider, mem_ancestorVertices_iff]
  · simp [sigmaOpenTurnBool, sigmaOpenTurn, collider, sameSCCBool_iff]

def SigmaStep (G : MixedGraph n) (conditioning : Fin n → Bool)
    (s t : SigmaArrival n) : Prop :=
  t.1 = s.2.1 ∧ ∃ outgoing, G.edge s.2.1 outgoing t.2.1 t.2.2 = true ∧
    G.sigmaOpenTurn conditioning s t.2.1 outgoing

def nextSigmaArrivals (G : MixedGraph n) (ancestors : List (Fin n))
    (sameComponent : Fin n → Fin n → Bool) (conditioning : Fin n → Bool)
    (s : SigmaArrival n) : List (SigmaArrival n) :=
  ((allArrivals n).filter fun t =>
    (G.edge s.2.1 false t.1 t.2 && sigmaOpenTurnBool ancestors sameComponent conditioning s t.1 false) ||
    (G.edge s.2.1 true t.1 t.2 && sigmaOpenTurnBool ancestors sameComponent conditioning s t.1 true)
  ).map (s.2.1, ·)

private theorem mem_nextSigmaArrivals_iff (G : MixedGraph n) (conditioning : Fin n → Bool)
    (s t : SigmaArrival n) :
    t ∈ G.nextSigmaArrivals (G.ancestorVertices conditioning) (sameSCCBool G.directedAncestors)
        conditioning s ↔ G.SigmaStep conditioning s t := by
  obtain ⟨previous, current, mark⟩ := t
  have arrival : (current, mark) ∈ allArrivals n := by
    cases mark <;> simp [allArrivals, List.mem_map]
  simp only [nextSigmaArrivals, List.mem_map, List.mem_filter, Prod.mk.injEq, SigmaStep,
    Bool.or_eq_true_iff, Bool.and_eq_true, sigmaOpenTurnBool_iff]
  constructor
  · rintro ⟨a, ⟨_, edge⟩, same, equal⟩
    subst previous a
    rcases edge with ⟨edge, turn⟩ | ⟨edge, turn⟩
    · exact ⟨rfl, false, edge, turn⟩
    · exact ⟨rfl, true, edge, turn⟩
  · rintro ⟨same, mark, edge, turn⟩
    cases mark
    · exact ⟨_, ⟨arrival, .inl ⟨edge, turn⟩⟩, same.symm, rfl⟩
    · exact ⟨_, ⟨arrival, .inr ⟨edge, turn⟩⟩, same.symm, rfl⟩

def SigmaWalkConnected (G : MixedGraph n) (left right conditioning : Fin n → Bool) : Prop :=
  (∃ v, left v = true ∧ right v = true ∧ conditioning v = false) ∨
  ∃ first last, G.SigmaSeed left first ∧ Reach (G.SigmaStep conditioning) first last ∧
    conditioning first.1 = false ∧ right last.2.1 = true ∧ conditioning last.2.1 = false

def sigmaSeparated (G : MixedGraph n) (left right conditioning : Fin n → Bool) : Bool :=
  let seeds := G.sigmaSeeds (fun v => left v && !conditioning v)
  let ancestors := G.ancestorVertices conditioning
  let componentAncestors := Vector.ofFn G.directedAncestors
  let sameComponent := sameSCCBool (fun v => componentAncestors[v.val])
  let visited := exploreStack (G.nextSigmaArrivals ancestors sameComponent conditioning)
    (allSigmaArrivals n) seeds
  !((List.finRange n).any (fun v => left v && right v && !conditioning v) ||
    visited.any (fun s => right s.2.1 && !conditioning s.2.1))

/-- The finite search decides whether the left and right sets lack a σ-open
walk. Its graph interpretation is for directed mixed graphs. -/
theorem sigma_separated_iff_no_walk (G : MixedGraph n) (left right conditioning : Fin n → Bool) :
    G.sigmaSeparated left right conditioning = true ↔
      ¬ G.SigmaWalkConnected left right conditioning := by
  have cached : (fun v : Fin n =>
      (Vector.ofFn G.directedAncestors)[v.val]) = G.directedAncestors := by
    funext v
    exact Vector.getElem_ofFn v.isLt
  have steps (s t : SigmaArrival n) : t ∈ G.nextSigmaArrivals (G.ancestorVertices conditioning)
      (sameSCCBool G.directedAncestors) conditioning s ↔ G.SigmaStep conditioning s t :=
    mem_nextSigmaArrivals_iff G conditioning s t
  unfold sigmaSeparated
  simp only [cached, Bool.not_eq_true', Bool.eq_false_iff]
  apply not_congr
  simp only [Bool.or_eq_true_iff, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.mem_finRange, true_and, SigmaWalkConnected, mem_exploreStack_iff mem_allSigmaArrivals,
    mem_sigmaSeeds_iff, SigmaSeed]
  constructor
  · rintro (⟨v, ⟨hl, hr⟩, hz⟩ | ⟨last, ⟨first, ⟨⟨hl, hz⟩, edge⟩, walk⟩, hr, ht⟩)
    · exact .inl ⟨v, hl, hr, hz⟩
    · have convert {s t} (path : Reach
          (fun a b => b ∈ G.nextSigmaArrivals (G.ancestorVertices conditioning)
            (sameSCCBool G.directedAncestors) conditioning a) s t) :
          Reach (G.SigmaStep conditioning) s t := by
        induction path with
        | refl => exact .refl _
        | extend _ step ih => exact .extend ih ((steps _ _).mp step)
      exact .inr ⟨first, last, ⟨hl, edge⟩, convert walk, hz, hr, ht⟩
  · rintro (⟨v, hl, hr, hz⟩ | ⟨first, last, ⟨hl, edge⟩, walk, hz, hr, ht⟩)
    · exact .inl ⟨v, ⟨hl, hr⟩, hz⟩
    · have convert {s t} (path : Reach (G.SigmaStep conditioning) s t) :
          Reach (fun a b => b ∈ G.nextSigmaArrivals (G.ancestorVertices conditioning)
            (sameSCCBool G.directedAncestors) conditioning a) s t := by
        induction path with
        | refl => exact .refl _
        | extend _ step ih => exact .extend ih ((steps _ _).mpr step)
      exact .inr ⟨last, ⟨first, ⟨⟨hl, hz⟩, edge⟩, convert walk⟩, hr, ht⟩

end
end OpenCausalScience.MixedGraph
