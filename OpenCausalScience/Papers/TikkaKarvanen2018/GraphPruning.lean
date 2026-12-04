module
public import OpenCausalScience.Graph.MixedSeparationExecutable

/-! # The graph checks for identification by pruning

Tikka and Karvanen (2018), Definition 2, Theorem 9 and Corollary 11.
https://www.jmlr.org/papers/v18/17-563.html

`candidates` computes An(Y) minus the skeleton component of Y after deleting
every arrowhead into X. `projectedEdge` checks marked simple paths with latent
interior vertices. For semi-Markovian graphs, its tail–head and head–head
tests give the directed and bidirected edges, respectively.
-/

namespace OpenCausalScience.Papers.TikkaKarvanen2018.GraphPruning

open MixedGraph

@[expose] public section

variable {n : Nat}

def cutMarkedEdge (G : MixedGraph n) (X : Fin n → Bool)
    (u : Fin n) (a : Bool) (v : Fin n) (b : Bool) : Bool :=
  G.edge u a v b && !(a && X u) && !(b && X v)

def anyMark (p : Bool → Bool) : Bool := p false || p true

private theorem any_mark_iff (p : Bool → Bool) : anyMark p = true ↔ ∃ a, p a = true := by
  simp [anyMark]

def adjacentAfterCut (G : MixedGraph n) (X : Fin n → Bool) (u v : Fin n) : Bool :=
  anyMark fun a => anyMark fun b => cutMarkedEdge G X u a v b

private theorem adjacent_after_cut_iff (G : MixedGraph n) (X : Fin n → Bool) (u v : Fin n) :
    adjacentAfterCut G X u v = true ↔ ∃ a b, cutMarkedEdge G X u a v b = true := by
  simp [adjacentAfterCut, anyMark]

/-- The vertices connected to an outcome when edge direction is ignored after surgery. -/
def connectedAfterCut (G : MixedGraph n) (X Y : Fin n → Bool) : List (Fin n) :=
  let vertices := List.finRange n
  exploreStack (fun u => vertices.filter (adjacentAfterCut G X u)) vertices (vertices.filter Y)

theorem mem_connected_after_cut_iff (G : MixedGraph n) (X Y : Fin n → Bool) (v : Fin n) :
    v ∈ connectedAfterCut G X Y ↔
      ∃ y, Y y = true ∧ Reach (fun u w => adjacentAfterCut G X u w = true) y v := by
  unfold connectedAfterCut
  rw [mem_exploreStack_iff (fun v => List.mem_finRange v)]
  simp

/-- The candidate set in Corollary 11. The projection check is separate. -/
def candidates (G : MixedGraph n) (X Y : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter fun v =>
    (G.ancestorVertices Y).contains v && !(connectedAfterCut G X Y).contains v

theorem mem_candidates_iff (G : MixedGraph n) (X Y : Fin n → Bool) (v : Fin n) :
    v ∈ candidates G X Y ↔ G.AncestorOf Y v ∧ v ∉ connectedAfterCut G X Y := by
  simp [candidates, G.mem_ancestorVertices_iff]

/-- Retain vertices outside the candidate set for the projection check. -/
def retainedAfterCandidates (G : MixedGraph n) (X Y : Fin n → Bool) (v : Fin n) : Bool :=
  !(candidates G X Y).contains v

/-- A marked edge from the reachable component to a pruning candidate must
lose an arrowhead endpoint under intervention. Either endpoint can be in X. -/
theorem candidate_boundary_edge_is_cut {G : MixedGraph n} {X Y : Fin n → Bool}
    {u v : Fin n} {a b : Bool} (inside : u ∈ connectedAfterCut G X Y)
    (outside : v ∈ candidates G X Y) (edge : G.edge u a v b = true) :
    (a = true ∧ X u = true) ∨ (b = true ∧ X v = true) := by
  have disconnected := ((mem_candidates_iff G X Y v).mp outside).2
  rcases (mem_connected_after_cut_iff G X Y u).mp inside with ⟨y, isOutcome, path⟩
  have noCutEdge : cutMarkedEdge G X u a v b ≠ true := by
    intro surviving
    have next := (adjacent_after_cut_iff G X u v).mpr ⟨a, b, surviving⟩
    exact disconnected ((mem_connected_after_cut_iff G X Y v).mpr
      ⟨y, isOutcome, .extend path next⟩)
  cases a <;> cases b <;> cases hu : X u <;> cases hv : X v <;>
    simp_all [cutMarkedEdge]

/-- Reach the retained endpoint at its specified mark. Only the unused
hidden vertices may be interior, and each may occur at most once. -/
def latentSuffix (G : MixedGraph n) (v : Fin n) (b : Bool) :
    Nat → List (Fin n) → Fin n → Bool → Bool
  | 0, _, u, incoming =>
    anyMark fun outgoing => !(incoming && outgoing) && G.edge u outgoing v b
  | fuel + 1, unused, u, incoming =>
    (anyMark fun outgoing => !(incoming && outgoing) && G.edge u outgoing v b) ||
      (unused.any fun w => anyMark fun outgoing => anyMark fun arrival =>
        !(incoming && outgoing) && G.edge u outgoing w arrival &&
          latentSuffix G v b fuel (unused.erase w) w arrival)

/-- A noncollider path suffix from an interior vertex with its incoming
mark fixed. `steps` counts further interior vertices before the endpoint. -/
inductive LatentSuffix (G : MixedGraph n) (v : Fin n) (b : Bool) :
    Nat → List (Fin n) → Fin n → Bool → Prop where
  | finish {unused u incoming outgoing} :
      (!(incoming && outgoing)) = true → G.edge u outgoing v b = true →
      LatentSuffix G v b 0 unused u incoming
  | step {steps unused u w incoming outgoing arrival} :
      w ∈ unused → (!(incoming && outgoing)) = true → G.edge u outgoing w arrival = true →
      LatentSuffix G v b steps (unused.erase w) w arrival →
      LatentSuffix G v b (steps + 1) unused u incoming

private theorem LatentSuffix.length_le {G : MixedGraph n} {v u : Fin n} {b incoming : Bool}
    {steps : Nat} {unused : List (Fin n)} (path : LatentSuffix G v b steps unused u incoming) :
    steps ≤ unused.length := by
  induction path with
  | finish => exact Nat.zero_le _
  | step member _ _ _ ih =>
    rw [List.length_erase_of_mem member] at ih
    have positive := List.length_pos_of_mem member
    omega

theorem latent_suffix_iff (G : MixedGraph n) (v : Fin n) (b : Bool) (fuel : Nat)
    (unused : List (Fin n)) (u : Fin n) (incoming : Bool) :
    latentSuffix G v b fuel unused u incoming = true ↔
      ∃ steps, steps ≤ fuel ∧ LatentSuffix G v b steps unused u incoming := by
  induction fuel generalizing unused u incoming with
  | zero =>
    simp only [latentSuffix, any_mark_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨_, turn, edge⟩
      exact ⟨0, Nat.le_refl 0, .finish turn edge⟩
    · rintro ⟨steps, bounded, path⟩
      have zero : steps = 0 := Nat.eq_zero_of_le_zero bounded
      subst steps
      cases path with
      | finish turn edge => exact ⟨_, turn, edge⟩
  | succ fuel ih =>
    simp only [latentSuffix, Bool.or_eq_true, any_mark_iff, Bool.and_eq_true, List.any_eq_true]
    constructor
    · rintro (⟨_, turn, edge⟩ | ⟨w, member, outgoing, arrival, ⟨turn, edge⟩, next⟩)
      · exact ⟨0, Nat.zero_le _, .finish turn edge⟩
      · obtain ⟨steps, bounded, path⟩ := (ih _ _ _).mp next
        exact ⟨steps + 1, Nat.succ_le_succ bounded, .step member turn edge path⟩
    · rintro ⟨steps, bounded, path⟩
      cases path with
      | finish turn edge => exact .inl ⟨_, turn, edge⟩
      | step member turn edge tail =>
        exact .inr ⟨_, member, _, _, ⟨turn, edge⟩,
          (ih _ _ _).mpr ⟨_, Nat.le_of_succ_le_succ bounded, tail⟩⟩

/-- A marked edge in the graph induced by the vertices satisfying `keep`. -/
def inducedEdge (G : MixedGraph n) (keep : Fin n → Bool)
    (u : Fin n) (a : Bool) (v : Fin n) (b : Bool) : Bool :=
  keep u && keep v && G.edge u a v b

/-- A marked edge in the latent projection onto the vertices satisfying `keep`.
The semi-Markovian input has only directed and bidirected edges. -/
def projectedEdge (G : MixedGraph n) (keep : Fin n → Bool)
    (u : Fin n) (a : Bool) (v : Fin n) (b : Bool) : Bool :=
  let hidden := (List.finRange n).filter fun w => !keep w
  keep u && keep v && (u != v) &&
    (G.edge u a v b || (hidden.any fun w => anyMark fun arrival =>
      G.edge u a w arrival && latentSuffix G v b hidden.length (hidden.erase w) w arrival))

theorem projected_edge_iff (G : MixedGraph n) (keep : Fin n → Bool)
    (u : Fin n) (a : Bool) (v : Fin n) (b : Bool) :
    let hidden := (List.finRange n).filter fun w => !keep w
    projectedEdge G keep u a v b = true ↔ keep u = true ∧ keep v = true ∧ u ≠ v ∧
      (G.edge u a v b = true ∨ ∃ w arrival steps, w ∈ hidden ∧ G.edge u a w arrival = true ∧
        LatentSuffix G v b steps (hidden.erase w) w arrival) := by
  dsimp only
  simp only [projectedEdge, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    List.any_eq_true, any_mark_iff]
  constructor
  · rintro ⟨⟨⟨hu, hv⟩, distinct⟩, edge | ⟨w, mem, arrival, first, suffix⟩⟩
    · exact ⟨hu, hv, distinct, .inl edge⟩
    · obtain ⟨steps, _, path⟩ := (latent_suffix_iff G v b _ _ w arrival).mp suffix
      exact ⟨hu, hv, distinct, .inr ⟨w, arrival, steps, mem, first, path⟩⟩
  · rintro ⟨hu, hv, distinct, edge | ⟨w, arrival, steps, member, first, path⟩⟩
    · exact ⟨⟨⟨hu, hv⟩, distinct⟩, .inl edge⟩
    · have fit := Nat.le_trans path.length_le (List.length_erase_le (a := w))
      exact ⟨⟨⟨hu, hv⟩, distinct⟩, .inr ⟨w, member, arrival, first,
        (latent_suffix_iff G v b _ _ w arrival).mpr ⟨steps, fit, path⟩⟩⟩

theorem induced_edge_survives_projection (G : MixedGraph n) (keep : Fin n → Bool)
    (u : Fin n) (a : Bool) (v : Fin n) (b : Bool)
    (inInduced : inducedEdge G keep u a v b = true) : projectedEdge G keep u a v b = true := by
  simp only [inducedEdge, Bool.and_eq_true] at inInduced
  rcases inInduced with ⟨⟨ku, kv⟩, edge⟩
  have distinct : u ≠ v := by
    intro same
    subst v
    rw [G.loop_free] at edge
    contradiction
  simp [projectedEdge, ku, kv, distinct, edge]

end
end OpenCausalScience.Papers.TikkaKarvanen2018.GraphPruning
