module
public import OpenCausalScience.Graph.DAG

/-! # Transit clusters

Tikka, Helske and Karvanen (2023), Definitions 1–4, Corollary 5 and
Lemma 6. The contracted vertex is `none`; `some` retains a vertex
outside the cluster. The rank of any receiver can rank the new vertex.
- https://www.jmlr.org/papers/volume24/21-1322/21-1322.pdf
-/

namespace OpenCausalScience.Papers.TikkaEtAl2023.TransitClusters

@[expose] public section

variable {n : Nat}

/-- A member with a parent outside the cluster. -/
def Receiver (G : DAG n) (T : Fin n → Bool) (r : Fin n) : Prop :=
  T r = true ∧ ∃ u, T u = false ∧ G.edge u r = true

/-- A member with a child outside the cluster. -/
def Emitter (G : DAG n) (T : Fin n → Bool) (e : Fin n) : Prop :=
  T e = true ∧ ∃ u, T u = false ∧ G.edge e u = true

/-- Edges of `G[T=]`, dropping both incoming edges to receivers and
outgoing edges from emitters. -/
def trimmedEdge (G : DAG n) (T : Fin n → Bool) (u v : Fin n) : Prop :=
  T u = true ∧ T v = true ∧ G.edge u v = true ∧ ¬ Emitter G T u ∧ ¬ Receiver G T v

/-- Connectivity in an undirected view. Finite walks and simple paths
define the same connectivity relation. -/
inductive ConnectedBy (edge : Fin n → Fin n → Prop) : Fin n → Fin n → Prop
  | refl (u) : ConnectedBy edge u u
  | extend {u v w} : ConnectedBy edge u v → (edge v w ∨ edge w v) → ConnectedBy edge u w

namespace ConnectedBy

theorem append {edge : Fin n → Fin n → Prop} {u v w : Fin n}
    (left : ConnectedBy edge u v) (right : ConnectedBy edge v w) :
    ConnectedBy edge u w := by
  induction right with
  | refl => exact left
  | extend _ step ih => exact .extend ih step

theorem reverse {edge : Fin n → Fin n → Prop} {u v : Fin n}
    (walk : ConnectedBy edge u v) : ConnectedBy edge v u := by
  induction walk with
  | refl => exact .refl _
  | extend _ step ih => exact append (.extend (.refl _) (step.elim Or.inr Or.inl)) ih

end ConnectedBy

/-- Definition 4. Ancestors and descendants in this paper include the
vertex itself, so a member can be both receiver and emitter. -/
structure TransitCluster (G : DAG n) (T : Fin n → Bool) : Prop where
  connected : ∀ u v, ConnectedBy (fun a b => G.edge a b = true) u v
  nonempty : ∃ u, T u = true
  sameParents : ∀ r s, Receiver G T r → Receiver G T s → ∀ u,
    T u = false → (G.edge u r = true ↔ G.edge u s = true)
  sameChildren : ∀ e f, Emitter G T e → Emitter G T f → ∀ v,
    T v = false → (G.edge e v = true ↔ G.edge f v = true)
  reachesBoundary : ∀ u, T u = true → ∃ v,
    (Receiver G T v ∨ Emitter G T v) ∧ ConnectedBy (trimmedEdge G T) u v
  receiverReachesEmitter : (∃ e, Emitter G T e) → ∀ r, Receiver G T r → ∃ e,
    Emitter G T e ∧ (r = e ∨ G.DirectedWalk r e)
  emitterReachedFromReceiver : (∃ r, Receiver G T r) → ∀ e, Emitter G T e → ∃ r,
    Receiver G T r ∧ (r = e ∨ G.DirectedWalk r e)

abbrev ContractedVertex (T : Fin n → Bool) := Option {u : Fin n // T u = false}

/-- Definition 1. Outside vertices retain their original edges. Boundary
edges attach to the representative and internal edges disappear. -/
def contractedEdge (G : DAG n) (T : Fin n → Bool) :
    ContractedVertex T → ContractedVertex T → Prop
  | some u, some v => G.edge u.val v.val = true
  | some u, none => ∃ r, T r = true ∧ G.edge u.val r = true
  | none, some v => ∃ e, T e = true ∧ G.edge e v.val = true
  | none, none => False

/-- Corollary 5, incoming edges. -/
theorem parent_iff_receiver_parent (G : DAG n) (T : Fin n → Bool)
    (u : {u : Fin n // T u = false}) :
    contractedEdge G T (.some u) none ↔ ∃ r, Receiver G T r ∧ G.edge u.val r = true := by
  constructor
  · rintro ⟨r, member, arrow⟩
    exact ⟨r, ⟨member, u.val, u.property, arrow⟩, arrow⟩
  · rintro ⟨r, receiver, arrow⟩
    exact ⟨r, receiver.1, arrow⟩

/-- Corollary 5, outgoing edges. -/
theorem child_iff_emitter_child (G : DAG n) (T : Fin n → Bool)
    (v : {v : Fin n // T v = false}) :
    contractedEdge G T none (.some v) ↔ ∃ e, Emitter G T e ∧ G.edge e v.val = true := by
  constructor
  · rintro ⟨e, member, arrow⟩
    exact ⟨e, ⟨member, v.val, v.property, arrow⟩, arrow⟩
  · rintro ⟨e, emitter, arrow⟩
    exact ⟨e, emitter.1, arrow⟩

private def contractedRank (G : DAG n) (T : Fin n → Bool) (representativeRank : Nat) :
    ContractedVertex T → Nat
  | none => representativeRank
  | some u => G.rank u.val

/-- Lemma 6, under just the three boundary conditions used in this
argument (Definition 4, conditions 1, 2 and 4). -/
theorem exists_contraction_rank_of_boundary (G : DAG n) (T : Fin n → Bool)
    (parents : ∀ r s, Receiver G T r → Receiver G T s → ∀ u,
      T u = false → (G.edge u r = true ↔ G.edge u s = true))
    (children : ∀ e f, Emitter G T e → Emitter G T f → ∀ v,
      T v = false → (G.edge e v = true ↔ G.edge f v = true))
    (reaches : (∃ e, Emitter G T e) → ∀ r, Receiver G T r → ∃ e,
      Emitter G T e ∧ (r = e ∨ G.DirectedWalk r e)) :
    ∃ rank : ContractedVertex T → Nat, ∀ u v, contractedEdge G T u v → rank u < rank v := by
  classical
  by_cases incoming : ∃ r, Receiver G T r
  · obtain ⟨r, receiver⟩ := incoming
    refine ⟨contractedRank G T (G.rank r), ?_⟩
    intro u v arrow
    cases u with
    | none =>
      cases v with
      | none => exact False.elim arrow
      | some v =>
        obtain ⟨f, emitter, edge⟩ := (child_iff_emitter_child G T v).mp arrow
        obtain ⟨e, reachedEmitter, reachesE⟩ := reaches ⟨f, emitter⟩ r receiver
        have emitted := (children f e emitter reachedEmitter v.val v.property).mp edge
        have toChild := G.edge_increases e v.val emitted
        rcases reachesE with rfl | walk
        · exact toChild
        · exact Nat.lt_trans (G.rank_lt_of_directedWalk walk) toChild
    | some u =>
      cases v with
      | none =>
        obtain ⟨s, other, edge⟩ := (parent_iff_receiver_parent G T u).mp arrow
        exact G.edge_increases u.val r ((parents s r other receiver u.val u.property).mp edge)
      | some v => exact G.edge_increases u.val v.val arrow
  · refine ⟨contractedRank G T 0, ?_⟩
    intro u v arrow
    cases u with
    | none =>
      cases v with
      | none => exact False.elim arrow
      | some v =>
        obtain ⟨e, _, edge⟩ := (child_iff_emitter_child G T v).mp arrow
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) (G.edge_increases e v.val edge)
    | some u =>
      cases v with
      | none =>
        obtain ⟨r, receiver, _⟩ := (parent_iff_receiver_parent G T u).mp arrow
        exact False.elim (incoming ⟨r, receiver⟩)
      | some v => exact G.edge_increases u.val v.val arrow

/-- Lemma 6. A strict rank on edges witnesses the acyclicity of the
contracted graph for any transit cluster. -/
theorem exists_contraction_rank (G : DAG n) (T : Fin n → Bool) (cluster : TransitCluster G T) :
    ∃ rank : ContractedVertex T → Nat, ∀ u v, contractedEdge G T u v → rank u < rank v :=
  exists_contraction_rank_of_boundary G T cluster.sameParents cluster.sameChildren
    cluster.receiverReachesEmitter

end

end OpenCausalScience.Papers.TikkaEtAl2023.TransitClusters
