module
public import OpenCausalScience.Papers.TikkaEtAl2023.TransitClusters

/-! # Endpoint marks in Definition 29

The printed path condition tests collider status at interior observed
vertices and imposes no arrowhead condition at the endpoints. This
admits a four-vertex semi-Markovian DAG whose standard district does
not contain all of its observed vertices.
- https://www.jmlr.org/papers/volume24/21-1322/21-1322.pdf
-/

namespace OpenCausalScience.Papers.TikkaEtAl2023.CComponentDefinition

open TransitClusters

@[expose] public section

variable {n : Nat}

def followsEdges (G : DAG n) : List (Fin n) → Bool
  | a :: b :: rest => (G.edge a b || G.edge b a) && followsEdges G (b :: rest)
  | _ => true

def observedInteriorsAreColliders (G : DAG n) (observed : Fin n → Bool) : List (Fin n) → Bool
  | a :: b :: c :: rest =>
      (!observed b || (G.edge a b && G.edge c b)) &&
        observedInteriorsAreColliders G observed (b :: c :: rest)
  | _ => true

/-- Path conditions in Definition 29, for a given pair of endpoints. -/
def SatisfiesPrintedPath (G : DAG n) (observed : Fin n → Bool)
    (source target : Fin n) (path : List (Fin n)) : Prop :=
  path.head? = some source ∧ path.getLast? = some target ∧ path.Nodup ∧
    followsEdges G path = true ∧ observedInteriorsAreColliders G observed path = true ∧
    path.any (fun v => !observed v) = true

/-- With explicit latent roots, such pairs yield the bidirected edges
of the observed ADMG. The district is the connectivity relation of
these edges. -/
def SharesLatentParent (G : DAG n) (observed : Fin n → Bool) (u v : Fin n) : Prop :=
  observed u = true ∧ observed v = true ∧ u ≠ v ∧ ∃ l,
    observed l = false ∧ G.edge l u = true ∧ G.edge l v = true

/-- Vertices `0, 1, 2, 3` represent `U, Y, X, Z`. Both roots point to
both children. Only root `U` is latent. -/
def diagramArrow (u v : Fin 4) : Bool := (u == 0 || u == 1) && (v == 2 || v == 3)

def diagram : DAG 4 where
  edge := diagramArrow
  rank := Fin.val
  edge_increases := by
    have ordered : ∀ u v, diagramArrow u v = true → u.val < v.val := by decide
    exact ordered

def observed (v : Fin 4) : Bool := v != 0

theorem latent_is_two_child_root : ∀ l, observed l = false →
    (∀ u, diagram.edge u l = false) ∧
    (∀ v, diagram.edge l v = true ↔ v = 2 ∨ v = 3) := by decide

def printedWitness (u v : Fin 4) : List (Fin 4) :=
  if u == 1 then
    if v == 2 then [1, 3, 0, 2] else [1, 2, 0, 3]
  else if v == 1 then
    if u == 2 then [2, 0, 3, 1] else [3, 0, 2, 1]
  else [u, 0, v]

theorem all_observed_pairs_satisfy_printed_path : ∀ u v : Fin 4,
    observed u = true → observed v = true → u ≠ v →
    SatisfiesPrintedPath diagram observed u v (printedWitness u v) := by
  unfold SatisfiesPrintedPath
  decide

theorem two_children_share_latent_parent : SharesLatentParent diagram observed 2 3 :=
  ⟨rfl, rfl, by decide, 0, rfl, rfl, rfl⟩

private theorem y_has_no_parents : ∀ u, diagram.edge u 1 = false := by decide

private theorem y_only_in_own_district {v : Fin 4}
    (path : ConnectedBy (SharesLatentParent diagram observed) 1 v) : v = 1 := by
  induction path with
  | refl => rfl
  | extend _ step ih =>
    subst_vars
    rcases step with h | h
    · obtain ⟨_, _, _, l, _, edge, _⟩ := h
      rw [y_has_no_parents l] at edge
      cases edge
    · obtain ⟨_, _, _, l, _, _, edge⟩ := h
      rw [y_has_no_parents l] at edge
      cases edge

theorem observed_root_not_in_child_district :
    ¬ ConnectedBy (SharesLatentParent diagram observed) 1 2 := by
  intro path
  have same := y_only_in_own_district path
  exact (by decide : (2 : Fin 4) ≠ 1) same

end

end OpenCausalScience.Papers.TikkaEtAl2023.CComponentDefinition
