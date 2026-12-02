module
public import OpenCausalScience.Graph.DirectedEdgeEdit
public import OpenCausalScience.Papers.AnderssonEtAl1997.EssentialGraph

/-! # Restricting a CPDAG to an ancestral set

Schubert, Claassen and Magliacane (2025), Lemma 3.1. On an ancestral set,
any Markov-equivalent DAG for the induced subgraph can be extended to the
whole graph by leaving all arrows outside the set unchanged.

Source: https://proceedings.mlr.press/v258/schubert25a/schubert25a.pdf#page=4
-/

namespace OpenCausalScience.Papers.SchubertEtAl2025.AncestralRestriction

open OpenCausalScience.Papers.AnderssonEtAl1997.EssentialGraph
open OpenCausalScience.Papers.Chickering1995.Transformation
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence
open OpenCausalScience.Papers.VermaPearl1990.Equivalence

@[expose] public section

variable {n : Nat}

/-- Keep the original labels and isolate vertices outside the induced graph. -/
def induced (G : DAG n) (selected : Fin n → Bool) : DAG n where
  edge u v := selected u && selected v && G.edge u v
  rank := G.rank
  edge_increases u v h := by
    have kept : (selected u = true ∧ selected v = true) ∧ G.edge u v = true := by
      simpa only [Bool.and_eq_true] using h
    exact G.edge_increases u v kept.2

def ParentClosed (G : DAG n) (selected : Fin n → Bool) : Prop :=
  ∀ ⦃u v⦄, G.edge u v = true → selected v = true → selected u = true

/-- Every DAG in the equivalence class has all parents of the set inside it. -/
def PossiblyAncestral (G : DAG n) (selected : Fin n → Bool) : Prop :=
  ∀ H, SameDConnections G H → ParentClosed H selected

/-- Definition 2.1 expresses possible ancestry using a directed path in
some representative. Closure under parents in every representative gives
exactly the same condition on the selected set. -/
theorem possibly_ancestral_iff_closed_under_possible_ancestors
    {G : DAG n} {selected : Fin n → Bool} :
    PossiblyAncestral G selected ↔
      ∀ u v, (∃ H, SameDConnections G H ∧ H.DirectedWalk u v) →
        selected v = true → selected u = true := by
  constructor
  · rintro closed u v ⟨H, equivalent, walk⟩
    have parents := closed H equivalent
    induction walk with
    | single edge => exact parents edge
    | extend _ edge ih => exact fun hv => ih (parents edge hv)
  · intro closed H equivalent u v edge hv
    exact closed u v ⟨H, equivalent, .single edge⟩ hv

theorem adjacent_induced (G : DAG n) (selected : Fin n → Bool) (u v : Fin n) :
    Adjacent (induced G selected) u v ↔
      selected u = true ∧ selected v = true ∧ Adjacent G u v := by
  cases hu : selected u <;> cases hv : selected v <;> simp [Adjacent, induced, hu, hv]

theorem collider_induced (G : DAG n) (selected : Fin n → Bool) (l m r : Fin n) :
    UnshieldedCollider (induced G selected) l m r ↔
      selected l = true ∧ selected m = true ∧ selected r = true ∧
        UnshieldedCollider G l m r := by
  cases hl : selected l <;> cases hm : selected m <;> cases hr : selected r <;>
    simp [UnshieldedCollider, Adjacent, HeadToHead, induced, hl, hm, hr]

theorem induced_same_d_connections {G H : DAG n} (equivalent : SameDConnections G H)
    (selected : Fin n → Bool) :
    SameDConnections (induced G selected) (induced H selected) := by
  obtain ⟨skeleton, colliders⟩ := same_dConnections_iff_same_signature.mp equivalent
  apply same_dConnections_iff_same_signature.mpr
  constructor
  · intro u v
    simp only [adjacent_induced, skeleton u v]
  · intro l m r
    simp only [collider_induced, colliders l m r]

/-- Replace arrows within an ancestral set. Place the replacement's ranks
before the ranks of all outside vertices. -/
def replaceInduced (G H : DAG n) (selected : Fin n → Bool) (closed : ParentClosed G selected) :
    DAG n where
  edge u v := if selected u && selected v then H.edge u v else G.edge u v
  rank v := if selected v then H.rank v else H.rankBound + G.rank v
  edge_increases u v h := by
    cases hu : selected u <;> cases hv : selected v
    · have edge : G.edge u v = true := by simpa [hu] using h
      simpa [hu, hv] using Nat.add_lt_add_left (G.edge_increases u v edge) H.rankBound
    · have edge : G.edge u v = true := by simpa [hu] using h
      have impossible : selected u = true := closed edge hv
      simp [hu] at impossible
    · have bounded : H.rank u < H.rankBound := H.rank_lt_bound u
      simp
      omega
    · have edge : H.edge u v = true := by simpa [hu, hv] using h
      simpa [hu, hv] using H.edge_increases u v edge

private theorem adjacent_replace {G H : DAG n} {selected : Fin n → Bool}
    (closed : ParentClosed G selected)
    (localSame : SameSignature (induced G selected) H) (u v : Fin n) :
    Adjacent G u v ↔ Adjacent (replaceInduced G H selected closed) u v := by
  cases hu : selected u <;> cases hv : selected v
  · simp [Adjacent, replaceInduced, hu, hv]
  · simp [Adjacent, replaceInduced, hu, hv]
  · simp [Adjacent, replaceInduced, hu, hv]
  · have same := localSame.1 u v
    rw [adjacent_induced] at same
    simpa [hu, hv, Adjacent, replaceInduced] using same

private theorem parent_closed_replace {G H : DAG n} {selected : Fin n → Bool}
    (closed : ParentClosed G selected) :
    ParentClosed (replaceInduced G H selected closed) selected := by
  intro u v edge hv
  cases hu : selected u
  · have impossible := closed (show G.edge u v = true by simpa [replaceInduced, hu] using edge) hv
    simp [hu] at impossible
  · exact rfl

/-- The DAG obtained by gluing an equivalent induced subgraph to the old
outside arrows stays in the original Markov-equivalence class. -/
theorem replace_induced_same_d_connections {G H : DAG n} {selected : Fin n → Bool}
    (closed : ParentClosed G selected)
    (localSame : SameDConnections (induced G selected) H) :
    SameDConnections G (replaceInduced G H selected closed) := by
  have signature := same_dConnections_iff_same_signature.mp localSame
  have skeleton := adjacent_replace closed signature
  apply same_dConnections_iff_same_signature.mpr
  refine ⟨skeleton, ?_⟩
  intro l m r
  by_cases hm : selected m = true
  · constructor
    · intro collider
      have hl := closed collider.2.2.1 hm
      have hr := closed collider.2.2.2 hm
      have inside := (collider_induced G selected l m r).mpr ⟨hl, hm, hr, collider⟩
      have replacement := (signature.2 l m r).mp inside
      exact ⟨collider.1, fun adj => collider.2.1 ((skeleton l r).mpr adj),
        by simpa [replaceInduced, hl, hm] using replacement.2.2.1,
        by simpa [replaceInduced, hr, hm] using replacement.2.2.2⟩
    · intro collider
      have hl := parent_closed_replace closed collider.2.2.1 hm
      have hr := parent_closed_replace closed collider.2.2.2 hm
      have replacement : UnshieldedCollider H l m r := by
        refine ⟨collider.1, ?_, ?_, ?_⟩
        · intro adjacent
          exact collider.2.1 (by
            simpa [Adjacent, replaceInduced, hl, hr] using adjacent)
        · simpa [replaceInduced, hl, hm] using collider.2.2.1
        · simpa [replaceInduced, hr, hm] using collider.2.2.2
      exact ((collider_induced G selected l m r).mp
        ((signature.2 l m r).mpr replacement)).2.2.2
  · have outside : selected m = false := Bool.eq_false_iff.mpr hm
    simp only [UnshieldedCollider, HeadToHead, replaceInduced, outside,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact and_congr_right fun _ => and_congr (not_congr (skeleton l r)) Iff.rfl

theorem replace_induced_edge {G H : DAG n} {selected : Fin n → Bool}
    (closed : ParentClosed G selected) {u v : Fin n} (hu : selected u = true)
    (hv : selected v = true) :
    (replaceInduced G H selected closed).edge u v = H.edge u v := by
  simp [replaceInduced, hu, hv]

theorem compelled_induced_iff {G : DAG n} {selected : Fin n → Bool}
    (closed : ParentClosed G selected) {u v : Fin n} (hu : selected u = true)
    (hv : selected v = true) : Compelled (induced G selected) u v ↔ Compelled G u v := by
  constructor
  · intro compelled H equiv
    have inside := compelled (induced H selected) (induced_same_d_connections equiv selected)
    simpa [induced, hu, hv] using inside
  · intro compelled H equiv
    have whole := compelled (replaceInduced G H selected closed)
      (replace_induced_same_d_connections closed equiv)
    simpa only [replace_induced_edge closed hu hv] using whole

theorem reversible_induced_iff {G : DAG n} {selected : Fin n → Bool}
    (closed : ParentClosed G selected) {u v : Fin n} (hu : selected u = true)
    (hv : selected v = true) : Reversible (induced G selected) u v ↔ Reversible G u v := by
  have possible {a b : Fin n} (ha : selected a = true) (hb : selected b = true) :
      (∃ H, SameDConnections (induced G selected) H ∧ H.edge a b = true) ↔
      ∃ H, SameDConnections G H ∧ H.edge a b = true := by
    constructor
    · rintro ⟨H, equiv, edge⟩
      exact ⟨replaceInduced G H selected closed, replace_induced_same_d_connections closed equiv,
        (replace_induced_edge closed ha hb).trans edge⟩
    · rintro ⟨H, equiv, edge⟩
      exact ⟨induced H selected, induced_same_d_connections equiv selected,
        by simp [induced, ha, hb, edge]⟩
  unfold Reversible
  exact and_congr (possible hu hv) (possible hv hu)

/-- Lemma 3.1 at the level of CPDAG edge marks: on the selected vertices
the induced graph has the same adjacencies, compelled arrows and undirected edges. -/
theorem cpdag_restriction {G : DAG n} {selected : Fin n → Bool}
    (ancestral : PossiblyAncestral G selected) {u v : Fin n}
    (hu : selected u = true) (hv : selected v = true) :
    (Adjacent (induced G selected) u v ↔ Adjacent G u v) ∧
    (Compelled (induced G selected) u v ↔ Compelled G u v) ∧
    (Reversible (induced G selected) u v ↔ Reversible G u v) := by
  have closed := ancestral G (fun _ _ _ => Iff.rfl)
  exact ⟨by simp [adjacent_induced, hu, hv], compelled_induced_iff closed hu hv,
    reversible_induced_iff closed hu hv⟩

end
end OpenCausalScience.Papers.SchubertEtAl2025.AncestralRestriction
