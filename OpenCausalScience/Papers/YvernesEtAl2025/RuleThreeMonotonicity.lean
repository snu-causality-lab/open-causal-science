module
public import OpenCausalScience.Graph.MixedGraph

/-! # Edge inclusion for the micro-graph criteria

Yvernes et al. (2025), Theorem 5 applies Pearl's graphical rules to each
compatible micro graph. The fixed mutilations in Rules 1 and 2 preserve
edge inclusion. Rule 3 also preserves inclusion: adding edges can enlarge
the ancestor set computed after the fixed incoming cut, so the extra cut
can only delete fewer edges. An active walk therefore survives both cuts.

Source: https://proceedings.neurips.cc/paper_files/paper/2025/hash/69078488008b859a347ed36bc6531453-Abstract-Conference.html
-/

namespace OpenCausalScience.Papers.YvernesEtAl2025.RuleThreeMonotonicity

@[expose] public section

variable {n : Nat}

/-- Inclusion of marked edges on a common vertex set. -/
def EdgeSubgraph (G H : MixedGraph n) : Prop :=
  ∀ ⦃u a v b⦄, G.edge u a v b = true → H.edge u a v b = true

private theorem ancestor_mono {G H : MixedGraph n} (includeEdges : EdgeSubgraph G H)
    {conditioning : Fin n → Bool} {v : Fin n}
    (ancestor : G.AncestorOf conditioning v) : H.AncestorOf conditioning v := by
  induction ancestor with
  | conditioned member => exact .conditioned member
  | parent arrow _ ih => exact .parent (includeEdges arrow) ih

/-- For fixed conditioning, adding marked edges preserves an active walk. -/
theorem walk_connected_mono {G H : MixedGraph n} (includeEdges : EdgeSubgraph G H)
    {left right conditioning : Fin n → Bool}
    (connected : G.WalkConnected left right conditioning) :
    H.WalkConnected left right conditioning := by
  obtain ⟨first, last, ⟨x, mark, inLeft, seed⟩, route, inRight⟩ := connected
  have extendStep {current next : MixedGraph.Arrival n}
      (step : G.Step conditioning current next) : H.Step conditioning current next := by
    obtain ⟨outgoing, edge, turn⟩ := step
    refine ⟨outgoing, includeEdges edge, ?_⟩
    cases collider : (current.2 && outgoing) with
    | false => simpa [MixedGraph.openTurn, collider] using turn
    | true =>
      have active : G.AncestorOf conditioning current.1 := by
        simpa [MixedGraph.openTurn, collider] using turn
      simpa [MixedGraph.openTurn, collider] using ancestor_mono includeEdges active
  have extendRoute {a b : MixedGraph.Arrival n}
      (reached : MixedGraph.Reach (G.Step conditioning) a b) :
      MixedGraph.Reach (H.Step conditioning) a b := by
    induction reached with
    | refl => exact .refl _
    | extend _ step ih => exact .extend ih (extendStep step)
  exact ⟨first, last, ⟨x, mark, inLeft, includeEdges seed⟩, extendRoute route, inRight⟩

/-- Test whether a marked edge survives the specified cuts. -/
def keepsMarking (incoming outgoing : Fin n → Bool)
    (u : Fin n) (a : Bool) (v : Fin n) (b : Bool) : Bool :=
  match a, b with
  | false, false => true
  | false, true => !outgoing u && !incoming v
  | true, false => !outgoing v && !incoming u
  | true, true => !incoming u && !incoming v

/-- Cut arrowheads at `incoming` and outgoing directed arrows at `outgoing`. -/
def mutilate (G : MixedGraph n) (incoming outgoing : Fin n → Bool) : MixedGraph n where
  edge u a v b := G.edge u a v b && keepsMarking incoming outgoing u a v b
  symmetric u a v b := by
    rw [G.symmetric u a v b]
    cases a <;> cases b <;> simp [keepsMarking, Bool.and_comm]
  loop_free u a b := by simp [G.loop_free]
  no_arrow_of_undirected := by
    intro u v w mark undirected
    have edge : G.edge u false v false = true := (Bool.and_eq_true_iff.mp undirected).1
    simp [G.no_arrow_of_undirected edge]

private theorem mutilate_edge_subgraph_of_incoming {G H : MixedGraph n}
    (includeEdges : EdgeSubgraph G H) {incomingG incomingH outgoing : Fin n → Bool}
    (retains : ∀ v, incomingG v = false → incomingH v = false) :
    EdgeSubgraph (mutilate G incomingG outgoing) (mutilate H incomingH outgoing) := by
  intro u a v b retained
  obtain ⟨edge, marking⟩ := Bool.and_eq_true_iff.mp retained
  refine Bool.and_eq_true_iff.mpr ⟨includeEdges edge, ?_⟩
  cases a <;> cases b <;> simp_all [keepsMarking]

/-- Fixed incoming and outgoing cuts preserve marked-edge inclusion. -/
theorem mutilate_edge_subgraph {G H : MixedGraph n} (includeEdges : EdgeSubgraph G H)
    (incoming outgoing : Fin n → Bool) :
    EdgeSubgraph (mutilate G incoming outgoing) (mutilate H incoming outgoing) :=
  mutilate_edge_subgraph_of_incoming includeEdges (fun _ h => h)

/-- Rule 3 cuts incoming arrowheads at `W ∪ (X \ An(Z, G_barW))`. -/
noncomputable def ruleThreeIncoming (G : MixedGraph n) (W X Z : Fin n → Bool) (v : Fin n) :
    Bool := by
  classical
  exact W v || (X v && !decide ((mutilate G W (fun _ => false)).AncestorOf Z v))

/-- Rule 3 computes the additional cut in the compatible micro graph after
removing the incoming arrowheads at `W`. -/
noncomputable def ruleThreeGraph (G : MixedGraph n) (W X Z : Fin n → Bool) : MixedGraph n :=
  mutilate G (ruleThreeIncoming G W X Z) (fun _ => false)

/-- Rule 3 graph surgery preserves marked-edge inclusion. -/
theorem rule_three_edge_subgraph {G H : MixedGraph n} (includeEdges : EdgeSubgraph G H)
    (W X Z : Fin n → Bool) :
    EdgeSubgraph (ruleThreeGraph G W X Z) (ruleThreeGraph H W X Z) := by
  classical
  apply mutilate_edge_subgraph_of_incoming includeEdges
  intro v retained
  have ancestorIncluded :
      (mutilate G W (fun _ => false)).AncestorOf Z v →
        (mutilate H W (fun _ => false)).AncestorOf Z v :=
    ancestor_mono (mutilate_edge_subgraph includeEdges W (fun _ => false))
  by_cases ancestor : (mutilate G W (fun _ => false)).AncestorOf Z v
  · have ancestorH := ancestorIncluded ancestor
    simp [ruleThreeIncoming, ancestor] at retained
    simp [ruleThreeIncoming, ancestorH, retained]
  · have outside : W v = false ∧ X v = false := by
      simpa [ruleThreeIncoming, ancestor] using retained
    simp [ruleThreeIncoming, outside.1, outside.2]

/-- A graphical Rule 3 failure persists under marked-edge inclusion. -/
theorem rule_three_walk_connected_mono {G H : MixedGraph n} (includeEdges : EdgeSubgraph G H)
    {W X Y Z : Fin n → Bool}
    (connected : (ruleThreeGraph G W X Z).WalkConnected X Y (fun v => W v || Z v)) :
    (ruleThreeGraph H W X Z).WalkConnected X Y (fun v => W v || Z v) :=
  walk_connected_mono (rule_three_edge_subgraph includeEdges W X Z) connected

end
end OpenCausalScience.Papers.YvernesEtAl2025.RuleThreeMonotonicity
