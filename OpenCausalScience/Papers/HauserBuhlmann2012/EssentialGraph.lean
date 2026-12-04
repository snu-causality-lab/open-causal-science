module
public import OpenCausalScience.Papers.HauserBuhlmann2012.InterventionalEquivalence
public import OpenCausalScience.Papers.RaskuttiUhler2018.SparsestPermutation

/-! The interventional essential graph from Hauser and Bühlmann
(2012), Definition 12 and Theorem 10. A reference construction searches
topological orders of the observational skeleton. -/

namespace OpenCausalScience.Papers.HauserBuhlmann2012.EssentialGraph

open InterventionalEquivalence
open RaskuttiUhler2018
open VermaPearl1990.DAGEquivalence

@[expose] public section

variable {n : Nat}

/-- Orient every skeleton edge forward in the supplied order. -/
def orientSkeleton (G : DAG n) (order : List (Fin n)) : DAG n where
  edge u v := adjacentTest G u v && decide (order.idxOf u < order.idxOf v)
  rank := order.idxOf
  edge_increases _ _ present := of_decide_eq_true (Bool.and_eq_true_iff.mp present).2

private theorem orient_topological_edge_eq {G H : DAG n} (same : SameSkeleton G H) :
    (orientSkeleton G (topologicalOrder H)).edge = H.edge := by
  funext u v
  apply Bool.eq_iff_iff.mpr
  unfold orientSkeleton
  rw [Bool.and_eq_true_iff, decide_eq_true_eq]
  simp only [adjacentTest, Bool.or_eq_true_iff]
  change Adjacent G u v ∧ _ ↔ H.edge u v = true
  rw [same u v]
  constructor
  · rintro ⟨forward | backward, earlier⟩
    · exact forward
    · have later := topological_order_increases H v u backward
      omega
  · intro forward
    exact ⟨.inl forward, topological_order_increases H u v forward⟩

def Equivalent (targets : List (Target n)) (G H : DAG n) : Prop :=
  ∀ target ∈ targets, SameDConnections (cutIncoming G target) (cutIncoming H target)

private theorem equivalent_of_edge_eq {targets : List (Target n)} {G H : DAG n}
    (same : G.edge = H.edge) : Equivalent targets G H :=
  fun _ _ => VermaPearl1990.Equivalence.same_dConnections_of_edge_eq (by
    funext x y
    simp only [cutIncoming, same])

/-- The orders whose induced DAGs have the same regime signatures. -/
def equivalentOrders (targets : List (Target n)) (G : DAG n) : List (List (Fin n)) :=
  (allOrders n).filter fun order => cutSignaturesMatch targets G (orientSkeleton G order)

theorem equivalent_of_mem_orders {targets : List (Target n)} {G : DAG n}
    {order : List (Fin n)} (member : order ∈ equivalentOrders targets G) :
    Equivalent targets G (orientSkeleton G order) :=
  (cutSignaturesMatch_iff _ _ _).mp (List.mem_filter.mp member).2

/-- Every DAG in the intervention equivalence class occurs in this search,
up to equality of its edge relation. Multiple topological orders of one
DAG do not affect the invariant-arrow test. -/
theorem complete_orders {targets : List (Target n)} (conservative : Conservative targets)
    {G H : DAG n} (equivalent : Equivalent targets G H) :
    ∃ order ∈ equivalentOrders targets G, (orientSkeleton G order).edge = H.edge := by
  have signatures := (cut_dConnections_iff_cut_signatures targets G H).mp equivalent
  have same := ((cut_signatures_iff_observational_and_cut_skeletons conservative).mp signatures).1.1
  have edgeEq := orient_topological_edge_eq same
  refine ⟨topologicalOrder H, List.mem_filter.mpr ⟨?_, ?_⟩, edgeEq⟩
  · exact mem_permutations_iff.mpr (topological_order_perm H)
  · apply (cutSignaturesMatch_iff _ _ _).mpr
    intro t ht c x y
    exact (equivalent t ht c x y).trans ((equivalent_of_edge_eq
      (targets := targets) edgeEq t ht c x y).symm)

def invariantArrow (targets : List (Target n)) (G : DAG n) (u v : Fin n) : Bool :=
  (equivalentOrders targets G).all fun order => (orientSkeleton G order).edge u v

/-- The reference test returns true exactly for the arrows shared by all
DAGs in the intervention equivalence class. -/
theorem invariant_arrow_iff {targets : List (Target n)} (conservative : Conservative targets)
    (G : DAG n) (u v : Fin n) :
    invariantArrow targets G u v = true ↔
      ∀ H : DAG n, Equivalent targets G H → H.edge u v = true := by
  constructor
  · intro h H equivalent
    obtain ⟨order, member, edges⟩ := complete_orders conservative equivalent
    have kept := List.all_eq_true.mp h order member
    change (orientSkeleton G order).edge u v = true at kept
    simpa only [edges] using kept
  · intro h
    apply List.all_eq_true.mpr
    intro order member
    exact h _ (equivalent_of_mem_orders member)

/-- On an adjacency, failure of invariance in both directions supplies
two concrete representatives oriented in opposite ways. -/
theorem line_has_both_orientations {targets : List (Target n)} (conservative : Conservative targets)
    (G : DAG n) (u v : Fin n) (adjacent : Adjacent G u v)
    (forward : invariantArrow targets G u v = false)
    (backward : invariantArrow targets G v u = false) :
    (∃ H : DAG n, Equivalent targets G H ∧ H.edge u v = true) ∧
      (∃ H : DAG n, Equivalent targets G H ∧ H.edge v u = true) := by
  have directed (a b : Fin n) (adj : Adjacent G a b)
      (absent : invariantArrow targets G a b = false) :
      ∃ H : DAG n, Equivalent targets G H ∧ H.edge b a = true := by
    classical
    by_cases witness : ∃ H : DAG n, Equivalent targets G H ∧ H.edge b a = true
    · exact witness
    · have all : invariantArrow targets G a b = true := by
        apply (invariant_arrow_iff conservative G a b).mpr
        intro H equivalent
        have signatures := (cut_dConnections_iff_cut_signatures targets G H).mp equivalent
        have same := ((cut_signatures_iff_observational_and_cut_skeletons conservative).mp signatures).1.1
        exact ((same a b).mp adj).resolve_right (fun edge => witness ⟨H, equivalent, edge⟩)
      simp [absent] at all
  exact ⟨directed v u adjacent.symm backward, directed u v adjacent forward⟩

end
end OpenCausalScience.Papers.HauserBuhlmann2012.EssentialGraph
