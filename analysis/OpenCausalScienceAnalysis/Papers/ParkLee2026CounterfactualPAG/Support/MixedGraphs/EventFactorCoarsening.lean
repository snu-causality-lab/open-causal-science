import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BidirectedCartesianMerge
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BinaryCartesianFactors
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EventFactorEdges

/-! A binary polynomial factorization respects both the finest Cartesian
partition and the required bidirected merges. -/

namespace CtfLean.EventFactorCoarsening

open WorldTerms FiniteExogenous CompleteMomentLabels
open ResponseEventPolynomials ResponseEventRelevance DeterministicResponsePolynomials
open RestrictedResponseEventPolynomials BinaryFactorSupport BinaryCartesianFactors
open BidirectedCartesianMerge EventFactorEdges WeightedEventDegrees WeightedPolynomialDegrees
open MvPolynomial

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable [∀ v, Fintype (Value v)]
variable (reference : Valuation Value) (bidirected : V → V → Prop)

private abbrev Coordinate (reference : Valuation Value) (bidirected : V → V → Prop) :=
  Label (Connected bidirected) (ControlledCumulantMap.Basis (graph := graph) reference)

local notation "Poly" => MvPolynomial (Coordinate (graph := graph) reference bidirected) ℝ
local notation "scope" => (vertices : Coordinate (graph := graph) reference bidirected → Finset V)

omit [Fintype V] [∀ v, Fintype (ResponseTable Value graph v)]
  [∀ v, DecidableEq (ResponseTable Value graph v)] [∀ v, Fintype (Value v)] in
private theorem binary_edges_together {active : Finset V} {left right : Finset V}
    (apart : Disjoint left right) (cover : left ∪ right = active)
    (leftNonempty : left.Nonempty) (rightNonempty : right.Nonempty)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (noCross : ∀ v ∈ left, ∀ w ∈ right, ¬ bidirected v w) :
    EdgesTogether bidirected (binaryPartition left right apart cover leftNonempty rightNonempty) := by
  let partition := binaryPartition left right apart cover leftNonempty rightNonempty
  have leftPart : left ∈ partition.parts := by simp [partition, binaryPartition_parts]
  have rightPart : right ∈ partition.parts := by simp [partition, binaryPartition_parts]
  intro v w edge
  have vIn : v.val ∈ left ∪ right := cover.symm ▸ v.property
  have wIn : w.val ∈ left ∪ right := cover.symm ▸ w.property
  rcases Finset.mem_union.mp vIn with vLeft | vRight
  · rcases Finset.mem_union.mp wIn with wLeft | wRight
    · exact (partition.part_eq_of_mem leftPart vLeft).trans
        (partition.part_eq_of_mem leftPart wLeft).symm
    · exact (noCross v.val vLeft w.val wRight edge).elim
  · rcases Finset.mem_union.mp wIn with wLeft | wRight
    · exact (noCross w.val wLeft v.val vRight (symmetric _ _ edge)).elim
    · exact (partition.part_eq_of_mem rightPart vRight).trans
        (partition.part_eq_of_mem rightPart wRight).symm

theorem event_argumentSupport_eq_relevant
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (event : ResponseState Value graph → Prop) :
    argumentSupport scope (eventPolynomial reference bidirected event) = relevantVertices event := by
  ext v
  rw [mem_argumentSupport, mem_relevantVertices]
  constructor
  · intro positive
    by_contra irrelevant
    have zeroDegree := degree_eq_zero_of_no_coordinate reference bidirected
      (eventPolynomial reference bidirected event) v (fun i used inScope =>
        irrelevant (mem_relevantVertices.mp
          (event_scope_subset_relevant reference bidirected symmetric at_least_two event used inScope)))
    rw [zeroDegree] at positive
    exact (Nat.lt_irrefl 0) positive
  · intro relevant
    obtain ⟨label, used, inScope⟩ := relevant_has_specialized_coordinate reference bidirected event relevant
    rw [← event_degree_eq_specialized_degree reference bidirected symmetric at_least_two event v]
    exact positive_degree_of_variable scope v used inScope

def projectedEvent (event : ResponseState Value graph → Prop) (active : Finset V)
    (row : ResponseSubtuple Value graph active) : Prop :=
  ∃ full : ResponseState Value graph, event full ∧ restrictTables active full = row

theorem block_within_one_factor
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (event : ResponseState Value graph → Prop) (nonempty : ∃ tables, event tables)
    (finest : Finpartition (relevantVertices event))
    (minimal : ∀ partition, CartesianPartitions.Cartesian
      (projectedEvent event (relevantVertices event)) partition → finest ≤ partition)
    {p q : Poly} (factors : eventPolynomial reference bidirected event = p * q)
    (pNonunit : ¬ IsUnit p) (qNonunit : ¬ IsUnit q)
    {block : Finset V} (inMerge : block ∈ (merge finest bidirected).parts) :
    block ⊆ argumentSupport scope p ∨ block ⊆ argumentSupport scope q := by
  classical
  have nonzero : p * q ≠ 0 := by
    rw [← factors]
    exact eventPolynomial_ne_zero_of_nonempty reference bidirected event nonempty
  have pNonzero : p ≠ 0 := fun zero => nonzero (by rw [zero, zero_mul])
  have qNonzero : q ≠ 0 := fun zero => nonzero (by rw [zero, mul_zero])
  let left := argumentSupport scope p
  let right := argumentSupport scope q
  have cover : left ∪ right = relevantVertices event := by
    rw [← event_argumentSupport_eq_relevant reference bidirected symmetric at_least_two event, factors]
    exact (argumentSupport_mul scope pNonzero qNonzero).symm
  have apart : Disjoint left right := argumentSupports_disjoint scope pNonzero qNonzero
    (fun v => factors ▸ eventPolynomial_degree reference bidirected event v)
  have labelNonempty : ∀ label : Coordinate (graph := graph) reference bidirected,
      (scope label).Nonempty := fun label => label.1.property.1
  have leftNonempty : left.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun empty => pNonunit ((empty_argumentSupport_iff_isUnit scope labelNonempty pNonzero).mp empty))
  have rightNonempty : right.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun empty => qNonunit ((empty_argumentSupport_iff_isUnit scope labelNonempty qNonzero).mp empty))
  let binary := binaryPartition left right apart cover leftNonempty rightNonempty
  have localP : ∀ i ∈ p.vars, scope i ⊆ left :=
    fun _ used => variable_scope_subset_argumentSupport scope p used
  have localQ : ∀ i ∈ q.vars, scope i ⊆ right :=
    fun _ used => variable_scope_subset_argumentSupport scope q used
  have noCross (v : V) (vLeft : v ∈ left) (w : V) (wRight : w ∈ right) :
      ¬ bidirected v w := no_edge_between_factor_scopes reference bidirected symmetric at_least_two
    event nonempty factors left right apart localP localQ vLeft wRight
    ((mem_argumentSupport scope p v).mp vLeft) ((mem_argumentSupport scope q w).mp wRight)
  have cartesian : CartesianPartitions.Cartesian
      (projectedEvent event (relevantVertices event)) binary :=
    cartesian_projection_of_binary_factorization reference bidirected event
      left right apart cover leftNonempty rightNonempty p q localP localQ factors
  have keepsEdges : EdgesTogether bidirected binary := binary_edges_together bidirected
    apart cover leftNonempty rightNonempty symmetric noCross
  obtain ⟨larger, listed, inside⟩ := merge_refines finest bidirected (minimal binary cartesian) keepsEdges inMerge
  have either : larger = left ∨ larger = right := by
    simpa only [binary, binaryPartition_parts, Finset.mem_insert, Finset.mem_singleton] using listed
  rcases either with same | same
  · rw [same] at inside
    exact Or.inl inside
  · rw [same] at inside
    exact Or.inr inside

#print axioms event_argumentSupport_eq_relevant
#print axioms block_within_one_factor

end CtfLean.EventFactorCoarsening
