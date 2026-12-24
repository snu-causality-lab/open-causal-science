import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EventFactorCoarsening
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IndependentResponseFactors

/-! Irreducible factors of a nonempty response event are its projections
onto the bidirected merges of its finest Cartesian blocks. -/

namespace CtfLean.EventIrreducibility

open WorldTerms FiniteExogenous CompleteMomentLabels
open ResponseEventPolynomials ResponseEventRelevance DeterministicResponsePolynomials
open RestrictedResponseEventPolynomials BinaryFactorSupport
open BidirectedCartesianMerge EventFactorCoarsening WeightedPolynomialDegrees WeightedEventDegrees
open MvPolynomial
open scoped BigOperators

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

noncomputable def projectionPolynomial (event : ResponseState Value graph → Prop)
    (block : Finset V) : Poly :=
  restrictedEventPolynomial reference bidirected block (projectedEvent event block)

omit [∀ v, Fintype (Value v)] in
theorem projection_argumentSupport_subset (event : ResponseState Value graph → Prop)
    (block : Finset V) :
    argumentSupport scope (projectionPolynomial reference bidirected event block) ⊆ block := by
  intro v present
  by_contra outside
  have degree := (mem_argumentSupport scope _ v).mp present
  have zero := degree_eq_zero_of_no_coordinate reference bidirected
    (projectionPolynomial reference bidirected event block) v
    (fun _ used hv => outside (restricted_scope reference bidirected block _ used hv))
  rw [zero] at degree
  exact (Nat.lt_irrefl 0) degree

theorem projection_irreducible
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (event : ResponseState Value graph → Prop) (nonempty : ∃ tables, event tables)
    (finest : Finpartition (relevantVertices event))
    (minimal : ∀ p, CartesianPartitions.Cartesian (projectedEvent event (relevantVertices event)) p →
      finest ≤ p)
    (product : eventPolynomial reference bidirected event =
      ∏ block ∈ (merge finest bidirected).parts, projectionPolynomial reference bidirected event block)
    {block : Finset V} (listed : block ∈ (merge finest bidirected).parts) :
    Irreducible (projectionPolynomial reference bidirected event block) := by
  classical
  let family := projectionPolynomial reference bidirected event
  let partition := merge finest bidirected
  let remaining := partition.parts.erase block
  let rest : Poly := ∏ other ∈ remaining, family other
  let full := eventPolynomial reference bidirected event
  have fullEq : full = family block * rest :=
    product.trans (Finset.mul_prod_erase partition.parts family listed).symm
  have fullNonzero : full ≠ 0 := eventPolynomial_ne_zero_of_nonempty reference bidirected event nonempty
  have blockNonzero : family block ≠ 0 := fun zero => fullNonzero (by rw [fullEq, zero, zero_mul])
  have restNonzero : rest ≠ 0 := fun zero => fullNonzero (by rw [fullEq, zero, mul_zero])
  have supports (b : Finset V) : argumentSupport scope (family b) ⊆ b :=
    projection_argumentSupport_subset reference bidirected event b
  have labelNonempty : ∀ label : Coordinate (graph := graph) reference bidirected,
      (scope label).Nonempty := fun label => label.1.property.1
  have restDegree (v : V) (inBlock : v ∈ block) :
      rest.weightedTotalDegree (argumentWeight scope v) = 0 := by
    apply Nat.eq_zero_of_le_zero
    have zeroDegree (other : Finset V) (inRemaining : other ∈ remaining) :
        (family other).weightedTotalDegree (argumentWeight scope v) ≤ 0 := by
      have member := Finset.mem_erase.mp inRemaining
      have outside : v ∉ other := fun there =>
        (Finset.disjoint_left.mp (partition.disjoint member.2 listed member.1)) there inBlock
      have notUsed : v ∉ argumentSupport scope (family other) :=
        fun used => outside (supports other used)
      exact Nat.le_of_not_gt (fun positive => notUsed ((mem_argumentSupport scope _ v).mpr positive))
    simpa only [Finset.sum_const_zero] using
      degree_prod_le (argumentWeight scope v) remaining family (fun _ => 0) zeroDegree
  have blockNonunit : ¬ IsUnit (family block) := by
    intro unit
    obtain ⟨v, inBlock⟩ := Finset.nonempty_iff_ne_empty.mpr (partition.ne_empty listed)
    have positive : 0 < full.weightedTotalDegree (argumentWeight scope v) := by
      apply (mem_argumentSupport scope full v).mp
      rw [event_argumentSupport_eq_relevant reference bidirected symmetric at_least_two event]
      exact partition.subset listed inBlock
    rw [fullEq, degree_mul_eq _ blockNonzero restNonzero, restDegree v inBlock, add_zero] at positive
    have present := (mem_argumentSupport scope (family block) v).mpr positive
    rw [(empty_argumentSupport_iff_isUnit scope labelNonempty blockNonzero).mpr unit] at present
    exact Finset.notMem_empty v present
  refine ⟨blockNonunit, ?_⟩
  intro p q factored
  change family block = p * q at factored
  by_contra noUnit
  have pNonunit : ¬ IsUnit p := fun unit => noUnit (Or.inl unit)
  have qNonunit : ¬ IsUnit q := fun unit => noUnit (Or.inr unit)
  have pNonzero : p ≠ 0 := fun zero => blockNonzero (by rw [factored, zero, zero_mul])
  have qNonzero : q ≠ 0 := fun zero => blockNonzero (by rw [factored, zero, mul_zero])
  have bothScopes : argumentSupport scope p ∪ argumentSupport scope q =
      argumentSupport scope (family block) := by
    rw [factored, argumentSupport_mul scope pNonzero qNonzero]
  have someVertex (factor : Poly) (nonzero : factor ≠ 0) (nonunit : ¬ IsUnit factor) :
      (argumentSupport scope factor).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr
      (fun empty => nonunit ((empty_argumentSupport_iff_isUnit scope labelNonempty nonzero).mp empty))
  obtain ⟨v, vLeft⟩ := someVertex p pNonzero pNonunit
  obtain ⟨w, wRight⟩ := someVertex q qNonzero qNonunit
  have vBlock : v ∈ block := by
    apply supports block
    rw [← bothScopes]
    exact Finset.mem_union_left _ vLeft
  have wBlock : w ∈ block := by
    apply supports block
    rw [← bothScopes]
    exact Finset.mem_union_right _ wRight
  have binaryFactors : full = p * (q * rest) := by
    rw [fullEq, factored, mul_assoc]
  have extremal : Disjoint (argumentSupport scope p) (argumentSupport scope (q * rest)) :=
    argumentSupports_disjoint scope pNonzero (mul_ne_zero qNonzero restNonzero)
      (fun x => binaryFactors ▸ eventPolynomial_degree reference bidirected event x)
  have wInRight : w ∈ argumentSupport scope (q * rest) := by
    rw [argumentSupport_mul scope qNonzero restNonzero]
    exact Finset.mem_union_left _ wRight
  have within := block_within_one_factor reference bidirected symmetric at_least_two
    event nonempty finest minimal binaryFactors pNonunit (fun unit =>
      qNonunit (isUnit_of_mul_isUnit_left unit)) listed
  rcases within with left | right
  · exact (Finset.disjoint_left.mp extremal (left wBlock) wInRight)
  · exact (Finset.disjoint_left.mp extremal vLeft (right vBlock))

theorem irreducible_response_event_factorization
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (event : ResponseState Value graph → Prop) (nonempty : ∃ tables, event tables) :
    ∃ finest : Finpartition (relevantVertices event),
      CartesianPartitions.Cartesian (projectedEvent event (relevantVertices event)) finest ∧
      (∀ p, CartesianPartitions.Cartesian (projectedEvent event (relevantVertices event)) p →
        finest ≤ p) ∧
      eventPolynomial reference bidirected event =
        ∏ block ∈ (merge finest bidirected).parts, projectionPolynomial reference bidirected event block ∧
      ∀ block ∈ (merge finest bidirected).parts,
        Irreducible (projectionPolynomial reference bidirected event block) := by
  classical
  obtain ⟨seed, accepted⟩ := nonempty
  have projectedNonempty : ∃ row, projectedEvent event (relevantVertices event) row :=
    ⟨_, seed, accepted, rfl⟩
  obtain ⟨finest, ⟨cartesian, minimal⟩, _⟩ :=
    CartesianPartitions.unique_finest_cartesian projectedNonempty
  have product : eventPolynomial reference bidirected event =
      ∏ block ∈ (merge finest bidirected).parts, projectionPolynomial reference bidirected event block :=
    IndependentResponseFactors.eventPolynomial_eq_product_of_cartesian
      (bidirected := bidirected) reference symmetric at_least_two event (merge finest bidirected)
      (depends_on_relevant_vertices event) (merged_cartesian finest bidirected cartesian)
      (fun _ inB _ inD different _ hv _ hw =>
        no_edge_between_distinct_blocks finest bidirected inB inD different hv hw)
  exact ⟨finest, cartesian, minimal, product, fun _ listed =>
    projection_irreducible reference bidirected symmetric at_least_two event ⟨seed, accepted⟩
      finest minimal product listed⟩

#print axioms projection_irreducible
#print axioms irreducible_response_event_factorization

end CtfLean.EventIrreducibility
