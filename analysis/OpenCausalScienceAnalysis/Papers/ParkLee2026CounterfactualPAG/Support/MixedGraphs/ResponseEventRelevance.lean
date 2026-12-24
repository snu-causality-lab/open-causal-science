import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DeterministicResponsePolynomials
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RestrictedResponseEventPolynomials
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.WeightedEventDegrees
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BlockMomentDerivatives

/-! Changing a single response table detects exactly the vertex degrees
that survive specialization to singleton means. -/

namespace CtfLean.ResponseEventRelevance

open WorldTerms FiniteExogenous CompleteMomentLabels
open ResponseEventPolynomials DeterministicResponsePolynomials RestrictedResponseEventPolynomials
open BlockMomentDerivatives WeightedEventDegrees WeightedPolynomialDegrees ZeroSpecializationDegrees
open MvPolynomial

variable {V : Type} {Value : V → Type} {graph : Graph V}

def Relevant (event : ResponseState Value graph → Prop) (v : V) : Prop :=
  ∃ accepted rejected, (∀ w, w ≠ v → accepted w = rejected w) ∧
    event accepted ∧ ¬ event rejected

theorem equivalent_of_agrees_outside_irrelevant (event : ResponseState Value graph → Prop)
    {v : V} (irrelevant : ¬ Relevant event v) (first second : ResponseState Value graph)
    (agree : ∀ w, w ≠ v → first w = second w) : event first ↔ event second := by
  constructor
  · intro accepted
    exact Classical.byContradiction fun rejected =>
      irrelevant ⟨first, second, agree, accepted, rejected⟩
  · intro accepted
    exact Classical.byContradiction fun rejected =>
      irrelevant ⟨second, first, fun w other => (agree w other).symm, accepted, rejected⟩

variable [Fintype V] [DecidableEq V]

noncomputable def relevantVertices (event : ResponseState Value graph → Prop) : Finset V := by
  classical
  exact Finset.univ.filter (Relevant event)

omit [DecidableEq V] in
@[simp]
theorem mem_relevantVertices {event : ResponseState Value graph → Prop} {v : V} :
    v ∈ relevantVertices event ↔ Relevant event v := by
  classical
  simp [relevantVertices]

theorem depends_on_relevant_vertices (event : ResponseState Value graph → Prop)
    (first second : ResponseState Value graph)
    (agree : restrictTables (relevantVertices event) first =
      restrictTables (relevantVertices event) second) : event first ↔ event second := by
  let replace (changed : Finset V) : ResponseState Value graph :=
    fun v => if v ∈ changed then second v else first v
  have preserve (changed : Finset V) (irrelevant : ∀ v ∈ changed, ¬ Relevant event v) :
      event (replace changed) ↔ event first := by
    induction changed using Finset.induction_on with
    | empty =>
      have same : replace ∅ = first := by
        funext v
        exact ite_eq_right (Finset.notMem_empty v)
      rw [same]
    | insert v changed _ ih =>
      apply (equivalent_of_agrees_outside_irrelevant event
        (irrelevant v (Finset.mem_insert_self _ _)) (replace (insert v changed)) (replace changed) ?_).trans
      · exact ih (fun w hw => irrelevant w (Finset.mem_insert_of_mem hw))
      · intro w other
        simp [replace, other]
  let irrelevant := Finset.univ \ relevantVertices event
  have same : replace irrelevant = second := by
    funext v
    by_cases relevant : Relevant event v
    · have member := mem_relevantVertices.mpr relevant
      have absent : v ∉ irrelevant := fun inside => (Finset.mem_sdiff.mp inside).2 member
      change (if v ∈ irrelevant then second v else first v) = second v
      rw [ite_eq_right absent]
      exact congrFun agree ⟨v, member⟩
    · have member : v ∈ irrelevant :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => relevant (mem_relevantVertices.mp h)⟩
      exact ite_eq_left member
  rw [← same]
  exact (preserve irrelevant
    (fun v member hv => (Finset.mem_sdiff.mp member).2 (mem_relevantVertices.mpr hv))).symm

variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable (reference : Valuation Value) (bidirected : V → V → Prop)

local notation "Basis" => ControlledCumulantMap.Basis (graph := graph) reference
local notation "Coordinate" => Label (Connected bidirected) Basis
local notation "Poly" => MvPolynomial Coordinate ℝ

theorem eval_meanSpecialize_at_deterministic (tables : ResponseState Value graph) (p : Poly) :
    eval (deterministicCoordinates reference bidirected tables) (meanSpecialize p) =
      eval (deterministicCoordinates reference bidirected tables) p := by
  let point := deterministicCoordinates reference bidirected tables
  have same : (aeval point).comp meanSpecialize = aeval point := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply, meanSpecialize_X]
    by_cases one : i.1.val.card = 1
    · rw [ite_eq_left one]
    · have positive := Finset.card_pos.mpr i.1.property.1
      have many : 1 < i.1.val.card := by omega
      rw [ite_eq_right one, map_zero, aeval_X]
      exact (deterministicCoordinates_zero_of_many reference bidirected tables i many).symm
  exact AlgHom.congr_fun same p

theorem specialized_event_ne_zero (event : ResponseState Value graph → Prop)
    (nonempty : ∃ tables, event tables) :
    meanSpecialize (eventPolynomial reference bidirected event) ≠ 0 := by
  classical
  obtain ⟨tables, accepted⟩ := nonempty
  intro zero
  have value := eval_meanSpecialize_at_deterministic reference bidirected tables
    (eventPolynomial reference bidirected event)
  rw [zero, map_zero, eval_eventPolynomial_at_deterministic, ite_eq_left accepted] at value
  exact zero_ne_one value

theorem relevant_has_specialized_coordinate (event : ResponseState Value graph → Prop)
    {v : V} (relevant : Relevant event v) :
    ∃ i ∈ (meanSpecialize (eventPolynomial reference bidirected event)).vars, v ∈ vertices i := by
  classical
  obtain ⟨first, second, agree, accepted, rejected⟩ := relevant
  let p := eventPolynomial reference bidirected event
  by_contra none
  have equal : eval (deterministicCoordinates reference bidirected first) (meanSpecialize p) =
      eval (deterministicCoordinates reference bidirected second) (meanSpecialize p) := by
    apply eval₂_congr
    intro label exponent positive nonzero
    have used : label ∈ (meanSpecialize p).vars :=
      (mem_vars_iff_mem_support label).mpr ⟨exponent, mem_support_iff.mpr nonzero, positive⟩
    have absent : v ∉ vertices label := fun inside => none ⟨label, used, inside⟩
    apply deterministicCoordinates_eq_of_block_agreement reference bidirected first second label
    intro w hw
    exact agree w (fun same => absent (same ▸ hw))
  rw [eval_meanSpecialize_at_deterministic, eval_meanSpecialize_at_deterministic,
    eval_eventPolynomial_at_deterministic, eval_eventPolynomial_at_deterministic,
    ite_eq_left accepted, ite_eq_right rejected] at equal
  exact one_ne_zero equal

theorem restricted_scope (active : Finset V) (event : ResponseSubtuple Value graph active → Prop)
    {i : Coordinate} (used : i ∈ (restrictedEventPolynomial reference bidirected active event).vars) :
    vertices i ⊆ active := by
  classical
  unfold restrictedEventPolynomial at used
  obtain ⟨tables, _, inTerm⟩ := Finset.mem_biUnion.mp (vars_sum_subset Finset.univ _ used)
  by_cases accepted : event tables
  · rw [ite_eq_left accepted] at inTerm
    exact scope_subset_active (tableCoefficient reference) active tables inTerm
  · simp [accepted] at inTerm

omit [Fintype V] [∀ v, Fintype (ResponseTable Value graph v)]
    [∀ v, DecidableEq (ResponseTable Value graph v)] in
theorem degree_eq_zero_of_no_coordinate (p : Poly) (v : V)
    (noCoordinate : ∀ i ∈ p.vars, v ∉ vertices i) :
    p.weightedTotalDegree (argumentWeight vertices v) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply (degree_le_iff _ _ _).mpr
  intro exponent present
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine le_of_eq (Finset.sum_eq_zero ?_)
  intro i member
  have absent := noCoordinate i ((mem_vars_iff_mem_support i).mpr ⟨exponent, present, member⟩)
  simp [argumentWeight, absent]

variable [∀ v, Fintype (Value v)]
variable (symmetric : ∀ v w, bidirected v w → bidirected w v)
variable (at_least_two : ∀ v, 1 < Fintype.card (Value v))

include symmetric at_least_two in
theorem event_scope_subset_relevant (event : ResponseState Value graph → Prop)
    {i : Coordinate} (used : i ∈ (eventPolynomial reference bidirected event).vars) :
    vertices i ⊆ relevantVertices event := by
  obtain ⟨marginal, equality⟩ := eventPolynomial_eq_marginal_of_dependency reference
    symmetric at_least_two (relevantVertices event) event (depends_on_relevant_vertices event)
  rw [equality] at used
  exact restricted_scope reference bidirected _ marginal used

include symmetric at_least_two in
theorem event_degree_eq_specialized_degree (event : ResponseState Value graph → Prop) (v : V) :
    (meanSpecialize (eventPolynomial reference bidirected event)).weightedTotalDegree
        (argumentWeight vertices v) =
      (eventPolynomial reference bidirected event).weightedTotalDegree (argumentWeight vertices v) := by
  have leOriginal := degree_zeroSpecialize_le (fun i : Coordinate => i.1.val.card = 1)
    (argumentWeight vertices v) (eventPolynomial reference bidirected event)
  change (meanSpecialize (eventPolynomial reference bidirected event)).weightedTotalDegree
    (argumentWeight vertices v) ≤ _ at leOriginal
  have upper := eventPolynomial_degree reference bidirected event v
  by_cases relevant : Relevant event v
  · obtain ⟨i, used, member⟩ := relevant_has_specialized_coordinate reference bidirected event relevant
    have positive := positive_degree_of_variable vertices v used member
    omega
  · have zeroDegree := degree_eq_zero_of_no_coordinate reference bidirected
      (eventPolynomial reference bidirected event) v (fun i used member =>
        relevant (mem_relevantVertices.mp
          (event_scope_subset_relevant reference bidirected symmetric at_least_two event used member)))
    omega

include symmetric at_least_two in
theorem factor_degrees_preserved_at_vertex (event : ResponseState Value graph → Prop)
    (nonempty : ∃ tables, event tables) {p q : Poly}
    (factors : eventPolynomial reference bidirected event = p * q) (v : V) :
    (meanSpecialize p).weightedTotalDegree (argumentWeight vertices v) =
      p.weightedTotalDegree (argumentWeight vertices v) ∧
    (meanSpecialize q).weightedTotalDegree (argumentWeight vertices v) =
      q.weightedTotalDegree (argumentWeight vertices v) := by
  have nonzero := specialized_event_ne_zero reference bidirected event nonempty
  have preserved := event_degree_eq_specialized_degree reference bidirected symmetric at_least_two event v
  rw [factors] at nonzero preserved
  exact factor_degrees_preserved _ _ p q nonzero preserved

#print axioms depends_on_relevant_vertices
#print axioms relevant_has_specialized_coordinate
#print axioms event_scope_subset_relevant
#print axioms event_degree_eq_specialized_degree
#print axioms factor_degrees_preserved_at_vertex

end CtfLean.ResponseEventRelevance
