import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CartesianPartitions
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RestrictedResponseEventPolynomials

/-! Project an event onto its Cartesian blocks and multiply their actual
response-event polynomials when the blocks are nonadjacent. -/

namespace CtfLean.IndependentResponseFactors

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open CombinatorialCumulants CompleteMomentLabels EvidenceCumulants EvidenceMixedMoments
open FiniteObservableMoments ResponseEventPolynomials RestrictedResponseEventPolynomials
open scoped BigOperators

variable {V : Type} [DecidableEq V]
variable {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}

/-- The projection of a full response event onto the variables in one block. -/
def projectedEvent (event : ResponseState Value graph → Prop) (block : Finset V)
    (tables : ResponseSubtuple Value graph block) : Prop :=
  ∃ original, event original ∧ restrictTables block original = tables

theorem mass_product_of_nonadjacent {State : Type} (model : LocalModel Value State graph)
    (law : FiniteLaw State ℝ) (compatible : TermDAGEvaluation.Compatible model law bidirected)
    (blocks : Finset (Finset V))
    (events : (block : Finset V) → ResponseSubtuple Value graph block → Prop)
    (separated : ∀ block ∈ blocks, ∀ other ∈ blocks, block ≠ other →
      Nonadjacent bidirected (fun v => v ∈ block) (fun v => v ∈ other)) :
    mass law (fun state => ∀ block ∈ blocks,
      events block (restrictTables block (responseState model.toModel state))) =
      ∏ block ∈ blocks, mass law (fun state =>
        events block (restrictTables block (responseState model.toModel state))) := by
  classical
  induction blocks using Finset.induction_on with
  | empty =>
    have emptyEvent : (fun state => ∀ block ∈ (∅ : Finset (Finset V)),
        events block (restrictTables block (responseState model.toModel state))) =
        fun _ => True := by
      funext state
      simp
    rw [emptyEvent, Finset.prod_empty]
    exact (FiniteEventSums.finiteProbability law).total
  | @insert block tail outside ih =>
    let unionTail (v : V) : Prop := ∃ other ∈ tail, v ∈ other
    have between (other : Finset V) (member : other ∈ tail) :
        Nonadjacent bidirected (fun v => v ∈ block) (fun v => v ∈ other) :=
      separated block (Finset.mem_insert_self _ _) other (Finset.mem_insert_of_mem member)
        (fun eq => outside (eq.symm ▸ member))
    have apart : Nonadjacent bidirected (fun v => v ∈ block) unionTail := by
      constructor
      · rintro v inBlock ⟨other, member, inOther⟩
        exact (between other member).1 v inBlock inOther
      · rintro v w inBlock ⟨other, member, inOther⟩
        exact (between other member).2 v w inBlock inOther
    let first (coordinates : (v : ↥block) → model.Local v.val) : Prop :=
      events block (fun v => model.mechanism v.val (coordinates v))
    let rest (coordinates : (v : Subtype unionTail) → model.Local v.val) : Prop :=
      ∀ other (member : other ∈ tail), events other (fun v =>
        model.mechanism v.val (coordinates ⟨v.val, ⟨other, member, v.property⟩⟩))
    have split :
        (fun state => ∀ other ∈ insert block tail,
          events other (restrictTables other (responseState model.toModel state))) =
        (fun state => first (model.stateBlock (fun v => v ∈ block) state) ∧
          rest (model.stateBlock unionTail state)) := by
      funext state
      apply propext
      constructor
      · intro holds
        exact ⟨holds block (Finset.mem_insert_self _ _),
          fun other member => holds other (Finset.mem_insert_of_mem member)⟩
      · rintro ⟨here, later⟩ other member
        rcases Finset.mem_insert.mp member with rfl | inTail
        · exact here
        · exact later other inTail
    rw [split, compatible _ _ apart first rest, Finset.prod_insert outside]
    change _ * mass law (fun state => ∀ other ∈ tail,
      events other (restrictTables other (responseState model.toModel state))) = _
    rw [ih (fun a ha b hb distinct => separated a (Finset.mem_insert_of_mem ha)
      b (Finset.mem_insert_of_mem hb) distinct)]
    rfl

variable [Fintype V] [∀ v, Fintype (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

/-- The product identity for a full response event equal to the intersection
of its projections onto pairwise nonadjacent blocks. -/
theorem eventPolynomial_eq_product_of_projections (reference : Valuation Value)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (event : ResponseState Value graph → Prop) (blocks : Finset (Finset V))
    (projects : ∀ tables, event tables ↔ ∀ block ∈ blocks,
      projectedEvent event block (restrictTables block tables))
    (separated : ∀ block ∈ blocks, ∀ other ∈ blocks, block ≠ other →
      Nonadjacent bidirected (fun v => v ∈ block) (fun v => v ∈ other)) :
    eventPolynomial reference bidirected event =
      ∏ block ∈ blocks, restrictedEventPolynomial reference bidirected block (projectedEvent event block) := by
  classical
  let : ∀ v, Nonempty (Value v) := fun v => ⟨reference v⟩
  obtain ⟨region, regionOpen, zeroMember, realizes⟩ :=
    open_uniform_cumulants (graph := graph) bidirected symmetric at_least_two (fun v _ => reference v)
  apply OpenRatio.polynomials_eq_of_eval_eq_on_open ⟨0, zeroMember⟩ regionOpen
  intro theta member
  obtain ⟨model, finite, _, eqCoords⟩ := realizes theta member
  let := finite
  have has := cumulants_spec (centeredMoment bidirected model
    (fun v => UniformCenteredBasis.primal (fun _ => reference v)))
  rw [eqCoords] at has
  rw [← event_mass_eq_eval reference model theta has, map_prod]
  have eventEq : (fun state => event (responseState model.mechanism.toModel state)) =
      (fun state => ∀ block ∈ blocks, projectedEvent event block
        (restrictTables block (responseState model.mechanism.toModel state))) :=
    funext fun state => propext (projects (responseState model.mechanism.toModel state))
  rw [eventEq, mass_product_of_nonadjacent model.mechanism model.law model.independent
    blocks (projectedEvent event) separated]
  apply Finset.prod_congr rfl
  intro block _
  exact restricted_event_mass_eq_eval reference model.mechanism.toModel model.law theta has block _

/-- If a partition of the active coordinates is Cartesian, the full
polynomial factors into the actual projected event polynomials whenever
its blocks have no cross-block bidirected edges. -/
theorem eventPolynomial_eq_product_of_cartesian (reference : Valuation Value)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (event : ResponseState Value graph → Prop) {active : Finset V}
    (partition : Finpartition active)
    (depends : ∀ first second, restrictTables active first = restrictTables active second →
      (event first ↔ event second))
    (cartesian : CartesianPartitions.Cartesian (fun row : ResponseSubtuple Value graph active =>
      projectedEvent event active row) partition)
    (noCross : ∀ block ∈ partition.parts, ∀ other ∈ partition.parts, block ≠ other →
      ∀ x ∈ block, ∀ y ∈ other, ¬ bidirected x y) :
    eventPolynomial reference bidirected event =
      ∏ block ∈ partition.parts,
        restrictedEventPolynomial reference bidirected block (projectedEvent event block) := by
  have separated (block : Finset V) (inPartition : block ∈ partition.parts)
      (other : Finset V) (otherInPartition : other ∈ partition.parts) (distinct : block ≠ other) :
      Nonadjacent bidirected (fun v => v ∈ block) (fun v => v ∈ other) := by
    have disjoint : Disjoint block other := partition.disjoint inPartition otherInPartition distinct
    exact ⟨fun _ here there => Finset.disjoint_left.mp disjoint here there, fun x y here there =>
      ⟨noCross block inPartition other otherInPartition distinct x here y there,
        fun reverse => noCross block inPartition other otherInPartition distinct x here y there
          (symmetric y x reverse)⟩⟩
  apply eventPolynomial_eq_product_of_projections reference symmetric at_least_two
    event partition.parts _ separated
  intro tables
  constructor
  · intro member block _
    exact ⟨tables, member, rfl⟩
  · intro projects
    have recombine := (cartesian (restrictTables active tables)).mpr ?_
    · obtain ⟨original, member, same⟩ := recombine
      exact (depends original tables same).mp member
    · intro block inPartition
      obtain ⟨original, member, same⟩ := projects block inPartition
      refine ⟨restrictTables active original, ⟨original, member, rfl⟩, ?_⟩
      intro v inBlock
      exact (congrFun same ⟨v.val, inBlock⟩).symm

#print axioms eventPolynomial_eq_product_of_projections
#print axioms eventPolynomial_eq_product_of_cartesian

end CtfLean.IndependentResponseFactors
