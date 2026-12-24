import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompletedRatioCriterion
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EventIrreducibility
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedFactorCancellation

/-! The graph-selected irreducible factors are probabilities of projected
events, also in the completed joint-cell coordinates. -/

namespace CtfLean.CompletedEventFactors

open WorldTerms FiniteExogenous CompleteMomentLabels
open CompleteControlledCoordinates CompletedSCMCoordinates ControlledTau
open DeterministicResponsePolynomials RestrictedResponseEventPolynomials
open EventFactorCoarsening BidirectedCartesianMerge EventIrreducibility
open ResponseEventPolynomials CompletedRatioCriterion NormalizedFactorCancellation
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

local notation "Event" => ResponseState Value graph → Prop
local notation "Coordinate" => CompleteKey (admissible := Connected bidirected) (graph := graph)

def liftProjection (event : Event) (block : Finset V) : Event :=
  fun tables => projectedEvent event block (restrictTables block tables)

theorem completed_projected_event_factors
    (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (event : Event) (nonempty : ∃ tables, event tables) :
    ∃ events : Multiset Event,
      fullEventPolynomial (bidirected := bidirected) reference different event =
        factorProduct (fullEventPolynomial (bidirected := bidirected) reference different) events ∧
      (∀ projected ∈ events, ∃ tables, projected tables) ∧
      ∀ projected ∈ events,
        Irreducible (fullEventPolynomial (bidirected := bidirected) reference different projected) := by
  classical
  let chart := completedPolynomialEquiv (admissible := Connected bidirected) (graph := graph)
    reference different (singletonBaseline (Value := Value))
  obtain ⟨finest, _, _, product, irreducible⟩ :=
    irreducible_response_event_factorization reference bidirected symmetric at_least_two event nonempty
  let blocks := (merge finest bidirected).parts
  have rawProjection (block : Finset V) :
      eventPolynomial reference bidirected (liftProjection event block) =
        projectionPolynomial reference bidirected event block :=
    eventPolynomial_eq_restricted reference symmetric at_least_two block (projectedEvent event block)
  have mappedProduct :
      chart (eventPolynomial reference bidirected event) =
        ∏ block ∈ blocks, fullEventPolynomial (bidirected := bidirected) reference different
          (liftProjection event block) := by
    rw [product, map_prod]
    apply Finset.prod_congr rfl
    intro block _
    exact congrArg chart (rawProjection block).symm
  refine ⟨blocks.val.map (liftProjection event), ?_, ?_, ?_⟩
  · change chart (eventPolynomial reference bidirected event) =
      ((blocks.val.map (liftProjection event)).map
        (fullEventPolynomial (bidirected := bidirected) reference different)).prod
    rw [Multiset.map_map]
    exact mappedProduct
  · intro projected member
    obtain ⟨block, _, rfl⟩ := Multiset.mem_map.mp member
    obtain ⟨tables, accepted⟩ := nonempty
    exact ⟨tables, tables, accepted, rfl⟩
  · intro projected member
    obtain ⟨block, listed, rfl⟩ := Multiset.mem_map.mp member
    change Irreducible (chart (eventPolynomial reference bidirected (liftProjection event block)))
    rw [rawProjection]
    exact (MulEquiv.irreducible_iff chart.toMulEquiv).mpr (irreducible block listed)

theorem projected_event_eq_of_associated_polynomials
    (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (first second : Event) (nonempty : ∃ tables, first tables)
    (associate : Associated (fullEventPolynomial (bidirected := bidirected) reference different first)
      (fullEventPolynomial (bidirected := bidirected) reference different second)) :
    first = second := by
  let chart := completedPolynomialEquiv (admissible := Connected bidirected) (graph := graph)
    reference different (singletonBaseline (Value := Value))
  obtain ⟨unit, pair⟩ := associate.symm
  let scalar := (unit : MvPolynomial (Coordinate reference) ℝ).coeff 0
  have noVariables : (unit : MvPolynomial (Coordinate reference) ℝ).vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i member
    have used := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp member
    have degree := MvPolynomial.degreeOf_mul_eq (n := i) (Units.ne_zero unit) (Units.ne_zero (unit⁻¹))
    rw [unit.mul_inv, MvPolynomial.degreeOf_one] at degree
    omega
  have constant : (unit : MvPolynomial (Coordinate reference) ℝ) = MvPolynomial.C scalar :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp noVariables
  have scalarImage : chart (MvPolynomial.C scalar) = MvPolynomial.C scalar := chart.commutes scalar
  have equality : eventPolynomial reference bidirected first =
      MvPolynomial.C scalar * eventPolynomial reference bidirected second := by
    apply chart.injective
    rw [map_mul, scalarImage]
    change fullEventPolynomial reference different first =
      MvPolynomial.C scalar * fullEventPolynomial reference different second
    rw [← pair, constant, mul_comm]
  have same := (equal_eventPolynomial_of_nonempty_scalar reference bidirected
    first second scalar nonempty equality).2
  exact funext fun tables => propext (same tables)

#print axioms completed_projected_event_factors
#print axioms projected_event_eq_of_associated_polynomials

end CtfLean.CompletedEventFactors
