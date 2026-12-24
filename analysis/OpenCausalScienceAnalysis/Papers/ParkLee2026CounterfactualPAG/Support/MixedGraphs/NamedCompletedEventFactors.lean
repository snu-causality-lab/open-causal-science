import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedNormalizedEventFactors
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FixedDomainEventCancellation

/-! Carry the instantiated symbolic factors into the completed
joint-cell polynomial coordinates used by fixed-domain cancellation. -/

namespace CtfLean.NamedCompletedEventFactors

open WorldTerms Congruence FiniteExogenous TaggedAlphabet
open NormalizedEventFactorization NamedNormalizedEventFactors TermEventPolynomials
open ComparisonCongruence (renameAtom)
open TermRatioSemantics (tableEvent)
open CompleteMomentLabels CompleteControlledCoordinates CompletedSCMCoordinates ControlledTau
open CompletedRatioCriterion FixedDomainEventCancellation
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Name Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable [∀ x, Fintype (Name x)] [∀ x, Fintype (Value x)] [∀ x, DecidableEq (Value x)]
variable [∀ x, Fintype (ResponseTable Value graph x)]
variable [∀ x, DecidableEq (ResponseTable Value graph x)]

theorem instantiated_completed_event_factorization
    (atoms : List (TermAtom Name graph)) (names : (x : V) → Name x → Value x)
    (reference : Valuation Value) (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (consistent : ¬ Inconsistent atoms) (injective : ∀ x, Function.Injective (names x))
    (room : ∀ x, namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card (Value x))
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (atLeastTwo : ∀ x, 1 < Fintype.card (Value x)) :
    EventFactorization (bidirected := bidirected) reference different
      (tableEvent (atoms.map (renameAtom names)))
      ((mergedComponents atoms bidirected).parts.val.map
        (fun block => tableEvent (instantiatedBlock atoms names block))) := by
  let blocks := (mergedComponents atoms bidirected).parts
  let event (block : Finset V) := tableEvent (instantiatedBlock atoms names block)
  let chart := completedPolynomialEquiv (admissible := Connected bidirected) (graph := graph)
    reference different (singletonBaseline (Value := Value))
  obtain ⟨product, each⟩ := renamed_normalized_event_irreducible_factorization atoms names
    bidirected reference consistent injective room symmetric atLeastTwo
  have mapped :
      chart (termEventPolynomial bidirected reference (atoms.map (renameAtom names))) =
        ∏ block ∈ blocks, fullEventPolynomial (bidirected := bidirected) reference different
          (event block) := by
    rw [product, map_prod]
    rfl
  constructor
  · change chart (termEventPolynomial bidirected reference (atoms.map (renameAtom names))) =
      ((blocks.val.map event).map (fullEventPolynomial (bidirected := bidirected) reference different)).prod
    rw [Multiset.map_map]
    exact mapped
  · intro factor member
    obtain ⟨block, listed, rfl⟩ := Multiset.mem_map.mp member
    exact (each block listed).2
  · intro factor member
    obtain ⟨block, listed, rfl⟩ := Multiset.mem_map.mp member
    change Irreducible (chart (termEventPolynomial bidirected reference (instantiatedBlock atoms names block)))
    exact (MulEquiv.irreducible_iff chart.toMulEquiv).mpr (each block listed).1

#print axioms instantiated_completed_event_factorization

end CtfLean.NamedCompletedEventFactors
