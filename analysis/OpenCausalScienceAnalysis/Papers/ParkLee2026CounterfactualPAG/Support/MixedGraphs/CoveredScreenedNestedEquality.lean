import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredTwoBows
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGRationalAgreement

/-! Compose the checked covered-edge SCM transfers and rational
evaluation with the remaining graph-specific nested-model inputs. -/

namespace CtfLean.CoveredScreenedNestedEquality

open WorldTerms FiniteExogenous
open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open LEGMarkSelection MAGMarkExtension FiniteProjectionCover
open CoveredMarkLegitimacy CoveredReversalBow CoveredReversalPair CoveredTwoBows
open CoveredActualObservationModels PAGRationalAgreement

universe v u
variable {V : Type} {Value : V → Type v}

abbrev Table (Value : V → Type v) := Valuation Value → ℝ

structure LocallyRealizedChart (source : Diagram V) (positiveNested : Table Value → Prop)
    (Coordinate : Type u) where
  chart : Reconstruction (Valuation Value) Coordinate
  covers : ∀ table, positiveNested table → ∃ point, reconstruct chart point = table
  region : Set (Coordinate → ℝ)
  nonempty : region.Nonempty
  openRegion : IsOpen region
  localSCMs : ∀ point ∈ region,
    positiveNested (reconstruct chart point) ∧
      ActualFiniteObservation Value ℝ source (reconstruct chart point)

structure RelativeRationalCriterion (source target : Table Value → Prop) where
  Constraint : Type
  left : Constraint → Expression (Valuation Value)
  right : Constraint → Expression (Valuation Value)
  defined : ∀ table, source table → ∀ index, Defined table (left index) ∧ Defined table (right index)
  characterizes : ∀ table, source table →
    (target table ↔ ∀ index, evaluate table (left index) = evaluate table (right index))

/-- This interface does not assume a desired containment. It supplies
only the reconstruction and defining identities for the two sets. -/
theorem actual_table_transfer_gives_nested_containment {diagram : Diagram V} {Coordinate : Type u}
    [Finite Coordinate] {source target : Table Value → Prop}
    (chart : LocallyRealizedChart diagram source Coordinate)
    (criterion : RelativeRationalCriterion source target)
    (actualSound : ∀ table, source table → ActualFiniteObservation Value ℝ diagram table → target table) :
    ∀ table, source table → target table := by
  intro table present
  exact observational_nested_containment chart.chart source target
    (fun table => source table ∧ ActualFiniteObservation Value ℝ diagram table)
    chart.covers chart.region chart.nonempty chart.openRegion
    (fun point inside => let values := chart.localSCMs point inside; ⟨values.1, values⟩)
    criterion.left criterion.right criterion.defined criterion.characterizes
    (fun table actual => actualSound table actual.1 actual.2) table present

/-- The nested-model assumptions for the composition. Arid completion is
stated for a diagram containing its projected MAG, as in the source
lemma. SCM soundness refers only to positive actual tables. -/
structure NestedModelInputs (nested : Diagram V → Table Value → Prop) : Prop where
  positiveCells : ∀ diagram table, nested diagram table → ∀ cell, 0 < table cell
  sound : ∀ diagram table, (∀ cell, 0 < table cell) → ActualFiniteObservation Value ℝ diagram table →
    nested diagram table
  aridCompletion : ∀ diagram target, Acyclic diagram → BaseMAG target →
    ProjectsTo diagram target → Includes target diagram → ∀ table, nested diagram table ↔ nested target table

variable {g : Diagram V} {a b : V}
variable {PlusCoordinate MidCoordinate MinusCoordinate : Type u}
variable [Finite PlusCoordinate] [Finite MidCoordinate] [Finite MinusCoordinate]

/-- Both covered orientations have the same positive nested model as
their common intermediate spouse MAG under the named model interfaces. -/
theorem screened_nested_equivalence
    (mag : BaseMAG g) (covered : CoveredDirectedEdge g a b)
    (reverseMAG : BaseMAG (reverseCoveredArrow g a b)) (finite : Enumerated V)
    (nested : Diagram V → Table Value → Prop) (theory : NestedModelInputs nested)
    (plusChart : LocallyRealizedChart g (nested g) PlusCoordinate)
    (midChart : LocallyRealizedChart (markChanged g a b) (nested (markChanged g a b)) MidCoordinate)
    (minusChart : LocallyRealizedChart (reverseCoveredArrow g a b) (nested (reverseCoveredArrow g a b)) MinusCoordinate)
    (plusToMid : RelativeRationalCriterion (nested g) (nested (markChanged g a b)))
    (midToPlus : RelativeRationalCriterion (nested (markChanged g a b)) (nested g))
    (minusToMid : RelativeRationalCriterion (nested (reverseCoveredArrow g a b)) (nested (markChanged g a b)))
    (midToMinus : RelativeRationalCriterion (nested (markChanged g a b)) (nested (reverseCoveredArrow g a b))) :
    let intermediate := markChanged g a b
    BaseMAG intermediate ∧ MarkovEquivalent g intermediate ∧
      MarkovEquivalent (reverseCoveredArrow g a b) intermediate ∧
      nested g = nested intermediate ∧ nested intermediate = nested (reverseCoveredArrow g a b) := by
  obtain ⟨intermediateMAG, eqPlus, eqMinus⟩ := covered_reversal_shares_intermediate_MAG mag covered reverseMAG
  let intermediate := markChanged g a b
  have pair : Spouses intermediate a b := .inl (.inr ⟨rfl, rfl⟩)
  have reversePair : Spouses intermediate b a := pair.elim Or.inr Or.inl
  obtain ⟨plusAcyclic, plusProject, plusContained⟩ := covered_bow_projects_back mag covered
  obtain ⟨minusAcyclic, minusProject, minusContained⟩ :=
    common_intermediate_bow_projects_to_reverse mag covered reverseMAG
  refine ⟨intermediateMAG, eqPlus, eqMinus, ?_, ?_⟩
  · funext table
    apply propext
    constructor
    · exact actual_table_transfer_gives_nested_containment plusChart plusToMid
        (fun observed source compatible =>
          theory.sound intermediate observed (theory.positiveCells g observed source)
            (forward_actual_observation_transfers mag covered finite compatible)) table
    · exact actual_table_transfer_gives_nested_containment midChart midToPlus
        (fun observed source compatible =>
          (theory.aridCompletion (addDirected intermediate a b) g plusAcyclic mag plusProject plusContained observed).mp
            (theory.sound (addDirected intermediate a b) observed (theory.positiveCells intermediate observed source)
              (actual_observation_transfers_to_bow intermediateMAG pair compatible))) table
  · funext table
    apply propext
    constructor
    · exact actual_table_transfer_gives_nested_containment midChart midToMinus
        (fun observed source compatible =>
          (theory.aridCompletion (addDirected intermediate b a) (reverseCoveredArrow g a b)
            minusAcyclic reverseMAG minusProject minusContained observed).mp
            (theory.sound (addDirected intermediate b a) observed (theory.positiveCells intermediate observed source)
              (actual_observation_transfers_to_bow intermediateMAG reversePair compatible))) table
    · exact actual_table_transfer_gives_nested_containment minusChart minusToMid
        (fun observed source compatible =>
          theory.sound intermediate observed (theory.positiveCells (reverseCoveredArrow g a b) observed source)
            (reversed_actual_observation_transfers mag covered reverseMAG finite compatible)) table

#print axioms actual_table_transfer_gives_nested_containment
#print axioms screened_nested_equivalence

end CtfLean.CoveredScreenedNestedEquality
