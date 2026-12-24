import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredScreenedNestedEquality
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ReachableAridClosures

/-! The screened nested-model equality with the arid graphical
reduction discharged using reachable closures. -/

namespace CtfLean.CoveredScreenedWithCanonicalArid

open WorldTerms FiniteExogenous
open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open LEGMarkSelection LEGMarkSchedule MAGMarkExtension FiniteProjectionCover
open CoveredMarkLegitimacy CoveredReversalBow CoveredReversalPair CoveredTwoBows
open CoveredActualObservationModels CoveredScreenedNestedEquality ReachableAridClosures

universe v u
variable {V : Type} {Value : V → Type v}

structure NestedSemantics (nested : Diagram V → Table Value → Prop) : Prop where
  positive : ∀ diagram table, nested diagram table → ∀ cell, 0 < table cell
  scmSound : ∀ diagram table, (∀ cell, 0 < table cell) →
    ActualFiniteObservation Value ℝ diagram table → nested diagram table
  respectsMarks : ∀ source target, SameMarkedEdges source target → ∀ table,
    nested source table ↔ nested target table
  aridTheorem : ∀ diagram (finite : Enumerated V), Acyclic diagram →
    (∀ x, ¬ Spouses diagram x x) → ∀ table,
      nested diagram table ↔ nested (maximalArid diagram finite) table

/-- Only the statistical equality of nested models under arid
projection is required. Exact equality of the arid and MAG marks is
a theorem of the finite fixing construction. -/
theorem nested_model_of_a_diagram_containing_its_MAG
    {diagram target : Diagram V} {nested : Diagram V → Table Value → Prop}
    (theory : NestedSemantics nested) (finite : Enumerated V)
    (acyclic : Acyclic diagram) (loopless : ∀ x, ¬ Spouses diagram x x)
    (mag : BaseMAG target) (projects : ProjectsTo diagram target) (contains : Includes target diagram)
    (table : Table Value) : nested diagram table ↔ nested target table :=
  (theory.aridTheorem diagram finite acyclic loopless table).trans
    (theory.respectsMarks _ _
      (maximal_arid_projection_matches_contained_MAG finite acyclic loopless mag projects contains) table)

variable {g : Diagram V} {a b : V}
variable {PlusCoordinate MidCoordinate MinusCoordinate : Type u}
variable [Finite PlusCoordinate] [Finite MidCoordinate] [Finite MinusCoordinate]

theorem screened_nested_equivalence
    (mag : BaseMAG g) (covered : CoveredDirectedEdge g a b)
    (reverseMAG : BaseMAG (reverseCoveredArrow g a b)) (finite : Enumerated V)
    (nested : Diagram V → Table Value → Prop) (theory : NestedSemantics nested)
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
  obtain ⟨nMAG, eqPlus, eqMinus⟩ := covered_reversal_shares_intermediate_MAG mag covered reverseMAG
  let intermediate := markChanged g a b
  have noLoops : ∀ x, ¬ Spouses intermediate x x :=
    fun x pair => (nMAG.ancestral x x pair).1 (.refl x)
  have pair : Spouses intermediate a b := .inl (.inr ⟨rfl, rfl⟩)
  have oppositePair : Spouses intermediate b a := pair.elim Or.inr Or.inl
  obtain ⟨plusAcyclic, plusProjection, plusIncludes⟩ := covered_bow_projects_back mag covered
  obtain ⟨minusAcyclic, minusProjection, minusIncludes⟩ := common_intermediate_bow_projects_to_reverse mag covered reverseMAG
  have fromIntermediate {target : Diagram V} {tail head : V} (paired : Spouses intermediate tail head)
      (targetMAG : BaseMAG target) (bowAcyclic : Acyclic (addDirected intermediate tail head))
      (projects : ProjectsTo (addDirected intermediate tail head) target)
      (includes : Includes target (addDirected intermediate tail head)) :
      ∀ table, nested intermediate table → ActualFiniteObservation Value ℝ intermediate table → nested target table := by
    intro table observed source
    have realises := actual_observation_transfers_to_bow nMAG paired source
    have asNested := theory.scmSound _ table (theory.positive _ table observed) realises
    exact (nested_model_of_a_diagram_containing_its_MAG theory finite bowAcyclic noLoops targetMAG projects includes table).mp
      asNested
  refine ⟨nMAG, eqPlus, eqMinus, ?_, ?_⟩
  · funext table
    apply propext
    constructor
    · exact actual_table_transfer_gives_nested_containment plusChart plusToMid
        (fun observed source realised =>
          theory.scmSound _ observed (theory.positive _ observed source)
            (forward_actual_observation_transfers mag covered finite realised)) table
    · exact actual_table_transfer_gives_nested_containment midChart midToPlus
        (fromIntermediate pair mag plusAcyclic plusProjection plusIncludes) table
  · funext table
    apply propext
    constructor
    · exact actual_table_transfer_gives_nested_containment midChart midToMinus
        (fromIntermediate oppositePair reverseMAG minusAcyclic minusProjection minusIncludes) table
    · exact actual_table_transfer_gives_nested_containment minusChart minusToMid
        (fun observed source realised =>
          theory.scmSound _ observed (theory.positive _ observed source)
            (reversed_actual_observation_transfers mag covered reverseMAG finite realised)) table

#print axioms nested_model_of_a_diagram_containing_its_MAG
#print axioms screened_nested_equivalence

end CtfLean.CoveredScreenedWithCanonicalArid
