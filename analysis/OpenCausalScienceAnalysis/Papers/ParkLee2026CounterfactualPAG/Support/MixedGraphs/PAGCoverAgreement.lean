import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGInactiveCompletion
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredScreenedWithCanonicalArid

/-! Agreement of successful observational expressions inside one MAG and
across a covered reversal. The statistical nested-model assumptions are
listed separately from the diagram constructions. -/

namespace CtfLean.PAGCoverAgreement

open WorldTerms FiniteExogenous BowDownward LatentProjection MaximalProjectionCompletion
open LEGMarkSelection MAGMarkExtension FiniteProjectionCover LEGResponseRepresentation
open CoveredMarkLegitimacy CoveredReversalPair CoveredActualObservationModels
open CoveredScreenedNestedEquality CoveredScreenedWithCanonicalArid PAGRationalAgreement
open PAGCoverMembers PAGInactiveCompletion

universe v u
variable {V : Type} {Value : V → Type v} {n : Nat}
variable {nested : Diagram V → Table Value → Prop}
variable {plan : WorldPlan Value n} {atoms : List (WorldAtom Value n)}

abbrev CoverMember (mag : Diagram V) := Subtype (MaximalCompatible (CompatibleWith mag))

structure SuccessfulExpression (nested : Diagram V → Table Value → Prop) (diagram : Diagram V)
    (plan : WorldPlan Value n) (atoms : List (WorldAtom Value n)) where
  expression : Expression (Valuation Value)
  defined : ∀ table, nested diagram table → Defined table expression
  sound : ∀ model : FiniteDirectSCM Value ℝ diagram,
    (∀ cell, 0 < observedTable model cell) →
      evaluate (observedTable model) expression = worldProbability model plan atoms

structure MAGChartInputs (nested : Diagram V → Table Value → Prop) where
  Coordinate : Diagram V → Type u
  finite : ∀ diagram, BaseMAG diagram → Finite (Coordinate diagram)
  charts : ∀ diagram, BaseMAG diagram → LocallyRealizedChart diagram (nested diagram) (Coordinate diagram)
  criteria : ∀ source target, BaseMAG source → BaseMAG target →
    RelativeRationalCriterion (nested source) (nested target)

abbrev FormulasOver (nested : Diagram V → Table Value → Prop) (mag : Diagram V)
    (plan : WorldPlan Value n) (atoms : List (WorldAtom Value n)) :=
  (member : CoverMember mag) → SuccessfulExpression nested member.val plan atoms

/-- The nested-model statements used on cover members and along
covered reversals. -/
structure CoverNestedFacts (nested : Diagram V → Table Value → Prop) : Prop where
  positive : ∀ diagram table, nested diagram table → ∀ cell, 0 < table cell
  scmSound : ∀ diagram table, (∀ cell, 0 < table cell) →
    ActualFiniteObservation Value ℝ diagram table → nested diagram table
  memberModel : ∀ {mag}, BaseMAG mag → ∀ member : CoverMember mag,
    nested member.val = nested mag
  screenedModel : ∀ {g a b}, BaseMAG g → CoveredDirectedEdge g a b →
    BaseMAG (reverseCoveredArrow g a b) →
    nested g = nested (markChanged g a b) ∧
    nested (markChanged g a b) = nested (reverseCoveredArrow g a b)

/-- A source chart shared by two acyclic superdiagrams transfers agreement
of their sound expressions from actual common response models. -/
theorem expressions_agree_above_common_diagram_of_positive {source left right : Diagram V} {Coordinate : Type u}
    [Finite Coordinate] (finite : Enumerated V)
    (positiveCells : ∀ diagram table, nested diagram table → ∀ cell, 0 < table cell)
    (chart : LocallyRealizedChart source (nested source) Coordinate)
    (leftAcyclic : Acyclic left) (rightAcyclic : Acyclic right)
    (leftIncludes : Includes source left) (rightIncludes : Includes source right)
    (leftNested : nested source = nested left) (rightNested : nested source = nested right)
    (first : SuccessfulExpression nested left plan atoms)
    (second : SuccessfulExpression nested right plan atoms)
    (table : Table Value) (positive : nested source table) :
    evaluate table first.expression = evaluate table second.expression := by
  refine observational_rational_equality chart.chart (nested source)
    (fun table => nested source table ∧ ActualFiniteObservation Value ℝ source table)
    chart.covers chart.region chart.nonempty chart.openRegion ?_ first.expression second.expression
    ?_ ?_ table positive
  · intro point inside
    obtain ⟨known, actual⟩ := chart.localSCMs point inside
    exact ⟨known, known, actual⟩
  · intro observed present
    exact ⟨first.defined observed (leftNested ▸ present), second.defined observed (rightNested ▸ present)⟩
  · rintro observed ⟨present, original, rfl⟩
    obtain ⟨leftModel, leftObs, leftProb⟩ := inactive_parent_extension original leftIncludes finite leftAcyclic
    obtain ⟨rightModel, rightObs, rightProb⟩ := inactive_parent_extension original rightIncludes finite rightAcyclic
    have originalPositive := positiveCells source (observedTable original) present
    have leftPositive : ∀ cell, 0 < observedTable leftModel cell := leftObs.symm ▸ originalPositive
    have rightPositive : ∀ cell, 0 < observedTable rightModel cell := rightObs.symm ▸ originalPositive
    calc
      _ = worldProbability leftModel plan atoms := by
        simpa only [leftObs] using first.sound leftModel leftPositive
      _ = worldProbability original plan atoms := leftProb n plan atoms
      _ = worldProbability rightModel plan atoms := (rightProb n plan atoms).symm
      _ = _ := by simpa only [rightObs] using (second.sound rightModel rightPositive).symm

theorem expressions_agree_above_common_diagram {source left right : Diagram V} {Coordinate : Type u}
    [Finite Coordinate] (finite : Enumerated V) (theory : NestedSemantics nested)
    (chart : LocallyRealizedChart source (nested source) Coordinate)
    (leftAcyclic : Acyclic left) (rightAcyclic : Acyclic right)
    (leftIncludes : Includes source left) (rightIncludes : Includes source right)
    (leftNested : nested source = nested left) (rightNested : nested source = nested right)
    (first : SuccessfulExpression nested left plan atoms)
    (second : SuccessfulExpression nested right plan atoms)
    (table : Table Value) (positive : nested source table) :
    evaluate table first.expression = evaluate table second.expression :=
  expressions_agree_above_common_diagram_of_positive finite theory.positive chart leftAcyclic rightAcyclic
    leftIncludes rightIncludes leftNested rightNested first second table positive

theorem member_nested_model {mag : Diagram V} (finite : Enumerated V)
    (theory : NestedSemantics nested) (base : BaseMAG mag) (member : CoverMember mag) :
    nested member.val = nested mag := by
  funext table
  apply propext
  exact nested_model_of_a_diagram_containing_its_MAG theory finite member.property.1.acyclic
    (compatible_spouses_loopless member.property.1) base member.property.1.projects
    (maximal_contains_MAG member.property) table

theorem cover_nested_facts_of_arid (finite : Enumerated V)
    (theory : NestedSemantics nested) (inputs : MAGChartInputs.{v,u} nested) : CoverNestedFacts nested where
  positive := theory.positive
  scmSound := theory.scmSound
  memberModel base member := member_nested_model finite theory base member
  screenedModel {g a b} base covered reversed := by
    let reverse := reverseCoveredArrow g a b
    let intermediate := markChanged g a b
    have intermediateMAG := (covered_reversal_shares_intermediate_MAG base covered reversed).1
    let _ := inputs.finite g base
    let _ := inputs.finite intermediate intermediateMAG
    let _ := inputs.finite reverse reversed
    exact (CoveredScreenedWithCanonicalArid.screened_nested_equivalence base covered reversed finite nested theory
      (inputs.charts g base) (inputs.charts intermediate intermediateMAG) (inputs.charts reverse reversed)
      (inputs.criteria g intermediate base intermediateMAG) (inputs.criteria intermediate g intermediateMAG base)
      (inputs.criteria reverse intermediate reversed intermediateMAG)
      (inputs.criteria intermediate reverse intermediateMAG reversed)).2.2.2

theorem expressions_agree_over_one_MAG_from_facts {mag : Diagram V} (finite : Enumerated V)
    (facts : CoverNestedFacts nested) (inputs : MAGChartInputs.{v,u} nested) (base : BaseMAG mag)
    (left right : CoverMember mag) (first : SuccessfulExpression nested left.val plan atoms)
    (second : SuccessfulExpression nested right.val plan atoms)
    (table : Table Value) (positive : nested mag table) :
    evaluate table first.expression = evaluate table second.expression := by
  let _ := inputs.finite mag base
  exact expressions_agree_above_common_diagram_of_positive finite facts.positive (inputs.charts mag base)
    left.property.1.acyclic right.property.1.acyclic (maximal_contains_MAG left.property)
    (maximal_contains_MAG right.property) (facts.memberModel base left).symm
    (facts.memberModel base right).symm first second table positive

theorem expressions_agree_over_one_MAG {mag : Diagram V} (finite : Enumerated V)
    (theory : NestedSemantics nested) (inputs : MAGChartInputs.{v,u} nested) (base : BaseMAG mag)
    (left right : CoverMember mag) (first : SuccessfulExpression nested left.val plan atoms)
    (second : SuccessfulExpression nested right.val plan atoms)
    (table : Table Value) (positive : nested mag table) :
    evaluate table first.expression = evaluate table second.expression :=
  expressions_agree_over_one_MAG_from_facts finite (cover_nested_facts_of_arid finite theory inputs)
    inputs base left right first second table positive

/-- Transfer agreement from the pair containing the intermediate spouse
MAG to all maximal candidates on both sides. -/
theorem expressions_agree_across_covered_reversal_from_facts {mag : Diagram V} {a b : V}
    (finite : Enumerated V) (facts : CoverNestedFacts nested) (inputs : MAGChartInputs.{v,u} nested)
    (base : BaseMAG mag) (covered : CoveredDirectedEdge mag a b)
    (reversed : BaseMAG (reverseCoveredArrow mag a b))
    (leftFormulas : FormulasOver nested mag plan atoms)
    (rightFormulas : FormulasOver nested (reverseCoveredArrow mag a b) plan atoms) :
    nested mag = nested (reverseCoveredArrow mag a b) ∧
      ∀ (left : CoverMember mag) (right : CoverMember (reverseCoveredArrow mag a b))
        (table : Table Value), nested mag table →
          evaluate table (leftFormulas left).expression = evaluate table (rightFormulas right).expression := by
  let reverse := reverseCoveredArrow mag a b
  let intermediate := markChanged mag a b
  have intermediateMAG := (covered_reversal_shares_intermediate_MAG base covered reversed).1
  let _ := inputs.finite intermediate intermediateMAG
  obtain ⟨plusModel, minusModel⟩ := facts.screenedModel base covered reversed
  have common : nested mag = nested reverse := plusModel.trans minusModel
  refine ⟨common, ?_⟩
  intro left right table positive
  obtain ⟨leftDiagram, rightDiagram, leftMax, leftIncludes, rightMax, rightIncludes⟩ :=
    covered_edge_has_maximal_completions finite base covered reversed
  let hasLeft : CoverMember mag := ⟨leftDiagram, leftMax⟩
  let hasRight : CoverMember reverse := ⟨rightDiagram, rightMax⟩
  have leftModel : nested intermediate = nested leftDiagram :=
    plusModel.symm.trans (facts.memberModel base hasLeft).symm
  have rightModel : nested intermediate = nested rightDiagram :=
    minusModel.trans (facts.memberModel reversed hasRight).symm
  calc
    _ = evaluate table (leftFormulas hasLeft).expression :=
      expressions_agree_over_one_MAG_from_facts finite facts inputs base left hasLeft _ _ table positive
    _ = evaluate table (rightFormulas hasRight).expression :=
      expressions_agree_above_common_diagram_of_positive finite facts.positive (inputs.charts intermediate intermediateMAG)
        leftMax.1.acyclic rightMax.1.acyclic leftIncludes rightIncludes leftModel rightModel
        (leftFormulas hasLeft) (rightFormulas hasRight) table (plusModel ▸ positive)
    _ = _ := expressions_agree_over_one_MAG_from_facts finite facts inputs reversed hasRight right _ _ table (common ▸ positive)

theorem expressions_agree_across_covered_reversal {mag : Diagram V} {a b : V}
    (finite : Enumerated V) (theory : NestedSemantics nested) (inputs : MAGChartInputs.{v,u} nested)
    (base : BaseMAG mag) (covered : CoveredDirectedEdge mag a b)
    (reversed : BaseMAG (reverseCoveredArrow mag a b))
    (leftFormulas : FormulasOver nested mag plan atoms)
    (rightFormulas : FormulasOver nested (reverseCoveredArrow mag a b) plan atoms) :
    nested mag = nested (reverseCoveredArrow mag a b) ∧
      ∀ (left : CoverMember mag) (right : CoverMember (reverseCoveredArrow mag a b))
        (table : Table Value), nested mag table →
          evaluate table (leftFormulas left).expression = evaluate table (rightFormulas right).expression :=
  expressions_agree_across_covered_reversal_from_facts finite (cover_nested_facts_of_arid finite theory inputs)
    inputs base covered reversed leftFormulas rightFormulas

#print axioms expressions_agree_over_one_MAG
#print axioms expressions_agree_across_covered_reversal

#print axioms expressions_agree_over_one_MAG_from_facts
#print axioms expressions_agree_across_covered_reversal_from_facts

end CtfLean.PAGCoverAgreement
