import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGCoverAgreement

/-! Compose local agreement along legitimate covered reversals. A graph
connectivity input has no premises about expressions or probabilities. -/

namespace CtfLean.PAGCoverWalk

open WorldTerms FiniteExogenous BowDownward LatentProjection FiniteProjectionCover
open CoveredMarkLegitimacy CoveredReversalPair MAGMarkExtension LEGResponseRepresentation
open CoveredActualObservationModels CoveredScreenedNestedEquality CoveredScreenedWithCanonicalArid
open PAGRationalAgreement PAGInactiveCompletion PAGCoverMembers PAGCoverAgreement

universe v u
variable {V : Type} {Value : V → Type v} {n : Nat}
variable {nested : Diagram V → Table Value → Prop}
variable {plan : WorldPlan Value n} {atoms : List (WorldAtom Value n)}

inductive ScreenedWalk (leg : Diagram V → Prop) : Diagram V → Diagram V → Prop
  | refl (g : Diagram V) : leg g → ScreenedWalk leg g g
  | reversal {g : Diagram V} {a b : V} : leg g → leg (reverseCoveredArrow g a b) →
      CoveredDirectedEdge g a b → ScreenedWalk leg g (reverseCoveredArrow g a b)
  | symm {g h : Diagram V} : ScreenedWalk leg g h → ScreenedWalk leg h g
  | trans {g h k : Diagram V} : ScreenedWalk leg g h → ScreenedWalk leg h k → ScreenedWalk leg g k

/-- Every finite MAG has at least one maximal diagram in its own cover. -/
theorem one_cover_member (finite : Enumerated V) {mag : Diagram V} (base : BaseMAG mag) :
    Nonempty (CoverMember mag) := by
  have self : ProjectsTo mag mag :=
    ⟨fun s t => (dagProjectedAdj_iff mag s t).symm.trans (base_dag_adj_iff base s t),
      fun s t => (dagProjectedDirected_iff mag s t).symm.trans (base_dag_directed_iff base s t),
      fun s t => (dagProjectedBidirected_iff mag s t).symm.trans (base_dag_bidirected_iff base s t)⟩
  have allowed : CompatibleWith mag (symmetricDiagram mag) :=
    symmetricDiagram_compatible (fun {_ _} => base.acyclic _ _)
      (fun x pair => (base.ancestral x x pair).1 (.refl x)) self
  obtain ⟨diagram, _, maximal⟩ := compatible_maximal_extension finite _ _ allowed
  exact ⟨⟨diagram, maximal⟩⟩

/-- First component is equality of positive nested models. The second
component compares every pair of successful expressions on that model. -/
def Agreements {left right : Diagram V}
    (first : FormulasOver nested left plan atoms)
    (second : FormulasOver nested right plan atoms) : Prop :=
  nested left = nested right ∧
    ∀ (l : CoverMember left) (r : CoverMember right) (table : Table Value), nested left table →
      evaluate table (first l).expression = evaluate table (second r).expression

theorem walk_preserves_nested_model_and_formula_from_facts {leg : Diagram V → Prop} {start finish : Diagram V}
    (finite : Enumerated V) (facts : CoverNestedFacts nested) (inputs : MAGChartInputs.{v,u} nested)
    (mags : ∀ g, leg g → BaseMAG g)
    (formulas : ∀ g, leg g → FormulasOver nested g plan atoms)
    (walk : ScreenedWalk leg start finish) :
    ∃ initial : leg start, ∃ final : leg finish, Agreements (formulas start initial) (formulas finish final) := by
  induction walk with
  | refl g known =>
    exact ⟨known, known, rfl, fun l r table positive =>
      expressions_agree_over_one_MAG_from_facts finite facts inputs (mags g known) l r
        (formulas g known l) (formulas g known r) table positive⟩
  | @reversal g a b here there covered =>
    exact ⟨here, there, expressions_agree_across_covered_reversal_from_facts finite facts inputs
      (mags g here) covered (mags _ there) (formulas g here) (formulas _ there)⟩
  | @symm g h existing ih =>
    obtain ⟨here, there, same, agree⟩ := ih
    exact ⟨there, here, same.symm, fun r l table positive =>
      (agree l r table (same.symm ▸ positive)).symm⟩
  | @trans g h k firstWalk secondWalk firstIH secondIH =>
    obtain ⟨here, middle, sameFirst, agreeFirst⟩ := firstIH
    obtain ⟨_, there, sameSecond, agreeSecond⟩ := secondIH
    obtain ⟨bridge⟩ := one_cover_member finite (mags h middle)
    exact ⟨here, there, sameFirst.trans sameSecond, fun l r table positive =>
      (agreeFirst l bridge table positive).trans (agreeSecond bridge r table (sameFirst ▸ positive))⟩

theorem walk_preserves_nested_model_and_formula {leg : Diagram V → Prop} {start finish : Diagram V}
    (finite : Enumerated V) (theory : NestedSemantics nested) (inputs : MAGChartInputs.{v,u} nested)
    (mags : ∀ g, leg g → BaseMAG g)
    (formulas : ∀ g, leg g → FormulasOver nested g plan atoms)
    (walk : ScreenedWalk leg start finish) :
    ∃ initial : leg start, ∃ final : leg finish, Agreements (formulas start initial) (formulas finish final) :=
  walk_preserves_nested_model_and_formula_from_facts finite (cover_nested_facts_of_arid finite theory inputs) inputs mags formulas walk

/-- A single expression chosen before seeing the observational table
works for any positive input represented in the response cover. -/
theorem chosen_formula_correct_for_cover_from_facts {leg : Diagram V → Prop}
    (finite : Enumerated V) (facts : CoverNestedFacts nested) (inputs : MAGChartInputs.{v,u} nested)
    (mags : ∀ g, leg g → BaseMAG g)
    (connected : ∀ g h, leg g → leg h → ScreenedWalk leg g h)
    (formulas : ∀ g, leg g → FormulasOver nested g plan atoms)
    {chosen actual : Diagram V} (chosenLEG : leg chosen) (actualLEG : leg actual)
    (candidate : CoverMember chosen) (representedIn : CoverMember actual)
    (model : FiniteDirectSCM Value ℝ representedIn.val)
    (positive : ∀ cell, 0 < observedTable model cell) :
    Defined (observedTable model) (formulas chosen chosenLEG candidate).expression ∧
      evaluate (observedTable model) (formulas chosen chosenLEG candidate).expression =
        worldProbability model plan atoms := by
  obtain ⟨_, _, same, agree⟩ := walk_preserves_nested_model_and_formula_from_facts finite facts inputs mags
    formulas (connected chosen actual chosenLEG actualLEG)
  have atMember := facts.scmSound representedIn.val (observedTable model) positive ⟨model, rfl⟩
  have atActual := congrFun (facts.memberModel (mags actual actualLEG) representedIn)
    (observedTable model) ▸ atMember
  have atChosen : nested chosen (observedTable model) := same.symm ▸ atActual
  exact ⟨(formulas chosen chosenLEG candidate).defined _
      ((facts.memberModel (mags chosen chosenLEG) candidate).symm ▸ atChosen),
    (agree candidate representedIn (observedTable model) atChosen).trans
      ((formulas actual actualLEG representedIn).sound model positive)⟩

theorem chosen_formula_correct_for_cover {leg : Diagram V → Prop}
    (finite : Enumerated V) (theory : NestedSemantics nested) (inputs : MAGChartInputs.{v,u} nested)
    (mags : ∀ g, leg g → BaseMAG g)
    (connected : ∀ g h, leg g → leg h → ScreenedWalk leg g h)
    (formulas : ∀ g, leg g → FormulasOver nested g plan atoms)
    {chosen actual : Diagram V} (chosenLEG : leg chosen) (actualLEG : leg actual)
    (candidate : CoverMember chosen) (representedIn : CoverMember actual)
    (model : FiniteDirectSCM Value ℝ representedIn.val)
    (positive : ∀ cell, 0 < observedTable model cell) :
    Defined (observedTable model) (formulas chosen chosenLEG candidate).expression ∧
      evaluate (observedTable model) (formulas chosen chosenLEG candidate).expression =
        worldProbability model plan atoms :=
  chosen_formula_correct_for_cover_from_facts finite (cover_nested_facts_of_arid finite theory inputs) inputs mags connected
    formulas chosenLEG actualLEG candidate representedIn model positive

#print axioms one_cover_member
#print axioms walk_preserves_nested_model_and_formula
#print axioms chosen_formula_correct_for_cover

#print axioms walk_preserves_nested_model_and_formula_from_facts
#print axioms chosen_formula_correct_for_cover_from_facts

end CtfLean.PAGCoverWalk
