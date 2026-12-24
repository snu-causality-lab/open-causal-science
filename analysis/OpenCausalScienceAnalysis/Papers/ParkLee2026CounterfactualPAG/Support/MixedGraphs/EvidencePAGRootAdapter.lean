import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceRootModel
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredActualObservationModels

/-! The finite edge and private roots used in the Evidence local realization
are also actual PAG SCM roots, with exactly the required directed parent slots. -/

namespace CtfLean.EvidencePAGRootAdapter

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization HiddenElimination
open BowDownward LatentProjection CoveredObservationalSubstitution CoveredActualObservationModels
open EdgeSignMoments EvidenceRootModel FiniteProductLaw
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {n : Nat}
variable {Value : V → Type} {graph : Graph V} [∀ v, Fintype (ResponseTable Value graph v)]

private def rootSCM (edges : Edges V n) : RootSCM Value (RootValue edges Value graph) graph where
  scope := EvidenceRootModel.scope edges
  mechanism := EvidenceRootModel.mechanism edges

omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (ResponseTable Value graph v)] in
private theorem root_scopes_fit (diagram : Diagram V) (edges : Edges V n)
    (permitted : ∀ e, Spouses diagram (edges e).1 (edges e).2) :
    RootScopesIn (rootSCM (Value := Value) (graph := graph) edges) diagram := by
  intro root x y different atX atY
  cases root with
  | inl edge =>
    change x = (edges edge).1 ∨ x = (edges edge).2 at atX
    change y = (edges edge).1 ∨ y = (edges edge).2 at atY
    rcases atX with leftX | rightX <;> rcases atY with leftY | rightY
    · exact (different (leftX.trans leftY.symm)).elim
    · rw [leftX, rightY]
      exact permitted edge
    · rw [rightX, leftY]
      exact (permitted edge).elim Or.inr Or.inl
    · exact (different (rightX.trans rightY.symm)).elim
  | inr owner =>
    exact (different (Eq.trans atX.symm atY)).elim

private def defaultRoot (reference : Valuation Value) (edges : Edges V n) :
    RootState (RootValue edges Value graph)
  | .inl _ => false
  | .inr v => fun _ _ => reference v

private theorem enumeratedOfFintype (A : Type) [Fintype A] : Enumerated A :=
  ⟨Finset.univ.toList, fun a => Finset.mem_toList.mpr (Finset.mem_univ a)⟩

noncomputable def finiteDirectModel (diagram : Diagram V) (reference : Valuation Value)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (edges : Edges V n) (permitted : ∀ e, Spouses diagram (edges e).1 (edges e).2)
    (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1)
    (positive : ∀ v config a, 0 < conditional v config a) :
    FiniteDirectSCM Value ℝ diagram where
  Root := Fin n ⊕ V
  RootValue := EvidenceRootModel.RootValue edges Value graph
  graph := graph
  scm := rootSCM edges
  exactParent := parents
  scopesCompatible := root_scopes_fit diagram edges permitted
  finiteRoots := enumeratedOfFintype _
  finiteRootValues := fun _ => enumeratedOfFintype _
  defaultRootValues := defaultRoot reference edges
  law := probabilityOfMass (productWeight (rootWeight edges conditional))
    (fun point => Finset.prod_nonneg (fun r _ => (rootWeight_positive edges conditional positive r (point r)).le))
    (product_normalized _ (rootWeight_normalized edges conditional normalized))
  independent := product_independent_blocks (rootWeight edges conditional)
    (rootWeight_normalized edges conditional normalized)

theorem direct_model_same_mechanisms (diagram : Diagram V) (reference : Valuation Value)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (edges : Edges V n) (permitted : ∀ e, Spouses diagram (edges e).1 (edges e).2)
    (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1)
    (positive : ∀ v config a, 0 < conditional v config a) :
    (finiteDirectModel diagram reference parents edges permitted conditional normalized positive).scm.toModel =
      (EvidenceRootModel.model edges (Value := Value) (graph := graph)).toModel := rfl

theorem direct_model_same_law (diagram : Diagram V) (reference : Valuation Value)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (edges : Edges V n) (permitted : ∀ e, Spouses diagram (edges e).1 (edges e).2)
    (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1)
    (positive : ∀ v config a, 0 < conditional v config a) :
    (finiteDirectModel diagram reference parents edges permitted conditional normalized positive).law.mass =
      mass (EvidenceRootModel.law edges conditional normalized positive) := by
  rw [EvidenceRootModel.law_mass]
  rfl

theorem direct_observation_same_cells (diagram : Diagram V) (reference : Valuation Value)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (edges : Edges V n) (permitted : ∀ e, Spouses diagram (edges e).1 (edges e).2)
    (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1)
    (positive : ∀ v config a, 0 < conditional v config a) :
    observedTable (finiteDirectModel diagram reference parents edges permitted conditional normalized positive) =
      observedMass (EvidenceRootModel.model edges).toModel
        (EvidenceRootModel.law edges conditional normalized positive) := by
  classical
  funext cell
  unfold observedTable
  rw [direct_model_same_mechanisms, direct_model_same_law]
  apply congrArg (mass (EvidenceRootModel.law edges conditional normalized positive))
  funext point
  exact propext ⟨fun eq x => congrFun eq x, funext⟩

noncomputable def hardCell {diagram : Diagram V} (model : FiniteDirectSCM Value ℝ diagram)
    (retained : V → Prop) (row : Valuation Value) : ℝ := by
  classical
  exact model.law.mass (fun state => ∀ v, retained v → runHard model.scm.toModel state
    (clampOutside retained row) v = row v)

theorem direct_model_same_hard_cells (diagram : Diagram V) (reference : Valuation Value)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (edges : Edges V n) (permitted : ∀ e, Spouses diagram (edges e).1 (edges e).2)
    (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1)
    (positive : ∀ v config a, 0 < conditional v config a) (retained : V → Prop) (row : Valuation Value) :
    hardCell (finiteDirectModel diagram reference parents edges permitted conditional normalized positive) retained row =
      kernelMass (EvidenceRootModel.model edges).toModel
        (EvidenceRootModel.law edges conditional normalized positive) retained row := by
  classical
  unfold hardCell
  rw [direct_model_same_mechanisms, direct_model_same_law]
  rfl

#print axioms finiteDirectModel
#print axioms direct_observation_same_cells
#print axioms direct_model_same_hard_cells

end CtfLean.EvidencePAGRootAdapter
