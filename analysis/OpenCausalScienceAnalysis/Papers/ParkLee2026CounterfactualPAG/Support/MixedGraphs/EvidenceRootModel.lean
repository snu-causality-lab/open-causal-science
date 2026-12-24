import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteProductLaw
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ScopedRoots
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LocalResponseTables
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BlockSelectionExpansion
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RealWeights

/-! The actual finite SCM in the Evidence open-realization construction.
Each edge root is accessed only at its endpoints. Each private root is
a conditional candidate table accessed only at its own vertex. -/

namespace CtfLean.EvidenceRootModel

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open FiniteProductLaw LocalResponseTables BlockSelectionExpansion EdgeSignMoments
open scoped BigOperators

variable {Vertex : Type} [Fintype Vertex] [DecidableEq Vertex] {n : Nat}
variable {Value : Vertex → Type} {graph : Graph Vertex}
variable [∀ v, Fintype (ResponseTable Value graph v)]

def Incident (edges : Edges Vertex n) (v : Vertex) (e : Fin n) : Prop :=
  v = (edges e).1 ∨ v = (edges e).2

abbrev LocalSigns (edges : Edges Vertex n) (v : Vertex) :=
  Subtype (Incident edges v) → Bool

noncomputable instance localSignsFintype (edges : Edges Vertex n) (v : Vertex) :
    Fintype (LocalSigns edges v) := by
  classical
  infer_instance

abbrev Conditional (edges : Edges Vertex n) (Value : Vertex → Type) (graph : Graph Vertex) :=
  (v : Vertex) → LocalSigns edges v → ResponseTable Value graph v → ℝ

def RootValue (edges : Edges Vertex n) (Value : Vertex → Type) (graph : Graph Vertex) :
    Fin n ⊕ Vertex → Type
  | .inl _ => Bool
  | .inr v => LocalSigns edges v → ResponseTable Value graph v

abbrev State (edges : Edges Vertex n) (Value : Vertex → Type) (graph : Graph Vertex) :=
  (r : Fin n ⊕ Vertex) → RootValue edges Value graph r

noncomputable instance rootValueFintype (edges : Edges Vertex n) (r : Fin n ⊕ Vertex) :
    Fintype (RootValue edges Value graph r) := by
  classical
  cases r <;> unfold RootValue <;> infer_instance

def scope (edges : Edges Vertex n) : (Fin n ⊕ Vertex) → Vertex → Prop
  | .inl edge, v => Incident edges v edge
  | .inr owner, v => owner = v

def mechanism (edges : Edges Vertex n) (v : Vertex)
    (localRoots : (r : Subtype (fun r => scope edges r v)) → RootValue edges Value graph r.val) :
    ResponseTable Value graph v :=
  localRoots ⟨.inr v, rfl⟩ (fun edge => localRoots ⟨.inl edge.val, edge.property⟩)

def model (edges : Edges Vertex n) : LocalModel Value (State edges Value graph) graph :=
  ScopedRoots.localModel (scope edges) (mechanism edges)

def incidentConfig (edges : Edges Vertex n) (bits : Signs n) (v : Vertex) : LocalSigns edges v :=
  fun edge => bits edge.val

def edgeBits {edges : Edges Vertex n} (point : State edges Value graph) : Signs n :=
  fun edge => point (.inl edge)

def privateTables {edges : Edges Vertex n} (point : State edges Value graph)
    (v : Vertex) : LocalSigns edges v → ResponseTable Value graph v :=
  point (.inr v)

omit [Fintype Vertex] [DecidableEq Vertex] [∀ v, Fintype (ResponseTable Value graph v)] in
theorem table_read (edges : Edges Vertex n) (point : State edges Value graph) :
    responseState (model edges).toModel point =
      fun v => privateTables point v (incidentConfig edges (edgeBits point) v) := rfl

noncomputable def rootWeight (edges : Edges Vertex n) (conditional : Conditional edges Value graph) :
    (r : Fin n ⊕ Vertex) → RootValue edges Value graph r → ℝ := by
  classical
  exact fun root => match root with
    | .inl _ => fun _ => 1/2
    | .inr v => privateMass (conditional v)

omit [Fintype Vertex] [DecidableEq Vertex] in
theorem rootWeight_normalized (edges : Edges Vertex n) (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1) :
    ∀ root, ∑ a, rootWeight edges conditional root a = 1 := by
  classical
  intro root
  cases root with
  | inl edge =>
    change (∑ _ : Bool, (1 / 2 : ℝ)) = 1
    norm_num [Fintype.sum_bool]
  | inr v =>
    exact private_normalized (conditional v) (normalized v)

omit [Fintype Vertex] [DecidableEq Vertex] [∀ v, Fintype (ResponseTable Value graph v)] in
theorem rootWeight_positive (edges : Edges Vertex n) (conditional : Conditional edges Value graph)
    (positive : ∀ v config response, 0 < conditional v config response) :
    ∀ root a, 0 < rootWeight edges conditional root a := by
  intro root a
  cases root with
  | inl _ => exact half_pos zero_lt_one
  | inr v =>
    unfold rootWeight privateMass
    exact Finset.prod_pos (fun config _ => positive v config (a config))

noncomputable def law (edges : Edges Vertex n) (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1)
    (positive : ∀ v config a, 0 < conditional v config a) : FiniteLaw (State edges Value graph) ℝ :=
  ofProduct (rootWeight edges conditional)
    (fun root a => (rootWeight_positive edges conditional positive root a).le)
    (rootWeight_normalized edges conditional normalized)

theorem law_mass (edges : Edges Vertex n) (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1)
    (positive : ∀ v config a, 0 < conditional v config a) :
    mass (law edges conditional normalized positive) =
      finiteMass (productWeight (rootWeight edges conditional)) :=
  ofProduct_mass _ _ _

omit [Fintype Vertex] [DecidableEq Vertex] in
private theorem scope_clique (edges : Edges Vertex n) (bidirected : Vertex → Vertex → Prop)
    (fwd : ∀ e, bidirected (edges e).1 (edges e).2)
    (bwd : ∀ e, bidirected (edges e).2 (edges e).1) :
    ∀ root x y, x ≠ y → scope edges root x → scope edges root y → bidirected x y := by
  intro root x y different atX atY
  cases root with
  | inr v => exact False.elim (different (atX.symm.trans atY))
  | inl edge =>
    rcases atX with leftX | rightX
    · rcases atY with leftY | rightY
      · exact False.elim (different (leftX.trans leftY.symm))
      · rw [leftX, rightY]
        exact fwd edge
    · rcases atY with leftY | rightY
      · rw [rightX, leftY]
        exact bwd edge
      · exact False.elim (different (rightX.trans rightY.symm))

theorem block_compatible (edges : Edges Vertex n) (bidirected : Vertex → Vertex → Prop)
    (fwd : ∀ e, bidirected (edges e).1 (edges e).2)
    (bwd : ∀ e, bidirected (edges e).2 (edges e).1)
    (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1)
    (positive : ∀ v config a, 0 < conditional v config a) :
    TermDAGEvaluation.Compatible (model edges) (law edges conditional normalized positive) bidirected := by
  intro left right separated
  rw [law_mass]
  exact ScopedRoots.block_independent_of_clique_scoped_roots _ (scope edges) bidirected
    (scope_clique edges bidirected fwd bwd)
    (product_independent_blocks (rootWeight edges conditional)
      (rootWeight_normalized edges conditional normalized))
    (mechanism edges) separated

def fixedResponseState (edges : Edges Vertex n) (tables : ResponseState Value graph) :
    State edges Value graph
  | .inl _ => false
  | .inr v => fun _ => tables v

theorem every_table_positive (edges : Edges Vertex n) (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1)
    (positive : ∀ v config a, 0 < conditional v config a)
    (tables : ResponseState Value graph) :
    0 < mass (law edges conditional normalized positive)
      (fun point => responseState (model edges).toModel point = tables) := by
  rw [law_mass]
  refine finiteMass_pos_of_point _ ?_ _ (fixedResponseState edges tables) ?_ ?_
  · intro point
    exact (Finset.prod_pos (fun r _ => rootWeight_positive edges conditional positive r (point r))).le
  · rfl
  · exact Finset.prod_pos (fun r _ => rootWeight_positive edges conditional positive r
      (fixedResponseState edges tables r))

theorem positive_observation (edges : Edges Vertex n) (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1)
    (positive : ∀ v config a, 0 < conditional v config a) (row : Valuation Value) :
    0 < observedMass (model edges).toModel (law edges conditional normalized positive) row := by
  change 0 < mass (law edges conditional normalized positive)
    (fun point => ∀ x, runHard (model edges).toModel point (fun _ => none) x = row x)
  rw [law_mass]
  let point := fixedResponseState (graph := graph) edges (fun x _ => row x)
  refine finiteMass_pos_of_point _ ?_ _ point ?_ ?_
  · intro s
    exact (Finset.prod_pos (fun r _ => rootWeight_positive edges conditional positive r (s r))).le
  · intro x
    rw [runHard]
    rfl
  · exact Finset.prod_pos (fun r _ => rootWeight_positive edges conditional positive r (point r))

/-- A normalized strictly positive table at each incident configuration
gives one positive real-weight SCM with only private and edge-scoped roots. -/
noncomputable def positiveModel (edges : Edges Vertex n) (bidirected : Vertex → Vertex → Prop)
    (fwd : ∀ e, bidirected (edges e).1 (edges e).2)
    (bwd : ∀ e, bidirected (edges e).2 (edges e).1)
    (conditional : Conditional edges Value graph)
    (normalized : ∀ v config, ∑ a, conditional v config a = 1)
    (positive : ∀ v config a, 0 < conditional v config a) :
    RealWeights.PositiveModel.{0, 0} Value graph bidirected where
  State := State edges Value graph
  mechanism := model edges
  law := law edges conditional normalized positive
  independent := block_compatible edges bidirected fwd bwd conditional normalized positive
  positive := positive_observation edges conditional normalized positive

#print axioms table_read
#print axioms block_compatible
#print axioms every_table_positive
#print axioms positive_observation

end CtfLean.EvidenceRootModel
