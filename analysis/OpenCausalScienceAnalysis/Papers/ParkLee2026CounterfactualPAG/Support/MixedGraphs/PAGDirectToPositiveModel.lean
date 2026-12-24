import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidencePAGRootAdapter
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ScopedPositiveCumulants
import Mathlib.Data.Fintype.OfMap

/-! Every strictly positive finite direct PAG model supplies the exact
positive kernel-recovery interface, independent of the chosen ranking. -/

namespace CtfLean.PAGDirectToPositiveModel

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization HiddenElimination
open BowDownward LatentProjection CoveredActualObservationModels EvidencePAGRootAdapter
open ScopedPositiveCumulants

variable {V : Type} {Value : V → Type} {diagram : Diagram V} {graph : Graph V}

private theorem state_is_enumerated (model : FiniteDirectSCM Value ℝ diagram) :
    Enumerated (RootState model.RootValue) :=
  enumerated_pi model.finiteRoots model.finiteRootValues model.defaultRootValues

private noncomputable def stateEnumeration (model : FiniteDirectSCM Value ℝ diagram) :
    { entries : List (RootState model.RootValue) // entries.Nodup ∧ ∀ state, state ∈ entries } := by
  let listed := Classical.choose (state_is_enumerated model)
  have includes := Classical.choose_spec (state_is_enumerated model)
  let dedup := FiniteLists.nodup_with_same_members listed
  exact ⟨Classical.choose dedup, (Classical.choose_spec dedup).1,
    fun state => ((Classical.choose_spec dedup).2 state).mpr (includes state)⟩

private noncomputable def weightedLaw (model : FiniteDirectSCM Value ℝ diagram) : FiniteLaw (RootState model.RootValue) ℝ :=
  WeightedCompression.ofProbability model.law (stateEnumeration model).1
    (stateEnumeration model).2.1 (stateEnumeration model).2.2

private theorem weighted_mass (model : FiniteDirectSCM Value ℝ diagram) : mass (weightedLaw model) = model.law.mass :=
  WeightedCompression.ofProbability_mass model.law _ _ _

private def transportMechanisms (model : FiniteDirectSCM Value ℝ diagram)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y) (x : V)
    (roots : (r : Subtype (fun i => model.scm.scope i x)) → model.RootValue r.val) :
    ResponseTable Value graph x :=
  fun inputs => model.scm.mechanism x roots (fun p incoming => inputs p
    ((parents p x).mpr ((model.exactParent p x).mp incoming)))

private def transportLocalModel (model : FiniteDirectSCM Value ℝ diagram)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y) : LocalModel Value (RootState model.RootValue) graph :=
  ScopedRoots.localModel model.scm.scope (transportMechanisms model parents)

private theorem transport_fixed_row (model : FiniteDirectSCM Value ℝ diagram)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (x : V) (state : RootState model.RootValue) (row : Valuation Value) :
    (transportLocalModel model parents).toModel.mechanism x state (fun p _ => row p) =
      model.scm.toModel.mechanism x state (fun p _ => row p) := rfl

private theorem hard_cells_preserved (model : FiniteDirectSCM Value ℝ diagram)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y) (retained : V → Prop) (row : Valuation Value) :
    kernelMass (transportLocalModel model parents).toModel (weightedLaw model) retained row = hardCell model retained row := by
  classical
  change mass (weightedLaw model) _ = _
  rw [weighted_mass]
  apply congrArg model.law.mass
  funext state
  apply propext
  rw [kernel_event_iff_parent_constraints, kernel_event_iff_parent_constraints]
  simp only [transport_fixed_row model parents]

private theorem all_clamped_to_no_intervention (row : Valuation Value)
    (decideAll : DecidablePred (fun _ : V => True)) :
    @clampOutside V Value (fun _ => True) decideAll row = fun _ => Option.none := by
  funext x
  unfold clampOutside
  exact ite_eq_left trivial

private theorem raw_observation_is_full_kernel (model : FiniteDirectSCM Value ℝ diagram) (row : Valuation Value) :
    observedTable model row = hardCell model (fun _ => True) row := by
  classical
  unfold observedTable hardCell
  apply congrArg model.law.mass
  funext state
  apply propext
  rw [all_clamped_to_no_intervention]
  exact ⟨fun equal x _ => congrFun equal x, fun h => funext (fun x => h x trivial)⟩

private theorem weighted_observation_is_full_kernel (model : FiniteDirectSCM Value ℝ diagram)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y) (row : Valuation Value) :
    observedMass (transportLocalModel model parents).toModel (weightedLaw model) row =
      kernelMass (transportLocalModel model parents).toModel (weightedLaw model) (fun _ => True) row := by
  classical
  unfold observedMass kernelMass
  apply eventMass_eq_of_equivalence
  intro state
  rw [all_clamped_to_no_intervention]
  exact ⟨fun equal x _ => equal x, fun equal x => equal x trivial⟩

private theorem observed_cells_preserved (model : FiniteDirectSCM Value ℝ diagram)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y) :
    observedTable model = observedMass (transportLocalModel model parents).toModel (weightedLaw model) := by
  funext row
  rw [raw_observation_is_full_kernel, weighted_observation_is_full_kernel model parents row,
    hard_cells_preserved model parents]

noncomputable def asScopedRealizer (model : FiniteDirectSCM Value ℝ diagram)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (positive : ∀ row, 0 < observedTable model row) : ScopedRealizer (Value := Value) (graph := graph) diagram := by
  classical
  let m : RealWeights.PositiveModel.{0, 0} Value graph (Spouses diagram) :=
    { State := RootState model.RootValue
      mechanism := transportLocalModel model parents
      law := weightedLaw model
      independent := by
        intro left right separated
        rw [weighted_mass]
        exact ScopedRoots.block_independent_of_clique_scoped_roots model.law.mass model.scm.scope (Spouses diagram)
          model.scopesCompatible model.independent (transportMechanisms model parents) separated
      positive := fun row => congrFun (observed_cells_preserved model parents) row ▸ positive row }
  let finite := Fintype.ofList (stateEnumeration model).1 (stateEnumeration model).2.2
  exact ⟨m, finite, model, observed_cells_preserved model parents,
    fun retained row => (hard_cells_preserved model parents retained row).symm⟩

@[simp] theorem direct_of_scoped_realizer (model : FiniteDirectSCM Value ℝ diagram)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (positive : ∀ row, 0 < observedTable model row) :
    (asScopedRealizer model parents positive).direct = model := rfl

/-- When the supplied menu retains every variable, the transported kernel
is the original model's observational table. -/
theorem asScopedRealizer_supplied_observation {Experiment : Type}
    (model : FiniteDirectSCM Value ℝ diagram)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (positive : ∀ row, 0 < observedTable model row)
    (experiments : Experiment → List V) (full : ∀ q x, x ∈ experiments q) :
    RealWeights.supplied experiments (asScopedRealizer model parents positive).model =
      fun _ => observedTable model := by
  funext q row
  have retained : (fun x => x ∈ experiments q) = (fun _ : V => True) := by
    funext x
    exact propext ⟨fun _ => trivial, fun _ => full q x⟩
  change kernelMass (transportLocalModel model parents).toModel (weightedLaw model)
    (fun x => x ∈ experiments q) row = observedTable model row
  rw [retained, hard_cells_preserved, raw_observation_is_full_kernel]

private theorem transported_hard_response (model : FiniteDirectSCM Value ℝ diagram)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (state : RootState model.RootValue) (hard : HardIntervention Value) (x : V) :
    runHard (transportLocalModel model parents).toModel state hard x = runHard model.scm.toModel state hard x := by
  let transported := (transportLocalModel model parents).toModel
  change runHard transported state hard x = runHard model.scm.toModel state hard x
  refine (InvImage.wf model.graph.rank Nat.lt_wfRel.wf).induction
    (C := fun y => runHard transported state hard y = runHard model.scm.toModel state hard y) x ?_
  intro y ih
  rw [runHard.eq_def transported state hard y, runHard.eq_def model.scm.toModel state hard y]
  cases hard y
  · change model.scm.mechanism y (fun i => state i.val)
      (fun p _ => runHard transported state hard p) =
      model.scm.mechanism y (fun i => state i.val) (fun p _ => runHard model.scm.toModel state hard p)
    apply congrArg (model.scm.mechanism y (fun i => state i.val))
    funext p incoming
    exact ih p (model.graph.parentBefore incoming)
  · rfl

/-- The graph-ranking transport preserves the joint response of the original
hard and natural worlds under one draw of the primitive roots. -/
theorem asScopedRealizer_original_world_mass (model : FiniteDirectSCM Value ℝ diagram)
    (parents : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (positive : ∀ row, 0 < observedTable model row)
    {n : Nat} (plan : WorldPlan Value n) (atoms : List (WorldAtom Value n)) :
    let realizer := (asScopedRealizer model parents positive).model
    mass realizer.law (fun state => worldEventHolds
      (runWorld (runHard realizer.mechanism.toModel state) plan) atoms) =
    model.law.mass (fun state => worldEventHolds (runWorld (runHard model.scm.toModel state) plan) atoms) := by
  change mass (weightedLaw model) _ = _
  rw [weighted_mass]
  apply congrArg model.law.mass
  funext state
  exact propext (hard_response_agreement_implies_event_agreement _ _
    (transported_hard_response model parents state) plan atoms)

#print axioms asScopedRealizer
#print axioms asScopedRealizer_supplied_observation
#print axioms asScopedRealizer_original_world_mass

end CtfLean.PAGDirectToPositiveModel
