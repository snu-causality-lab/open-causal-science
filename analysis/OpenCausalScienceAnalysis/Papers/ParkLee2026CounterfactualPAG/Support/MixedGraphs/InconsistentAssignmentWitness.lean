import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleBlockCounterpair

/-! Instantiate the invisible cumulant perturbation at the actual selected
rows of a symbolically inconsistent term DAG component. -/

namespace CtfLean.InconsistentAssignmentWitness

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open CompleteMomentLabels ControlledCumulantMap SourceCoordinates
open TermDAGEvaluation InconsistentComponentGuards InvisibleBlockCounterpair
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable {bidirected : V → V → Prop} {Experiment : Type} {retained : V → Prop}

private noncomputable def profile (dag : TermDAG Value graph retained)
    (assignment : Assignment Value retained) (default : Valuation Value) (v p : V) : Value p := by
  classical
  exact if present : retained v then
    if same : p = v then same.symm ▸ assignment v present
    else if edge : graph.parent p v then (dag.args v present p edge).value assignment else default p
  else default p

omit [Fintype V] [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)]
  [∀ v, DecidableEq (ResponseTable Value graph v)] in
private theorem profile_output (dag : TermDAG Value graph retained)
    (assignment : Assignment Value retained) (default : Valuation Value) (v : V) (present : retained v) :
    profile dag assignment default v v = assignment v present := by
  simp [profile, present]

omit [Fintype V] [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)]
  [∀ v, DecidableEq (ResponseTable Value graph v)] in
private theorem profile_parent (dag : TermDAG Value graph retained)
    (assignment : Assignment Value retained) (default : Valuation Value) (v : V) (present : retained v)
    (p : V) (edge : graph.parent p v) :
    profile dag assignment default v p = (dag.args v present p edge).value assignment := by
  have other : p ≠ v := fun same => (Nat.ne_of_lt (graph.parentBefore edge))
    (congrArg graph.rank same)
  simp [profile, present, other, edge]

theorem inconsistent_assignment_counterpair
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    (dag : TermDAG Value graph retained) (assignment : Assignment Value retained)
    (agrees : AgreesWithQuery dag assignment)
    (component : Block (Connected bidirected))
    (inside : ∀ v ∈ component.val, retained v) (nonsingleton : 1 < component.val.card)
    (fresh : ∀ v (present : retained v) a, Requested dag (· ∈ component.val) v (.node present) →
      Requested dag (· ∈ component.val) v (.named a) → assignment v present ≠ a)
    (errors : Valuation Value)
    (outputErrors : ∀ v (present : retained v), v ∈ component.val → errors v ≠ assignment v present)
    (parentErrors : ∀ v (present : retained v), v ∈ component.val → ∀ p (edge : graph.parent p v),
      (dag.args v present p edge).value assignment ≠ errors p)
    (inconsistent : ¬ SymbolicallyConsistent dag (· ∈ component.val)) :
    ∃ first second : RealWeights.PositiveModel.{0, 0} Value graph bidirected,
      RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
      mass first.law (dag.assignmentHolds first.mechanism.toModel assignment) <
        mass second.law (dag.assignmentHolds second.mechanism.toModel assignment) := by
  classical
  let profiles := profile dag assignment reference.reference
  let active := (Finset.univ : Finset V).filter retained
  have memActive (v : V) : v ∈ active ↔ retained v := by simp [active]
  have contained : component.val ⊆ active := fun v member => (memActive v).mpr (inside v member)
  have outputs (v : V) (p : retained v) : profiles v v = assignment v p :=
    profile_output dag assignment reference.reference v p
  have inputs (v : V) (present : retained v) :
      rowAt (graph := graph) (profiles v) v =
        fun p edge => (dag.args v present p edge).value assignment := by
    funext p edge
    exact profile_parent dag assignment reference.reference v present p edge
  have invisible (row : Valuation Value) : (∏ v : ↥component.val,
      (if rowAt (graph := graph) row v.val = rowAt (graph := graph) (profiles v.val) v.val then
        indicator (row v.val) (profiles v.val v.val) - indicator (row v.val) (errors v.val) else 0 : ℝ)) = 0 := by
    have guards := guarded_product_zero_of_inconsistent dag component.val inside assignment agrees
      fresh errors parentErrors inconsistent row (fun _ => 1)
    calc
      _ = ∏ v : ↥component.val, (1 : ℝ) * guardedContrast dag inside assignment errors row v := by
        apply Finset.prod_congr rfl
        intro v _
        have present := inside v.val v.property
        have rowEq :
            rowAt (graph := graph) row v.val =
                (fun p edge => (dag.args v.val present p edge).value assignment) ↔
              ∀ p (edge : graph.parent p v.val), row p =
                (dag.args v.val present p edge).value assignment :=
          ⟨fun h p edge => congrFun (congrFun h p) edge, fun h => funext fun p => funext (h p)⟩
        rw [inputs v.val present, outputs v.val present]
        unfold guardedContrast
        simp only [one_mul, rowEq, indicator]
        have outputEq : (assignment v.val present = row v.val) =
            (row v.val = assignment v.val present) := propext eq_comm
        have errorEq : (errors v.val = row v.val) = (row v.val = errors v.val) := propext eq_comm
        simp only [outputEq, errorEq]
        by_cases valid : ∀ (p : V) (edge : graph.parent p v.val), row p =
            (dag.args v.val present p edge).value assignment
        · simp only [ite_eq_left valid]
          by_cases same : row v.val = assignment v.val present <;>
            by_cases bad : row v.val = errors v.val <;> simp [same, bad]
        · simp only [ite_eq_right valid]
      _ = 0 := guards
  obtain ⟨first, second, same, contrast⟩ := positive_counterpair_of_invisible_block
    experimentNodes vertices reference different symmetric atLeastTwo component active contained nonsingleton
    profiles errors (fun v member => by rw [outputs v (inside v member)]; exact outputErrors v _ member) invisible
  have assignmentEq (model : RealWeights.PositiveModel.{0, 0} Value graph bidirected) :
      selectedMass profiles active model =
        mass model.law (dag.assignmentHolds model.mechanism.toModel assignment) := by
    unfold selectedMass
    apply congrArg (mass model.law)
    funext state
    apply propext
    rw [assignment_holds_iff_mechanisms]
    constructor
    · intro holds v present
      let site : ↥active := ⟨v, (memActive v).mpr present⟩
      have row := holds site
      change model.mechanism.toModel.mechanism v state
        (fun p _ => profiles v p) = profiles v v at row
      rw [outputs v present] at row
      exact (congrArg (model.mechanism.toModel.mechanism v state)
        (inputs v present).symm).trans row
    · intro holds site
      have present := (memActive site.val).mp site.property
      rw [outputs site.val present]
      exact (congrArg (model.mechanism.toModel.mechanism site.val state)
        (inputs site.val present)).trans (holds site.val present)
  rw [assignmentEq first, assignmentEq second] at contrast
  exact ⟨first, second, same, contrast⟩

open RationalWitnessWeights CliqueRootRecording

theorem rational_inconsistent_assignment_counterpair
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    (dag : TermDAG Value graph retained) (assignment : Assignment Value retained)
    (agrees : AgreesWithQuery dag assignment)
    (component : Block (Connected bidirected))
    (inside : ∀ v ∈ component.val, retained v) (nonsingleton : 1 < component.val.card)
    (fresh : ∀ v (present : retained v) a, Requested dag (· ∈ component.val) v (.node present) →
      Requested dag (· ∈ component.val) v (.named a) → assignment v present ≠ a)
    (errors : Valuation Value)
    (outputErrors : ∀ v (present : retained v), v ∈ component.val → errors v ≠ assignment v present)
    (parentErrors : ∀ v (present : retained v), v ∈ component.val → ∀ p (edge : graph.parent p v),
      (dag.args v present p edge).value assignment ≠ errors p)
    (inconsistent : ¬ SymbolicallyConsistent dag (· ∈ component.val)) :
    ∃ first second : RealWeights.PositiveModel.{0, 0} Value graph bidirected,
      (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
      (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
      RationalRows first.law ∧ RationalRows second.law ∧
      RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
      mass first.law (dag.assignmentHolds first.mechanism.toModel assignment) <
        mass second.law (dag.assignmentHolds second.mechanism.toModel assignment) := by
  classical
  let profiles := profile dag assignment reference.reference
  let active := (Finset.univ : Finset V).filter retained
  have memActive (v : V) : v ∈ active ↔ retained v := by simp [active]
  have contained : component.val ⊆ active := fun v member => (memActive v).mpr (inside v member)
  have outputs (v : V) (p : retained v) : profiles v v = assignment v p :=
    profile_output dag assignment reference.reference v p
  have inputs (v : V) (present : retained v) :
      rowAt (graph := graph) (profiles v) v =
        fun p edge => (dag.args v present p edge).value assignment := by
    funext p edge
    exact profile_parent dag assignment reference.reference v present p edge
  have invisible (row : Valuation Value) : (∏ v : ↥component.val,
      (if rowAt (graph := graph) row v.val = rowAt (graph := graph) (profiles v.val) v.val then
        indicator (row v.val) (profiles v.val v.val) - indicator (row v.val) (errors v.val) else 0 : ℝ)) = 0 := by
    have guards := guarded_product_zero_of_inconsistent dag component.val inside assignment agrees
      fresh errors parentErrors inconsistent row (fun _ => 1)
    calc
      _ = ∏ v : ↥component.val, (1 : ℝ) * guardedContrast dag inside assignment errors row v := by
        apply Finset.prod_congr rfl
        intro v _
        have present := inside v.val v.property
        have rowEq :
            rowAt (graph := graph) row v.val =
                (fun p edge => (dag.args v.val present p edge).value assignment) ↔
              ∀ p (edge : graph.parent p v.val), row p =
                (dag.args v.val present p edge).value assignment :=
          ⟨fun h p edge => congrFun (congrFun h p) edge, fun h => funext fun p => funext (h p)⟩
        rw [inputs v.val present, outputs v.val present]
        unfold guardedContrast
        simp only [one_mul, rowEq, indicator]
        have outputEq : (assignment v.val present = row v.val) =
            (row v.val = assignment v.val present) := propext eq_comm
        have errorEq : (errors v.val = row v.val) = (row v.val = errors v.val) := propext eq_comm
        simp only [outputEq, errorEq]
        by_cases valid : ∀ (p : V) (edge : graph.parent p v.val), row p =
            (dag.args v.val present p edge).value assignment
        · simp only [ite_eq_left valid]
          by_cases same : row v.val = assignment v.val present <;>
            by_cases bad : row v.val = errors v.val <;> simp [same, bad]
        · simp only [ite_eq_right valid]
      _ = 0 := guards
  obtain ⟨first, second, firstRoots, secondRoots, firstRows, secondRows, same, contrast⟩ :=
    rational_counterpair_of_invisible_block
    experimentNodes vertices reference different symmetric atLeastTwo component active contained nonsingleton
    profiles errors (fun v member => by rw [outputs v (inside v member)]; exact outputErrors v _ member) invisible
  have assignmentEq (model : RealWeights.PositiveModel.{0, 0} Value graph bidirected) :
      selectedMass profiles active model =
        mass model.law (dag.assignmentHolds model.mechanism.toModel assignment) := by
    unfold selectedMass
    apply congrArg (mass model.law)
    funext state
    apply propext
    rw [assignment_holds_iff_mechanisms]
    constructor
    · intro holds v present
      let site : ↥active := ⟨v, (memActive v).mpr present⟩
      have row := holds site
      change model.mechanism.toModel.mechanism v state
        (fun p _ => profiles v p) = profiles v v at row
      rw [outputs v present] at row
      exact (congrArg (model.mechanism.toModel.mechanism v state)
        (inputs v present).symm).trans row
    · intro holds site
      have present := (memActive site.val).mp site.property
      rw [outputs site.val present]
      exact (congrArg (model.mechanism.toModel.mechanism site.val state)
        (inputs site.val present)).trans (holds site.val present)
  rw [assignmentEq first, assignmentEq second] at contrast
  exact ⟨first, second, firstRoots, secondRoots, firstRows, secondRows, same, contrast⟩

#print axioms rational_inconsistent_assignment_counterpair

#print axioms inconsistent_assignment_counterpair

end CtfLean.InconsistentAssignmentWitness
