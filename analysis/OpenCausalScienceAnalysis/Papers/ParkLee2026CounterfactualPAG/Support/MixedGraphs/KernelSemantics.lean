import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.WorldTerms

namespace CtfLean.KernelSemantics

open CtfLean.WorldTerms
open Lean.Grind

universe u v w
variable {Var : Type u} {Value : Var → Type v} {Exo : Type w} {Weight : Type}

/-- A weighted finite exogenous distribution. Repeated states are allowed. -/
def rowMass {State : Type w} [Add Weight] [Zero Weight]
    (event : State → Prop) [DecidablePred event] : List (State × Weight) → Weight
  | [] => 0
  | (state, weight) :: rest => (if event state then weight else 0) + rowMass event rest

structure FiniteLaw (State : Type w) (Weight : Type := Rat)
    [Add Weight] [Zero Weight] [One Weight] [LE Weight] where
  rows : List (State × Weight)
  nonnegative : ∀ entry ∈ rows, 0 ≤ entry.2
  normalized : rowMass (fun _ => True) rows = 1

def eventMass [Add Weight] [Zero Weight] [One Weight] [LE Weight]
    (law : FiniteLaw Exo Weight) (event : Exo → Prop) [DecidablePred event] : Weight :=
  rowMass event law.rows

private theorem rows_monotone [Semiring Weight] [LE Weight] [Std.IsPreorder Weight]
    [OrderedAdd Weight] (rows : List (Exo × Weight)) (event larger : Exo → Prop)
    [DecidablePred event] [DecidablePred larger]
    (implies : ∀ state, event state → larger state)
    (nonnegative : ∀ entry ∈ rows, 0 ≤ entry.2) :
    rowMass event rows ≤ rowMass larger rows := by
  induction rows with
  | nil => exact Std.le_refl _
  | cons entry rest ih =>
    rcases entry with ⟨state, weight⟩
    have hWeight := nonnegative (state, weight) (List.mem_cons_self)
    have hRest := ih (fun entry hm => nonnegative entry (List.mem_cons_of_mem _ hm))
    have hHead : (if event state then weight else 0) ≤ (if larger state then weight else 0) := by
      by_cases he : event state
      · simp only [ite_eq_left he, ite_eq_left (implies state he), Std.le_refl]
      · by_cases hl : larger state
        · simpa only [ite_eq_right he, ite_eq_left hl] using hWeight
        · simp only [ite_eq_right he, ite_eq_right hl, Std.le_refl]
    change (if event state then weight else 0) + rowMass event rest ≤
      (if larger state then weight else 0) + rowMass larger rest
    exact Std.le_trans (OrderedAdd.add_le_left hHead _) (OrderedAdd.add_le_right _ hRest)

theorem eventMass_le_of_implication [Semiring Weight] [LE Weight] [Std.IsPreorder Weight]
    [OrderedAdd Weight] (law : FiniteLaw Exo Weight) (event larger : Exo → Prop)
    [DecidablePred event] [DecidablePred larger] (implies : ∀ state, event state → larger state) :
    eventMass law event ≤ eventMass law larger :=
  rows_monotone law.rows event larger implies law.nonnegative

theorem eventMass_eq_of_equivalence [Add Weight] [Zero Weight] [One Weight] [LE Weight]
    (law : FiniteLaw Exo Weight) (event other : Exo → Prop)
    [decideEvent : DecidablePred event] [decideOther : DecidablePred other]
    (equivalent : ∀ state, event state ↔ other state) :
    eventMass law event = eventMass law other := by
  have same : event = other := funext fun state => propext (equivalent state)
  subst other
  rw [show decideEvent = decideOther from Subsingleton.elim _ _]

/-- Clamping variables at their factual values preserves every output at that
exogenous state. The topological order certifies termination for any finite DAG. -/
theorem runHard_eq_factual_of_agreement {graph : Graph Var}
    (model : Model Value Exo graph) (state : Exo) (hard : HardIntervention Value)
    (agrees : ∀ x a, hard x = some a → a = runHard model state (fun _ => none) x) :
    ∀ x, runHard model state hard x = runHard model state (fun _ => none) x := by
  intro x
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun y => runHard model state hard y = runHard model state (fun _ => none) y) x ?_
  intro x ih
  cases hc : hard x with
  | some a =>
    conv =>
      lhs
      rw [runHard, hc]
    exact agrees x a hc
  | none =>
    conv =>
      lhs
      rw [runHard, hc]
    conv =>
      rhs
      rw [runHard]
    change model.mechanism x state (fun p _ => runHard model state hard p) =
      model.mechanism x state (fun p _ => runHard model state (fun _ => none) p)
    apply congrArg (model.mechanism x state)
    funext p edge
    exact ih p (graph.parentBefore edge)

/-- Build the single hard intervention corresponding to Q[S](v). -/
def clampOutside (retained : Var → Prop) [DecidablePred retained] (row : Valuation Value) :
    HardIntervention Value :=
  fun x => if retained x then none else some (row x)

/-- A consistent collection of mechanism row constraints is precisely the event
whose probability is the ordinary intervention kernel. The full row supplies
one common value for every variable, including parents of retained variables. -/
theorem kernel_event_iff_parent_constraints {graph : Graph Var}
    (model : Model Value Exo graph) (state : Exo)
    (retained : Var → Prop) [DecidablePred retained] (row : Valuation Value) :
    (∀ x, retained x → runHard model state (clampOutside retained row) x = row x) ↔
    (∀ x, retained x → model.mechanism x state (fun p _ => row p) = row x) := by
  have outside (x : Var) (hx : ¬ retained x) :
      runHard model state (clampOutside retained row) x = row x := by
    rw [runHard]
    simp only [clampOutside, ite_eq_right hx]
  have inside (x : Var) (hx : retained x) :
      runHard model state (clampOutside retained row) x =
        model.mechanism x state (fun p _ => runHard model state (clampOutside retained row) p) := by
    rw [runHard]
    simp only [clampOutside, ite_eq_left hx]
  constructor
  · intro h x hx
    have hAll (p : Var) : runHard model state (clampOutside retained row) p = row p := by
      by_cases hp : retained p
      · exact h p hp
      · exact outside p hp
    calc
      model.mechanism x state (fun p _ => row p) =
          model.mechanism x state (fun p _ => runHard model state (clampOutside retained row) p) := by
        apply congrArg (model.mechanism x state)
        funext p _
        exact (hAll p).symm
      _ = runHard model state (clampOutside retained row) x := (inside x hx).symm
      _ = row x := h x hx
  · intro h x _
    refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
      (C := fun y => runHard model state (clampOutside retained row) y = row y) x ?_
    intro y ih
    by_cases hy : retained y
    · rw [inside y hy, ← h y hy]
      apply congrArg (model.mechanism y state)
      funext p edge
      exact ih p (graph.parentBefore edge)
    · exact outside y hy

/-- Q accepts a retained set of endogenous variables and a full assignment.
It fixes only the outside variables, which define one hard intervention. -/
noncomputable def kernelMass [Add Weight] [Zero Weight] [One Weight] [LE Weight]
    {graph : Graph Var} (model : Model Value Exo graph)
    (law : FiniteLaw Exo Weight) (retained : Var → Prop) (row : Valuation Value) : Weight := by
  classical
  exact eventMass law (fun state => ∀ x, retained x →
    runHard model state (clampOutside retained row) x = row x)

noncomputable def observedMass [Add Weight] [Zero Weight] [One Weight] [LE Weight]
    {graph : Graph Var} (model : Model Value Exo graph)
    (law : FiniteLaw Exo Weight) (row : Valuation Value) : Weight := by
  classical
  exact eventMass law (fun state => ∀ x, runHard model state (fun _ => none) x = row x)

/-- Finite-weight version of Q[S](v) ≥ P(v) in PAG Appendix C.
It follows from unit-level consistency and does not need any independence. -/
theorem observed_le_kernel [Semiring Weight] [LE Weight] [Std.IsPreorder Weight]
    [OrderedAdd Weight] {graph : Graph Var} (model : Model Value Exo graph)
    (law : FiniteLaw Exo Weight) (retained : Var → Prop) (row : Valuation Value) :
    observedMass model law row ≤ kernelMass model law retained row := by
  classical
  unfold observedMass kernelMass
  apply eventMass_le_of_implication
  intro state hFactual x _
  have agrees : ∀ y a,
      clampOutside retained row y = some a →
      a = runHard model state (fun _ => none) y := by
    intro y a ha
    by_cases hr : retained y
    · simp only [clampOutside, ite_eq_left hr, reduceCtorEq] at ha
    · simp only [clampOutside, ite_eq_right hr, Option.some.injEq] at ha
      exact ha.symm.trans (hFactual y).symm
  exact (runHard_eq_factual_of_agreement model state _ agrees x).trans (hFactual x)

theorem positive_kernel_of_positive_observation [Semiring Weight] [LE Weight] [LT Weight]
    [Std.IsPreorder Weight] [Std.LawfulOrderLT Weight] [OrderedAdd Weight] {graph : Graph Var}
    (model : Model Value Exo graph) (law : FiniteLaw Exo Weight) (retained : Var → Prop)
    (row : Valuation Value) (h : 0 < observedMass model law row) :
    0 < kernelMass model law retained row := by
  exact Std.lt_of_lt_of_le h (observed_le_kernel model law retained row)

/-- In a fixed graph Q[S](v) depends only on the retained row and the values
of external parents. This uses no independence assumption. -/
theorem kernelMass_eq_of_equal_retained_and_external_rows [Add Weight] [Zero Weight] [One Weight]
    [LE Weight] {graph : Graph Var}
    (model : Model Value Exo graph) (law : FiniteLaw Exo Weight)
    (retained : Var → Prop) (row other : Valuation Value)
    (hIn : ∀ x, retained x → row x = other x)
    (hOut : ∀ p, (¬ retained p) →
      (∃ x, retained x ∧ graph.parent p x) → row p = other p) :
    kernelMass model law retained row = kernelMass model law retained other := by
  classical
  unfold kernelMass
  apply eventMass_eq_of_equivalence
  intro state
  rw [kernel_event_iff_parent_constraints, kernel_event_iff_parent_constraints]
  have sameMechanism (x : Var) (hx : retained x) :
      model.mechanism x state (fun p _ => row p) =
        model.mechanism x state (fun p _ => other p) := by
    apply congrArg (model.mechanism x state)
    funext p hp
    by_cases h : retained p
    · exact hIn p h
    · exact hOut p h ⟨x, hx, hp⟩
  constructor
  · intro h x hx
    rw [← sameMechanism x hx, ← hIn x hx]
    exact h x hx
  · intro h x hx
    rw [sameMechanism x hx, hIn x hx]
    exact h x hx

/-- The pointwise compiler theorem lifts to finite probabilities without
changing the exogenous distribution or assuming cross-world independence. -/
theorem compiled_event_mass [Add Weight] [Zero Weight] [One Weight] [LE Weight] {n : Nat} {graph : Graph Var}
    (model : Model Value Exo graph) (law : FiniteLaw Exo Weight)
    (plan : WorldPlan Value n) (atoms : List (WorldAtom Value n)) :
    letI := Classical.propDecidable
    eventMass law (fun state => termEventHolds model state (atoms.map (compileAtom graph plan))) =
    eventMass law (fun state => worldEventHolds (runWorld (runHard model state) plan) atoms) := by
  classical
  exact eventMass_eq_of_equivalence law _ _ (fun state => compiled_event_iff model state plan atoms)

#print axioms runHard_eq_factual_of_agreement
#print axioms kernel_event_iff_parent_constraints
#print axioms kernelMass_eq_of_equal_retained_and_external_rows
#print axioms observed_le_kernel
#print axioms positive_kernel_of_positive_observation
#print axioms compiled_event_mass

end CtfLean.KernelSemantics
