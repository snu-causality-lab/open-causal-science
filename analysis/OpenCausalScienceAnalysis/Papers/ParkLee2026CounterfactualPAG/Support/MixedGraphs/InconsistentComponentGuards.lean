import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermDAGEvaluation
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! With a fresh selected assignment and unused error values, an inconsistent
component's perturbation vanishes at every ordinary kernel row. -/

namespace CtfLean.InconsistentComponentGuards

open WorldTerms TermDAGEvaluation
open scoped BigOperators

universe u v
variable {V : Type u} {Value : V → Type v} {graph : Graph V} {retained : V → Prop}

private theorem nodeSetting_evaluates (dag : TermDAG Value graph retained)
    (assignment : Assignment Value retained) (agrees : AgreesWithQuery dag assignment)
    (x : V) (hx : retained x) : (dag.nodeSetting x hx).value assignment = assignment x hx := by
  unfold TermDAG.nodeSetting
  split
  · rename_i a queried
    exact (agrees x hx a queried).symm
  · rfl

private theorem argSetting_evaluates (dag : TermDAG Value graph retained)
    (assignment : Assignment Value retained) (agrees : AgreesWithQuery dag assignment)
    (x : V) (hx : retained x) (p : V) (edge : graph.parent p x) :
    (dag.argSetting x hx p edge).value assignment = (dag.args x hx p edge).value assignment := by
  unfold TermDAG.argSetting
  cases dag.args x hx p edge with
  | named => rfl
  | node inScope => exact nodeSetting_evaluates dag assignment agrees p inScope

private theorem requested_settings_distinguished
    (dag : TermDAG Value graph retained) (block : V → Prop) (assignment : Assignment Value retained)
    (fresh : ∀ x (hx : retained x) a, Requested dag block x (.node hx) →
      Requested dag block x (.named a) → assignment x hx ≠ a) :
    ∀ x first second, Requested dag block x first → Requested dag block x second →
      first.value assignment = second.value assignment → first = second := by
  intro x first second firstIn secondIn equal
  cases first with
  | named a =>
    cases second with
    | named b => exact congrArg Argument.named equal
    | node hx => exact (fresh x hx a secondIn firstIn equal.symm).elim
  | node hx =>
    cases second with
    | named b => exact (fresh x hx b firstIn secondIn equal).elim
    | node inRetained => rfl

/-- If one common row matches every requested parent slot and has either the
selected output or the error at each retained node in the block, then the
component has no conflicting symbolic settings. The error cannot occur at
an output that is itself requested as a parent. -/
theorem consistent_of_active_guards
    (dag : TermDAG Value graph retained) (block : V → Prop)
    (assignment : Assignment Value retained) (agrees : AgreesWithQuery dag assignment)
    (fresh : ∀ x (hx : retained x) a, Requested dag block x (.node hx) →
      Requested dag block x (.named a) → assignment x hx ≠ a)
    (error row : Valuation Value)
    (errorOutsideParents : ∀ x (hx : retained x), block x → ∀ p (edge : graph.parent p x),
      (dag.args x hx p edge).value assignment ≠ error p)
    (active : ∀ x (hx : retained x), block x →
      (∀ p (edge : graph.parent p x), row p = (dag.args x hx p edge).value assignment) ∧
      (row x = assignment x hx ∨ row x = error x)) :
    SymbolicallyConsistent dag block := by
  have parentMatches (x : V) (setting : Argument Value retained x)
      (parent : ∃ (y : V) (hy : retained y), block y ∧ ∃ edge : graph.parent x y,
        setting = dag.argSetting y hy x edge) : row x = setting.value assignment ∧ row x ≠ error x := by
    obtain ⟨y, hy, inside, edge, rfl⟩ := parent
    have rowMatches := (active y hy inside).1 x edge
    exact ⟨rowMatches.trans (argSetting_evaluates dag assignment agrees y hy x edge).symm,
      fun bad => errorOutsideParents y hy inside x edge (rowMatches.symm.trans bad)⟩
  have outputMatches (x : V) (hx : retained x) (inside : block x) (notError : row x ≠ error x) :
      row x = (dag.nodeSetting x hx).value assignment :=
    ((active x hx inside).2.resolve_right notError).trans (nodeSetting_evaluates dag assignment agrees x hx).symm
  intro x first second firstReq secondReq
  apply requested_settings_distinguished dag block assignment fresh x first second firstReq secondReq
  rcases firstReq with ⟨hx, firstInside, rfl⟩ | firstParent <;>
    rcases secondReq with ⟨hy, secondInside, rfl⟩ | secondParent
  · rfl
  · have rowMatches := parentMatches x second secondParent
    exact (outputMatches x hx firstInside rowMatches.2).symm.trans rowMatches.1
  · have rowMatches := parentMatches x first firstParent
    exact rowMatches.1.symm.trans (outputMatches x hy secondInside rowMatches.2)
  · exact (parentMatches x first firstParent).1.symm.trans (parentMatches x second secondParent).1

/-- The local shift of a controlled row moment, up to normalization. -/
noncomputable def guardedContrast (dag : TermDAG Value graph retained) {block : Finset V}
    (inside : ∀ x ∈ block, retained x) (assignment : Assignment Value retained)
    (error row : Valuation Value) (x : ↥block) : ℝ := by
  classical
  exact if ∀ p (edge : graph.parent p x.val), row p =
      (dag.args x.val (inside x.val x.property) p edge).value assignment then
    (if row x.val = assignment x.val (inside x.val x.property) then 1 else 0) -
      (if row x.val = error x.val then 1 else 0)
    else 0

/-- A perturbation supported on the selected node rows changes no controlled
row moment of an inconsistent component. This is the vanishing product in
Appendix G. The scale can include any per-variable normalizing constants. -/
theorem guarded_product_zero_of_inconsistent
    (dag : TermDAG Value graph retained) (block : Finset V) (inside : ∀ x ∈ block, retained x)
    (assignment : Assignment Value retained) (agrees : AgreesWithQuery dag assignment)
    (fresh : ∀ x (hx : retained x) a, Requested dag (· ∈ block) x (.node hx) →
      Requested dag (· ∈ block) x (.named a) → assignment x hx ≠ a)
    (error : Valuation Value)
    (errorOutsideParents : ∀ x (hx : retained x), x ∈ block → ∀ p (edge : graph.parent p x),
      (dag.args x hx p edge).value assignment ≠ error p)
    (inconsistent : ¬ SymbolicallyConsistent dag (· ∈ block))
    (row : Valuation Value) (scale : ↥block → ℝ) :
    ∏ x : ↥block, scale x * guardedContrast dag inside assignment error row x = 0 := by
  classical
  by_contra difference
  apply inconsistent
  apply consistent_of_active_guards dag (· ∈ block) assignment agrees fresh error row errorOutsideParents
  intro x hx member
  let site : ↥block := ⟨x, member⟩
  have nonzero : guardedContrast dag inside assignment error row site ≠ 0 := by
    intro zero
    exact difference (Finset.prod_eq_zero (Finset.mem_univ site) (by rw [zero, mul_zero]))
  have parents : ∀ p (edge : graph.parent p x), row p = (dag.args x hx p edge).value assignment := by
    by_contra absent
    exact nonzero (by simp [guardedContrast, site, absent])
  refine ⟨parents, ?_⟩
  by_contra absent
  have noOutput := fun eq => absent (Or.inl eq)
  have noError := fun eq => absent (Or.inr eq)
  apply nonzero
  change (if ∀ p (edge : graph.parent p x), row p = (dag.args x hx p edge).value assignment then
    (if row x = assignment x hx then (1 : ℝ) else 0) - (if row x = error x then 1 else 0) else 0) = 0
  rw [ite_eq_left parents, ite_eq_right noOutput, ite_eq_right noError, sub_self]

#print axioms consistent_of_active_guards
#print axioms guarded_product_zero_of_inconsistent

end CtfLean.InconsistentComponentGuards
