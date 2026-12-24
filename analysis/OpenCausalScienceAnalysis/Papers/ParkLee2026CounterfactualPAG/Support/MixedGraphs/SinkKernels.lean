import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteEventSums

/-! Marginalizing a directed sink in an ordinary hard-intervention kernel. -/

namespace CtfLean.SinkKernels

open WorldTerms KernelSemantics KernelFactorization FiniteEventSums FiniteExogenous
open Lean.Grind

universe u v w r
variable {Var : Type u} {Value : Var → Type v} {Exo : Type w} {graph : Graph Var} {Scalar : Type}

def erase (retained : Var → Prop) (sink : Var) : Var → Prop :=
  fun x => retained x ∧ x ≠ sink

structure IsSink (graph : Graph Var) (retained : Var → Prop) (sink : Var) : Prop where
  contains : retained sink
  noChild : ∀ x, retained x → ¬ graph.parent sink x

noncomputable def setValue (row : Valuation Value) (key : Var) (value : Value key) :
    Valuation Value := by
  classical
  exact fun x => if h : key = x then h ▸ value else row x

@[simp] theorem setValue_same (row : Valuation Value) (x : Var) (value : Value x) :
    setValue row x value x = value := by simp [setValue]

theorem setValue_other (row : Valuation Value) {key x : Var} (value : Value key)
    (different : x ≠ key) : setValue row key value x = row x := by
  simp [setValue, Ne.symm different]

private def rowEvent (model : Model Value Exo graph)
    (retained : Var → Prop) (row : Valuation Value) (state : Exo) : Prop :=
  ∀ x, retained x → model.mechanism x state (fun p _ => row p) = row x

private theorem kernelMass_eq_rowEvent [Add Scalar] [Zero Scalar] [One Scalar] [LE Scalar]
    (model : Model Value Exo graph) (law : FiniteLaw Exo Scalar)
    (retained : Var → Prop) (row : Valuation Value) :
    kernelMass model law retained row = mass law (rowEvent model retained row) := by
  classical
  unfold kernelMass mass
  exact eventMass_eq_of_equivalence law _ _
    (fun state => kernel_event_iff_parent_constraints model state retained row)

private theorem rowEvent_setSink (model : Model Value Exo graph) (retained : Var → Prop)
    (sink : Var) (isSink : IsSink graph retained sink) (row : Valuation Value)
    (value : Value sink) (state : Exo) :
    rowEvent model retained (setValue row sink value) state ↔
      rowEvent model (erase retained sink) row state ∧
        model.mechanism sink state (fun p _ => row p) = value := by
  have mechanism_same (x : Var) (hx : retained x) :
      model.mechanism x state (fun p _ => setValue row sink value p) =
        model.mechanism x state (fun p _ => row p) := by
    apply congrArg (model.mechanism x state)
    funext p hp
    apply setValue_other
    intro same
    subst p
    exact isSink.noChild x hx hp
  constructor
  · intro event
    constructor
    · rintro x ⟨hx, different⟩
      have eq := event x hx
      rw [mechanism_same x hx, setValue_other row value different] at eq
      exact eq
    · have eq := event sink isSink.contains
      rw [mechanism_same sink isSink.contains, setValue_same] at eq
      exact eq
  · rintro ⟨event, atSink⟩ x hx
    rw [mechanism_same x hx]
    by_cases same : x = sink
    · subst x
      simpa using atSink
    · rw [setValue_other row value same]
      exact event x ⟨hx, same⟩

/-- Ordinary kernel under any finitely additive scalar-valued law. The
row constraints equal hard-intervention evaluation pointwise. -/
def kernelProbability {Weight : Type r} [Add Weight] [Zero Weight] [One Weight] [LE Weight]
    (model : Model Value Exo graph) (law : FinitelyAdditiveProbability Exo Weight)
    (retained : Var → Prop) (row : Valuation Value) : Weight :=
  law.mass (rowEvent model retained row)

theorem kernelMass_eq_kernelProbability [Semiring Scalar] [LE Scalar] [Std.IsPreorder Scalar]
    [OrderedAdd Scalar] (model : Model Value Exo graph) (law : FiniteLaw Exo Scalar)
    (retained : Var → Prop) (row : Valuation Value) :
    kernelMass model law retained row = kernelProbability model (finiteProbability law) retained row :=
  kernelMass_eq_rowEvent model law retained row

/-- Summing the output dimension of a directed sink gives the kernel with
that variable additionally clamped. Its clamped value does not affect the result. -/
theorem kernelProbability_erase_sink_eq_sum {Weight : Type r} [Add Weight] [Zero Weight]
    [One Weight] [LE Weight] (model : Model Value Exo graph)
    (law : FinitelyAdditiveProbability Exo Weight)
    (retained : Var → Prop) (sink : Var) (isSink : IsSink graph retained sink)
    (values : List (Value sink)) (nodup : values.Nodup) (all : ∀ value, value ∈ values)
    (row : Valuation Value) :
    kernelProbability model law (erase retained sink) row =
      (values.map (fun value => kernelProbability model law retained (setValue row sink value))).sum := by
  have cover (state : Exo) : rowEvent model (erase retained sink) row state ↔
      ∃ value ∈ values, rowEvent model retained (setValue row sink value) state := by
    constructor
    · intro event
      let value := model.mechanism sink state (fun p _ => row p)
      exact ⟨value, all value, (rowEvent_setSink model retained sink isSink row value state).mpr
        ⟨event, rfl⟩⟩
    · rintro ⟨value, _, event⟩
      exact ((rowEvent_setSink model retained sink isSink row value state).mp event).1
  have unique (state : Exo) (a b : Value sink) (_ : a ∈ values) (_ : b ∈ values)
      (ha : rowEvent model retained (setValue row sink a) state)
      (hb : rowEvent model retained (setValue row sink b) state) : a = b := by
    have ea := ((rowEvent_setSink model retained sink isSink row a state).mp ha).2
    have eb := ((rowEvent_setSink model retained sink isSink row b state).mp hb).2
    exact ea.symm.trans eb
  exact probability_eq_sum_of_disjoint law values _ _ nodup cover unique

theorem kernelMass_erase_sink_eq_sum [Semiring Scalar] [LE Scalar] [Std.IsPreorder Scalar]
    [OrderedAdd Scalar] (model : Model Value Exo graph) (law : FiniteLaw Exo Scalar)
    (retained : Var → Prop) (sink : Var) (isSink : IsSink graph retained sink)
    (values : List (Value sink)) (nodup : values.Nodup) (all : ∀ value, value ∈ values)
    (row : Valuation Value) :
    kernelMass model law (erase retained sink) row =
      (values.map (fun value => kernelMass model law retained (setValue row sink value))).sum := by
  simp only [kernelMass_eq_kernelProbability]
  exact kernelProbability_erase_sink_eq_sum model (finiteProbability law) retained sink
    isSink values nodup all row

#print axioms kernelProbability_erase_sink_eq_sum
#print axioms kernelMass_erase_sink_eq_sum

end CtfLean.SinkKernels
