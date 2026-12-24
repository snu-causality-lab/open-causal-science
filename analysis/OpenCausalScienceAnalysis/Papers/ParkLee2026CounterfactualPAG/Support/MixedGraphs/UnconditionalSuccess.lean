import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IntrinsicSource
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermDAGEvaluation

/-! The positive identification branch for a normalized term DAG with one
node per retained variable and consistent, available components. -/

namespace CtfLean.UnconditionalSuccess

open WorldTerms KernelSemantics KernelFactorization FiniteExogenous
open IntrinsicSource IntrinsicKernelPath TermDAGEvaluation
open Lean.Grind

universe v w z

variable {Var : Type} {Value : Var → Type v} {graph : Graph Var}
variable {First : Type w} {Second : Type z} {Experiment : Type} {Weight : Type}
variable {bidirected : Var → Var → Prop} {retained : Var → Prop}

/-- For the success branch, agreement on the supplied experiments implies
agreement on the original normalized event. District partitions, assignments
and intrinsic recovery paths are obtained from the graph and finite domains. -/
theorem normalized_event_identified [Field Weight] [LE Weight] [LT Weight]
    [Std.IsPreorder Weight] [Std.LawfulOrderLT Weight] [OrderedAdd Weight]
    (experimentNodes : Experiment → List Var) (variables : Enumerated Var)
    (reference : SourceCoordinates.ReferenceValues Value)
    (dag : TermDAG Value graph retained) (atoms : List (TermAtom Value graph))
    (represents : Represents dag atoms)
    (consistent : ∀ block, IntrinsicSinks.District (ambient graph bidirected) retained block →
      SymbolicallyConsistent dag block)
    (available : ∀ block, IntrinsicSinks.District (ambient graph bidirected) retained block →
      IsSuppliedIntrinsic graph bidirected experimentNodes block)
    (first : LocalModel Value First graph) (second : LocalModel Value Second graph)
    (firstLaw : FiniteLaw First Weight) (secondLaw : FiniteLaw Second Weight)
    (firstCompatible : Compatible first firstLaw bidirected)
    (secondCompatible : Compatible second secondLaw bidirected)
    (firstPositive : ∀ row, observedMass first.toModel firstLaw row > 0)
    (secondPositive : ∀ row, observedMass second.toModel secondLaw row > 0)
    (sourcesAgree : ∀ q row, kernelMass first.toModel firstLaw (fun x => x ∈ experimentNodes q) row =
      kernelMass second.toModel secondLaw (fun x => x ∈ experimentNodes q) row) :
    mass firstLaw (fun state => termEventHolds first.toModel state atoms) =
      mass secondLaw (fun state => termEventHolds second.toModel state atoms) := by
  obtain ⟨entries, complete⟩ := variables
  obtain ⟨blocks, actual, cover, separated⟩ :=
    districts_exist entries complete (ambient graph bidirected) retained
  have domains (x : Var) : Enumerated (Value x) := by
    refine ⟨reference.reference x :: reference.other x, ?_⟩
    intro a
    by_cases h : a = reference.reference x
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (reference.includesAllOthers x a h)
  obtain ⟨assignments, nodup, covers⟩ :=
    finite_query_assignments dag ⟨entries, complete⟩ domains reference.reference
  have firstEvent : (fun state => termEventHolds first.toModel state atoms) = dag.holds first.toModel :=
    funext fun s => propext (termEventHolds_iff_dag dag atoms represents first.toModel s)
  have secondEvent : (fun state => termEventHolds second.toModel state atoms) =
      dag.holds second.toModel :=
    funext fun s => propext (termEventHolds_iff_dag dag atoms represents second.toModel s)
  have hCover (x : Var) : retained x ↔ unionOf blocks x := Iff.of_eq (congrFun cover.symm x)
  have hConsistent (block : Var → Prop) (h : block ∈ blocks) : SymbolicallyConsistent dag block :=
    consistent block (actual block h)
  rw [firstEvent, secondEvent,
    dag_event_mass_eq_kernel_sum dag first firstLaw bidirected firstCompatible blocks separated
      hCover hConsistent assignments nodup covers reference.reference,
    dag_event_mass_eq_kernel_sum dag second secondLaw bidirected secondCompatible blocks separated
      hCover hConsistent assignments nodup covers reference.reference]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assignment _
  apply congrArg List.prod
  apply List.map_congr_left
  intro block membership
  exact intrinsic_kernel_eq_of_supplied_eq experimentNodes ⟨entries, complete⟩ reference first second
    firstLaw secondLaw firstCompatible secondCompatible firstPositive secondPositive sourcesAgree
    (available block (actual block membership)) _

#print axioms normalized_event_identified

end CtfLean.UnconditionalSuccess
