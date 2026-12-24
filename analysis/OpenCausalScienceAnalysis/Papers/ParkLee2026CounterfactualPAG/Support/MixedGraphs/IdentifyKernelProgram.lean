import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IdentifyTrace
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.KernelPrograms

/-! An accepted, eligible Identify trace on a particular supplied experiment
returns an arithmetic program for the ordinary target kernel. -/

namespace CtfLean.IdentifyKernelProgram

open WorldTerms FiniteExogenous KernelSemantics DistrictRecovery
open IntrinsicSinks IntrinsicKernelPath IdentifyTrace SourceCoordinates KernelPrograms

universe v w e
variable {V : Type} {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}

/-- Compile the finite recovery path certified by this accepted trace. Run
the program on that experiment's own kernel, over any finite concrete alphabet. -/
theorem accepted_trace_has_kernel_program (enumeration : Enumerated V)
    {source : List V} {target : V → Prop} {reductions : Nat}
    (eligible : ∀ x, target x → x ∈ source) (connected : District (ambient graph bidirected) target target)
    (trace : Run (ambient graph bidirected) (fun x => x ∈ source) target true reductions) :
    ∃ program : Program V, ∀ [DecidableEq V] (Value : V → Type v) (reference : ReferenceValues Value)
      (model : RealWeights.PositiveModel.{v,w} Value graph bidirected),
      evaluate (values reference) program (modelKernel model source) =
        kernelMass model.mechanism.toModel model.law target := by
  obtain ⟨entries, all⟩ := enumeration
  have intrinsic := (trace_succeeds_iff_intrinsic eligible connected graph.rank
    (fun {_ _} edge => graph.parentBefore edge) entries all trace).mp rfl
  obtain ⟨nodes, members, path⟩ := intrinsic_has_recovery_path ⟨entries, all⟩ intrinsic
  obtain ⟨program, specification⟩ := program_for_path path
  refine ⟨program, ?_⟩
  intro _ Value reference model
  simpa only [modelKernel, members] using specification Value reference model

/-- A recovered factor expression names the experiment it reads and its
arithmetic program. Both choices are independent of probabilities and names. -/
structure SourceProgram (Experiment : Type e) (V : Type) where
  experiment : Experiment
  operations : Program V

/-- Run a factor's program on its designated experiment in the input data. -/
def SourceProgram.evaluate {Experiment : Type e} {Value : V → Type v} [DecidableEq V]
    {Weight : Type} [Add Weight] [Zero Weight] [Mul Weight] [Div Weight] [One Weight]
    (program : SourceProgram Experiment V) (reference : ReferenceValues Value)
    (data : Experiment → Kernel Value Weight) : Kernel Value Weight :=
  KernelPrograms.evaluate (values reference) program.operations (data program.experiment)

/-- One eligible accepted test supplies a single data-only ordinary-kernel
program that works over every finite alphabet without rebuilding the path. -/
theorem accepted_experiment_has_source_program {Experiment : Type} (experimentNodes : Experiment → List V)
    (enumeration : Enumerated V) {target : V → Prop}
    (connected : District (ambient graph bidirected) target target)
    (accepts : ∃ q, (∀ x, target x → x ∈ experimentNodes q) ∧ ∃ reductions,
      Run (ambient graph bidirected) (fun x => x ∈ experimentNodes q) target true reductions) :
    ∃ program : SourceProgram Experiment V, ∀ [DecidableEq V] (Value : V → Type v)
      (reference : ReferenceValues Value) (model : RealWeights.PositiveModel.{v,w} Value graph bidirected),
      program.evaluate reference (RealWeights.supplied experimentNodes model) =
        kernelMass model.mechanism.toModel model.law target := by
  obtain ⟨q, eligible, _, trace⟩ := accepts
  obtain ⟨operations, specification⟩ := accepted_trace_has_kernel_program enumeration eligible connected trace
  refine ⟨⟨q, operations⟩, ?_⟩
  intro _ Value reference model
  exact specification Value reference model

#print axioms accepted_trace_has_kernel_program
#print axioms accepted_experiment_has_source_program

end CtfLean.IdentifyKernelProgram
