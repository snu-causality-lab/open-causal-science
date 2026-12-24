import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IntrinsicKernelPath
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RealWeights

/-! Finite sum and ratio programs evaluate ordinary kernels using only the
input kernel table. Topological reordering leaves no numerical instruction. -/

namespace CtfLean.KernelPrograms

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization SinkKernels
open DistrictRecovery SourceCoordinates IntrinsicKernelPath

universe v w
variable {V : Type} {Value : V → Type v}
variable {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}

abbrev Kernel (Value : V → Type v) (Weight : Type) := Valuation Value → Weight

/-- The arithmetic instructions of kernel recovery. In `district`, `order`
is the reverse topological input order and `retained` lists the district. -/
inductive Instruction (V : Type)
  | marginal (coordinate : V)
  | district (order retained : List V)

abbrev Program (V : Type) := List (Instruction V)

variable [DecidableEq V]

private def overwrite (row : Valuation Value) (coordinate : V) (value : Value coordinate) : Valuation Value :=
  fun x => if h : coordinate = x then h ▸ value else row x

private theorem overwrite_eq (row : Valuation Value) (coordinate : V) (value : Value coordinate) :
    overwrite row coordinate value = setValue row coordinate value := by
  funext x
  by_cases same : x = coordinate
  · subst x
    simp [overwrite]
  · rw [setValue_other row value same]
    simp [overwrite, Ne.symm same]

/-- Sum one input coordinate over the explicitly listed finite domain. -/
def marginal {Weight : Type} [Add Weight] [Zero Weight] (values : ∀ x, List (Value x))
    (coordinate : V) (input : Kernel Value Weight) : Kernel Value Weight :=
  fun row => ((values coordinate).map (fun value => input (overwrite row coordinate value))).sum

/-- Multiply the selected prefix ratios of an input kernel. Each successive
prefix is computed by summing a directed sink of the preceding prefix. -/
def district {Weight : Type} [Add Weight] [Zero Weight] [Mul Weight] [Div Weight] [One Weight]
    (values : ∀ x, List (Value x)) (retained : List V) : List V → Kernel Value Weight → Kernel Value Weight
  | [], _ => fun _ => 1
  | head :: tail, input =>
      let smaller := marginal values head input
      fun row =>
        (if head ∈ retained then input row / smaller row else 1) * district values retained tail smaller row

/-- Replay the arithmetic instructions on a supplied ordinary kernel. -/
def evaluate {Weight : Type} [Add Weight] [Zero Weight] [Mul Weight] [Div Weight] [One Weight]
    (values : ∀ x, List (Value x)) : Program V → Kernel Value Weight → Kernel Value Weight
  | [], input => input
  | .marginal coordinate :: rest, input => evaluate values rest (marginal values coordinate input)
  | .district order retained :: rest, input => evaluate values rest (district values retained order input)

/-- Enumerate each finite value sort using the supplied reference and its
other values. Reference choices affect enumeration only. -/
def values (reference : ReferenceValues Value) (x : V) : List (Value x) :=
  reference.reference x :: reference.other x

omit [DecidableEq V] in
theorem values_nodup (reference : ReferenceValues Value) (x : V) : (values reference x).Nodup :=
  List.nodup_cons.mpr ⟨reference.excludesReference x, reference.distinct x⟩

omit [DecidableEq V] in
theorem values_complete (reference : ReferenceValues Value) (x : V) (a : Value x) :
    a ∈ values reference x := by
  by_cases equal : a = reference.reference x
  · exact List.mem_cons.mpr (Or.inl equal)
  · exact List.mem_cons_of_mem _ (reference.includesAllOthers x a equal)

variable (reference : ReferenceValues Value)
variable (model : RealWeights.PositiveModel.{v,w} Value graph bidirected)

/-- Every arithmetic operation consumes and returns a full ordinary
intervention kernel, including its fixed inputs. -/
noncomputable abbrev modelKernel (model : RealWeights.PositiveModel.{v,w} Value graph bidirected) (nodes : List V) : Kernel Value ℝ :=
  kernelMass model.mechanism.toModel model.law (fun x => x ∈ nodes)

private theorem marginal_correct {head : V} {tail : List V} (notInTail : head ∉ tail)
    (sink : IsSink graph (fun x => x ∈ head :: tail) head) :
    marginal (values reference) head (modelKernel model (head :: tail)) = modelKernel model tail := by
  funext row
  simpa only [modelKernel, marginal, overwrite_eq] using
    (kernel_tail_from_head model.mechanism.toModel model.law notInTail sink (values reference head)
      (values_nodup reference head) (values_complete reference head) row).symm

private theorem district_eval_eq_ratios {order : List V} (sorted : SinkOrder graph order)
    (retained : List V) (row : Valuation Value) :
    district (values reference) retained order (modelKernel model order) row =
      districtRatios (fun nodes => modelKernel model nodes row) (fun x => x ∈ retained) order := by
  induction sorted with
  | nil => rfl
  | @cons head tail notInTail sink _ ih =>
    rw [district, districtRatios, marginal_correct reference model notInTail sink]
    dsimp only
    rw [ih]
    by_cases member : head ∈ retained
    · rw [ite_eq_left member, ite_eq_left member]
    · rw [ite_eq_right member, ite_eq_right member]

private theorem district_correct {order retained : List V} (sorted : SinkOrder graph order)
    (included : ∀ x, x ∈ retained → x ∈ order)
    (separated : Nonadjacent bidirected (fun x => x ∈ retained) (fun x => x ∈ order ∧ x ∉ retained)) :
    district (values reference) retained order (modelKernel model order) = modelKernel model retained := by
  have chosen : (fun x => x ∈ order ∧ x ∈ retained) = (fun x => x ∈ retained) :=
    funext fun x => propext ⟨And.right, fun h => ⟨included x h, h⟩⟩
  have separated' : Nonadjacent bidirected (fun x => x ∈ order ∧ x ∈ retained)
      (fun x => x ∈ order ∧ ¬ x ∈ retained) := by
    rwa [chosen]
  funext row
  rw [district_eval_eq_ratios reference model sorted]
  have direct := districtRatios_eq_kernel model.mechanism model.law bidirected model.independent
    (fun x => x ∈ retained) row (model.positive row) order separated'
  simpa only [modelKernel, chosen] using direct

/-- The computed marginal step on the actual graph of a positive model. -/
theorem marginal_modelKernel {head : V} {tail : List V} (notInTail : head ∉ tail)
    (sink : IsSink graph (fun x => x ∈ head :: tail) head) :
    marginal (values reference) head (modelKernel model (head :: tail)) = modelKernel model tail :=
  marginal_correct reference model notInTail sink

/-- The computed district step on the actual graph of a positive model. -/
theorem district_modelKernel {order retained : List V} (sorted : SinkOrder graph order)
    (included : ∀ x, x ∈ retained → x ∈ order)
    (separated : Nonadjacent bidirected (fun x => x ∈ retained) (fun x => x ∈ order ∧ x ∉ retained)) :
    district (values reference) retained order (modelKernel model order) = modelKernel model retained :=
  district_correct reference model sorted included separated

omit [DecidableEq V] in
/-- A checked graphical recovery path compiles to a finite input-only
program. The same program works for every compatible positive SCM and
for every finite alphabet, independently of its probabilities. -/
theorem program_for_path {start finish : List V} (path : KernelPath graph bidirected start finish) :
    ∃ program : Program V, ∀ [DecidableEq V] (Value : V → Type v) (reference : ReferenceValues Value)
      (model : RealWeights.PositiveModel.{v,w} Value graph bidirected),
      evaluate (values reference) program (modelKernel model start) = modelKernel model finish := by
  induction path with
  | refl nodes =>
    refine ⟨[], ?_⟩
    intro _ _ _ _
    rfl
  | @step start next finish move _ ih =>
    obtain ⟨rest, runRest⟩ := ih
    cases move with
    | reorder same =>
      refine ⟨rest, ?_⟩
      intro _ Value reference model
      have equality : (fun x => x ∈ start) = (fun x => x ∈ next) := funext fun x => propext (same x)
      have sameKernel : modelKernel model start = modelKernel model next := by
        simp only [modelKernel, equality]
      exact (congrArg (evaluate (values reference) rest) sameKernel).trans (runRest Value reference model)
    | @sink head tail notInTail sink =>
      refine ⟨.marginal head :: rest, ?_⟩
      intro _ Value reference model
      rw [evaluate, marginal_correct reference model notInTail sink]
      exact runRest Value reference model
    | district sorting included separated =>
      refine ⟨.district start next :: rest, ?_⟩
      intro _ Value reference model
      rw [evaluate, district_correct reference model sorting included separated]
      exact runRest Value reference model

#print axioms program_for_path

end CtfLean.KernelPrograms
