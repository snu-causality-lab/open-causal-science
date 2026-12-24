import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SourceTauCoordinates

/-! An ordinary kernel uses only actual joint tau coordinates whose
blocks are contained in its retained variables. -/

namespace CtfLean.RestrictedTauKernels

open WorldTerms FiniteExogenous KernelSemantics CompleteMomentLabels
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource SourceCoordinates
open ControlledTau EvidenceTauRealization SourceTauCoordinates

variable {V : Type}
variable {Value : V → Type} {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}

private theorem fixSeq_subset {G : IntrinsicSinks.Graph V} {start finish : V → Prop} {order : List V}
    (fixes : FixSeq G start order finish) : ∀ v, finish v → start v := by
  induction fixes with
  | nil => exact fun _ inside => inside
  | cons _ _ ih => exact fun v inside => (ih v inside).1

theorem intrinsic_subset_initial {G : IntrinsicSinks.Graph V} {initial block : V → Prop}
    (intrinsic : Intrinsic G initial block) : ∀ v, block v → initial v := by
  obtain ⟨_, _, fixes, _, _, found⟩ := intrinsic
  exact fun v inside => fixSeq_subset fixes v ((found v).mp inside).1

variable [Fintype V] [DecidableEq V]

/-- Use a single retaining experiment to apply exactly the checked source
semantics to the ordinary kernel of an arbitrary retained block. -/
noncomputable def retainingExperiment (retained : V → Prop) (_ : Unit) : List V :=
  open Classical in (Finset.univ.filter retained).toList

omit [DecidableEq V] in
theorem mem_retainingExperiment (retained : V → Prop) (q : Unit) (v : V) :
    v ∈ retainingExperiment retained q ↔ retained v := by
  classical
  simp [retainingExperiment]

omit [DecidableEq V] in
theorem district_intrinsic_in_retainingExperiment
    {retained block : V → Prop} (district : District (ambient graph bidirected) retained block) :
    IsSuppliedIntrinsic graph bidirected (retainingExperiment retained) block := by
  refine ⟨(), [], retained, ?_, district⟩
  have same : (fun x => x ∈ retainingExperiment retained ()) = retained :=
    funext fun x => propext (mem_retainingExperiment retained () x)
  rw [same]
  exact .nil

theorem kernel_eq_of_tau_agreement_within
    (vertices : Enumerated V) (reference : ReferenceValues Value) (retained : V → Prop)
    (first second : RealWeights.PositiveModel.{0,0} Value graph bidirected)
    (same : ∀ i : Key (admissible := Connected bidirected) (graph := graph) reference.reference,
      (∀ v, v ∈ i.1.val → retained v) →
        actualTau bidirected reference.reference first i = actualTau bidirected reference.reference second i) :
    ∀ row, kernelMass first.mechanism.toModel first.law retained row =
      kernelMass second.mechanism.toModel second.law retained row := by
  let experimentNodes := retainingExperiment retained
  have supplied : RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second := by
    apply (supplied_eq_iff_available_tau_eq (experimentNodes := experimentNodes)
      (reference := reference) vertices first second).mpr
    intro cell
    apply same
    intro v member
    obtain ⟨q, intrinsic⟩ := cell.intrinsic
    exact (mem_retainingExperiment retained q v).mp
      (intrinsic_subset_initial intrinsic v ((mem_cellKey cell v).mp member))
  intro row
  have atRow := congrFun (congrFun supplied ()) row
  have sameRetained : (fun v => v ∈ experimentNodes ()) = retained :=
    funext fun v => propext (mem_retainingExperiment retained () v)
  change kernelMass first.mechanism.toModel first.law (fun v => v ∈ experimentNodes ()) row =
    kernelMass second.mechanism.toModel second.law (fun v => v ∈ experimentNodes ()) row at atRow
  rwa [sameRetained] at atRow

#print axioms intrinsic_subset_initial
#print axioms district_intrinsic_in_retainingExperiment
#print axioms kernel_eq_of_tau_agreement_within

end CtfLean.RestrictedTauKernels
