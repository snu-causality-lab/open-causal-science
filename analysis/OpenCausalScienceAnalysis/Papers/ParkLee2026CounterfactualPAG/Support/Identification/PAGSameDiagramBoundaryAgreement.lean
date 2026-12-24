import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGActualPrincipalBoundaryPath
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DistrictRecovery

/-! Negative boundary transport only needs equality within the
one compatible diagram that supplies the counterexample. -/

namespace CtfLean.PAGSameDiagramBoundaryAgreement

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion AridInducingPaths
open LEGResponseRepresentation NestedIntrinsicClosure FiniteExogenous WorldTerms KernelSemantics KernelFactorization
open DistrictRecovery PAGDistrictPartition PAGAncestralMarginal
open PAGOrdinaryActualBucketRemoval PAGOrdinaryBoundaryRemoval
open PAGActualPrincipalBoundaryPath PAGPrecedenceComponents PAGSemanticCircleBuckets

variable {V : Type} {reference actual mag : Diagram V} {graph : WorldTerms.Graph V}
variable {Value : V → Type} [∀ v, Fintype (Value v)] {First Second : Type}

private theorem actual_district_kernel_agrees (finite : Enumerated V)
    (first : LocalModel Value First graph) (second : LocalModel Value Second graph)
    (firstLaw : FiniteLaw First ℝ) (secondLaw : FiniteLaw Second ℝ)
    (firstCompat : ∀ A B, Nonadjacent (Spouses actual) A B →
      Independent (mass firstLaw) (first.stateBlock A) (first.stateBlock B))
    (secondCompat : ∀ A B, Nonadjacent (Spouses actual) A B →
      Independent (mass secondLaw) (second.stateBlock A) (second.stateBlock B))
    (firstPositive : ∀ row, 0 < observedMass first.toModel firstLaw row)
    (secondPositive : ∀ row, 0 < observedMass second.toModel secondLaw row)
    {current block : Finset V} (listed : block ∈ districts actual current)
    (agrees : kernelMass first.toModel firstLaw (· ∈ current) =
      kernelMass second.toModel secondLaw (· ∈ current)) :
    kernelMass first.toModel firstLaw (· ∈ block) =
      kernelMass second.toModel secondLaw (· ∈ block) := by
  classical
  obtain ⟨nodes, sinkOrder, covers⟩ := exists_sinkOrder (graph := graph) finite (· ∈ current)
  obtain ⟨_,_,membership⟩ := mem_districts.mp listed
  have included (x : V) (present : x ∈ block.toList) : x ∈ nodes :=
    (covers x).mpr ((membership x).mp (Finset.mem_toList.mp present)).1
  have separated : Nonadjacent (Spouses actual) (· ∈ block.toList)
      (fun x => x ∈ nodes ∧ x ∉ block.toList) := by
    refine ⟨fun _ h q => q.2 h, ?_⟩
    intro x y blockX outsideY
    have ⟨inX,route⟩ := (membership x).mp (Finset.mem_toList.mp blockX)
    have inY := (covers y).mp outsideY.1
    have excludes (edge : Spouses actual x y) : False :=
      outsideY.2 (Finset.mem_toList.mpr ((membership y).mpr ⟨inY,.tail route ⟨inX,inY,edge⟩⟩))
    exact ⟨excludes,fun rev => excludes (rev.elim Or.inr Or.inl)⟩
  let values (x : V) := (Finset.univ : Finset (Value x)).toList
  have sameNodes : (· ∈ nodes) = (· ∈ current) := funext fun x => propext (covers x)
  have sameBlock : (· ∈ block.toList) = (· ∈ block) := funext fun _ => propext Finset.mem_toList
  have found := kernel_agreement_step (bidirected := Spouses actual) first second firstLaw secondLaw
    firstCompat secondCompat firstPositive secondPositive values
    (fun _ => Finset.nodup_toList _) (fun _ _ => Finset.mem_toList.mpr (Finset.mem_univ _))
    (.district sinkOrder included separated)
    (fun row => by rw [sameNodes,agrees])
  rw [sameBlock] at found
  exact funext found

set_option maxHeartbeats 1600000 in
theorem same_diagram_kernel_agreement_survives_eligible_removal [DecidableEq V]
    (refMAG : BaseMAG reference) (finite : Enumerated V) (targetMAG : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (parents : ∀ p x, graph.parent p x ↔ actual.directed p x)
    (first : LocalModel Value First graph) (second : LocalModel Value Second graph)
    (firstLaw : FiniteLaw First ℝ) (secondLaw : FiniteLaw Second ℝ)
    (firstCompat : ∀ A B, Nonadjacent (Spouses actual) A B →
      Independent (mass firstLaw) (first.stateBlock A) (first.stateBlock B))
    (secondCompat : ∀ A B, Nonadjacent (Spouses actual) A B →
      Independent (mass secondLaw) (second.stateBlock A) (second.stateBlock B))
    (firstPositive : ∀ row, 0 < observedMass first.toModel firstLaw row)
    (secondPositive : ∀ row, 0 < observedMass second.toModel secondLaw row)
    {current remove : Finset V} (eligible : Eligible reference current remove)
    (agrees : kernelMass first.toModel firstLaw (· ∈ current) =
      kernelMass second.toModel secondLaw (· ∈ current)) :
    kernelMass first.toModel firstLaw (· ∈ current \ remove) =
      kernelMass second.toModel secondLaw (· ∈ current \ remove) := by
  funext row
  rw [removable_bucket_kernel_is_product_of_actual_district_marginals
    refMAG finite targetMAG equiv adm parents first firstLaw firstCompat eligible,
    removable_bucket_kernel_is_product_of_actual_district_marginals
      refMAG finite targetMAG equiv adm parents second secondLaw secondCompat eligible]
  apply congrArg List.prod
  apply List.map_congr_left
  intro block member
  have actualBlock := Finset.mem_toList.mp member
  have districtAgrees := actual_district_kernel_agrees finite first second firstLaw secondLaw firstCompat secondCompat
    firstPositive secondPositive actualBlock agrees
  rw [districtAgrees]

/-- Along the graph-side boundary schedule, a counterpair in the
same diagram for the smaller target must differ on the larger kernel. -/
theorem same_diagram_kernel_boundary_agreement {Bucket : Type} {bucket : V → Bucket}
    (refMAG : BaseMAG reference) (finite : Enumerated V) (targetMAG : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (parents : ∀ p x, graph.parent p x ↔ actual.directed p x)
    (first : LocalModel Value First graph) (second : LocalModel Value Second graph)
    (firstLaw : FiniteLaw First ℝ) (secondLaw : FiniteLaw Second ℝ)
    (firstCompat : ∀ A B, Nonadjacent (Spouses actual) A B →
      Independent (mass firstLaw) (first.stateBlock A) (first.stateBlock B))
    (secondCompat : ∀ A B, Nonadjacent (Spouses actual) A B →
      Independent (mass secondLaw) (second.stateBlock A) (second.stateBlock B))
    (firstPositive : ∀ row, 0 < observedMass first.toModel firstLaw row)
    (secondPositive : ∀ row, 0 < observedMass second.toModel secondLaw row)
    {initial target : Finset V} (path : BucketRemovalPath reference bucket target initial)
    (agrees : kernelMass first.toModel firstLaw (· ∈ initial) =
      kernelMass second.toModel secondLaw (· ∈ initial)) :
    kernelMass first.toModel firstLaw (· ∈ target) =
      kernelMass second.toModel secondLaw (· ∈ target) := by
  induction path with
  | done => exact agrees
  | erase current vertex _ _ eligible _ ih =>
    exact ih (same_diagram_kernel_agreement_survives_eligible_removal refMAG finite targetMAG equiv adm
      parents first second firstLaw secondLaw firstCompat secondCompat firstPositive secondPositive eligible agrees)

#print axioms same_diagram_kernel_agreement_survives_eligible_removal
#print axioms same_diagram_kernel_boundary_agreement

end CtfLean.PAGSameDiagramBoundaryAgreement
