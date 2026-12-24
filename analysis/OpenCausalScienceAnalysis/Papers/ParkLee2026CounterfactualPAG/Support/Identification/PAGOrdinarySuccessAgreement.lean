import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryIDPSuccessTrace
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGSameDiagramBoundaryAgreement
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryRegionDecomposition

/-! A successful structural IDP trace preserves kernel agreement
within every individual compatible causal diagram. -/

namespace CtfLean.PAGOrdinarySuccessAgreement

open BowDownward LatentProjection MSeparation LEGResponseRepresentation
open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open PAGOrdinaryBoundaryRemoval PAGOrdinaryIDPFailureTrace PAGOrdinaryIDPSuccessTrace
open PAGSameDiagramBoundaryAgreement PAGOrdinaryRegionDecomposition
open PAGStandardAugmentation

variable {V Bucket : Type} [DecidableEq V] [DecidableEq Bucket]
variable {reference actual mag : Diagram V} {bucket : V → Bucket} {graph : WorldTerms.Graph V}
variable {Value : V → Type} [∀ v, Fintype (Value v)] {First Second : Type}

omit [DecidableEq V] [DecidableEq Bucket] [(v : V) → Fintype (Value v)] in
private theorem empty_kernel_is_one {State : Type}
    (model : Model Value State graph) (law : FiniteLaw State ℝ) (row : Valuation Value) :
    kernelMass model law (· ∈ (∅ : Finset V)) row = 1 := by
  classical
  calc
    _ = eventMass law (fun _ => True) := by
      unfold kernelMass
      refine @eventMass_eq_of_equivalence State ℝ _ _ _ _ law _ (fun _ => True)
        (fun _ => Classical.propDecidable _) (fun _ => instDecidableTrue) ?_
      intro state
      refine ⟨fun _ => trivial,?_⟩
      intro _ x impossible
      exfalso
      simp at impossible
    _ = 1 := law.normalized

set_option maxHeartbeats 2200000 in
/-- Exact soundness against an observational counterpair with a shared
actual diagram, independent of the class-wide numerical removal formula. -/
theorem successful_IDP_trace_preserves_same_diagram_kernel_agreement
    (refMAG : BaseMAG reference) (finite : Enumerated V) (targetMAG : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (parents : ∀ p x, graph.parent p x ↔ actual.directed p x)
    (membership : BucketMarks reference bucket) (regions : RegionHasNoInvisibleIncoming reference bucket)
    (first : LocalModel Value First graph) (second : LocalModel Value Second graph)
    (firstLaw : FiniteLaw First ℝ) (secondLaw : FiniteLaw Second ℝ)
    (firstCompat : ∀ A B, Nonadjacent (Spouses actual) A B →
      Independent (mass firstLaw) (first.stateBlock A) (first.stateBlock B))
    (secondCompat : ∀ A B, Nonadjacent (Spouses actual) A B →
      Independent (mass secondLaw) (second.stateBlock A) (second.stateBlock B))
    (firstPositive : ∀ row, 0 < observedMass first.toModel firstLaw row)
    (secondPositive : ∀ row, 0 < observedMass second.toModel secondLaw row)
    {initial target : Finset V} (execution : IdentifySuccessTrace reference bucket initial target)
    (whole : IsWhole bucket target)
    (agrees : kernelMass first.toModel firstLaw (· ∈ initial) =
      kernelMass second.toModel secondLaw (· ∈ initial)) :
    kernelMass first.toModel firstLaw (· ∈ target) =
      kernelMass second.toModel secondLaw (· ∈ target) := by
  revert whole agrees
  induction execution with
  | base_empty _ =>
    intro _ _
    funext row
    rw [empty_kernel_is_one, empty_kernel_is_one]
  | base_equal _ => exact fun _ agrees => agrees
  | removed _ _ _ _ _ eligible _ ih =>
    intro whole agrees
    exact ih whole (same_diagram_kernel_agreement_survives_eligible_removal refMAG finite targetMAG equiv adm
      parents first second firstLaw secondLaw firstCompat secondCompat firstPositive secondPositive eligible agrees)
  | @decomposed current target v _ _ _ _ _ _ ih =>
    intro whole agrees
    let L := region reference bucket target (bucketIn target bucket v)
    let R := region reference bucket target (target \ L)
    have toLeft : L ∈ subtargets reference bucket target v := List.mem_cons_self
    have toRight : R ∈ subtargets reference bucket target v := List.mem_cons_of_mem _ List.mem_cons_self
    have toOverlap : L ∩ R ∈ subtargets reference bucket target v :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have leftWhole : IsWhole bucket L := region_keeps_whole_buckets whole
    have rightWhole : IsWhole bucket R := region_keeps_whole_buckets whole
    have leftEqual := ih L toLeft leftWhole agrees
    have rightEqual := ih R toRight rightWhole agrees
    have overlapEqual := ih (L ∩ R) toOverlap (intersection_keeps_whole_buckets leftWhole rightWhole) agrees
    funext row
    have firstBreak := region_quotient_is_current_kernel refMAG finite targetMAG equiv adm membership
      regions whole (Finset.filter_subset (fun x => bucket x = bucket v) target)
      first firstLaw firstCompat row (firstPositive row)
    have secondBreak := region_quotient_is_current_kernel refMAG finite targetMAG equiv adm membership
      regions whole (Finset.filter_subset (fun x => bucket x = bucket v) target)
      second secondLaw secondCompat row (secondPositive row)
    change kernelMass first.toModel firstLaw (· ∈ target) row =
      kernelMass first.toModel firstLaw (· ∈ L) row *
      kernelMass first.toModel firstLaw (· ∈ R) row /
      kernelMass first.toModel firstLaw (· ∈ L ∩ R) row at firstBreak
    rw [leftEqual,rightEqual,overlapEqual] at firstBreak
    exact firstBreak.trans secondBreak.symm

omit [DecidableEq V] [DecidableEq Bucket] [(v : V) → Fintype (Value v)] in
theorem full_kernel_is_observation [Fintype V] {State : Type}
    (model : Model Value State graph) (law : FiniteLaw State ℝ) :
    kernelMass model law (· ∈ (Finset.univ : Finset V)) = observedMass model law := by
  classical
  funext row
  unfold kernelMass observedMass
  refine @eventMass_eq_of_equivalence State ℝ _ _ _ _ law _ _
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) ?_
  intro state
  have keepAll (decideKept : DecidablePred (· ∈ (Finset.univ : Finset V))) :
      @clampOutside V Value (· ∈ (Finset.univ : Finset V)) decideKept row = (fun _ => none) := by
    funext x
    simp [clampOutside,Finset.mem_univ x]
  rw [keepAll]
  exact ⟨fun holds x => holds x (Finset.mem_univ x), fun holds x _ => holds x⟩

#print axioms successful_IDP_trace_preserves_same_diagram_kernel_agreement
#print axioms full_kernel_is_observation

end CtfLean.PAGOrdinarySuccessAgreement
