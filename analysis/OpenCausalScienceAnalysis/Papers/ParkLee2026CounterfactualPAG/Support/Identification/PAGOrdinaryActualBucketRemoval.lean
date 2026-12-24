import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGDistrictPartition

/-! Actual district marginals for a removable bucket. The formula here
uses the districts of the particular compatible diagram. -/

namespace CtfLean.PAGOrdinaryActualBucketRemoval

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open AridInducingPaths NestedIntrinsicClosure ReachableAridClosures LEGResponseRepresentation
open WorldTerms KernelSemantics FiniteExogenous KernelFactorization
open PAGRootedCompletion PAGParallelPrefixPc PAGSemanticCircleBuckets
open PAGAncestralMarginal PAGDistrictPartition

variable {V : Type} {reference actual : Diagram V}

/-- Proposition 2's graph test in the induced current set. -/
def Eligible (reference : Diagram V) (current remove : Finset V) : Prop :=
  ∀ source ∈ remove, ∀ child ∈ current, child ∉ remove →
    possibleParent reference source child →
      ¬ PcRelated reference (· ∈ current) source child

private theorem spouse_reversed {keep : V → Prop} {x y : V}
    (path : Ancestor (WithinSpouse actual keep) x y) : Ancestor (WithinSpouse actual keep) y x := by
  induction path with
  | refl => exact .refl _
  | tail _ step ih =>
    exact ancestor_trans (.tail (.refl _) ⟨step.2.1, step.1, step.2.2.elim Or.inr Or.inl⟩) ih

theorem remaining_actual_district_is_ancestral [DecidableEq V] {mag : Diagram V}
    (ref : BaseMAG reference) (finite : Enumerated V) (target : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    {current remove block : Finset V} (chosen : block ∈ districts actual current)
    (eligible : Eligible reference current remove) :
    RandomAncestral actual (· ∈ block) (· ∈ block \ remove) := by
  have ⟨_, _, component⟩ := mem_districts.mp chosen
  have removesNoParent {p x : V} (hp : p ∈ block) (hx : x ∈ block)
      (parent : actual.directed p x) (keep : x ∉ remove) : p ∉ remove := by
    intro gone
    obtain ⟨pCurrent, pPath⟩ := (component p).mp hp
    obtain ⟨xCurrent, xPath⟩ := (component x).mp hx
    exact eligible p gone x xCurrent keep (actual_parent_is_possible ref target equiv adm parent)
      (finite_actual_class_districts_in_original_pc ref finite actual mag target equiv adm
        (· ∈ current) p x pCurrent xCurrent (ancestor_trans (spouse_reversed pPath) xPath))
  refine ⟨fun _ stays => (Finset.mem_sdiff.mp stays).1, ?_⟩
  intro p x hp remains path
  refine Finset.mem_sdiff.mpr ⟨hp, ?_⟩
  have laterKeep := (Finset.mem_sdiff.mp remains).2
  clear remains hp
  induction path with
  | refl => exact laterKeep
  | tail _ step ih => exact ih (removesNoParent step.1 step.2.1 step.2.2 laterKeep)

variable [DecidableEq V] {Value : V → Type} [∀ v, Fintype (Value v)]
variable {State : Type} {graph : WorldTerms.Graph V}

set_option maxHeartbeats 1500000 in
theorem removable_bucket_kernel_is_product_of_actual_district_marginals {mag : Diagram V}
    (ref : BaseMAG reference) (finite : Enumerated V) (target : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (parents : ∀ p x, graph.parent p x ↔ actual.directed p x)
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (compatible : ∀ X Y, Nonadjacent (Spouses actual) X Y →
      Independent (mass law) (model.stateBlock X) (model.stateBlock Y))
    {current remove : Finset V} (eligible : Eligible reference current remove)
    (row : Valuation Value) :
    kernelMass model.toModel law (· ∈ current \ remove) row =
      ((districts actual current).toList.map (fun block =>
        marginalOver (block ∩ remove) (kernelMass model.toModel law (· ∈ block)) row)).prod := by
  classical
  let trim (block : V → Prop) (x : V) := block x ∧ x ∉ remove
  have separated : ((scopes actual current).map trim).Pairwise (Nonadjacent (Spouses actual)) := by
    rw [List.pairwise_map]
    exact (districts_are_pairwise_nonadjacent actual current).imp (fun apart =>
      ⟨fun x left right => apart.1 x left.1 right.1, fun x y left right => apart.2 x y left.1 right.1⟩)
  have cover : unionOf ((scopes actual current).map trim) = (· ∈ current \ remove) := by
    funext x
    apply propext
    rw [Finset.mem_sdiff, ← show unionOf (scopes actual current) x ↔ x ∈ current by
      rw [districts_cover_retained]]
    constructor
    · rintro ⟨_, member, keeps⟩
      obtain ⟨block, active, rfl⟩ := List.mem_map.mp member
      exact ⟨⟨block, active, keeps.1⟩, keeps.2⟩
    · rintro ⟨⟨block, active, included⟩, untouched⟩
      exact ⟨trim block, List.mem_map.mpr ⟨block, active, rfl⟩, included, untouched⟩
  have product := kernelMass_factorization model law (Spouses actual) compatible _ separated row
  rw [cover] at product
  simp only [scopes, List.map_map, Function.comp_def] at product
  rw [product]
  apply congrArg List.prod
  apply List.map_congr_left
  intro block listed
  have actualBlock := Finset.mem_toList.mp listed
  have trimFinset : trim (· ∈ block) = (· ∈ block \ remove) := by
    funext x
    exact propext Finset.mem_sdiff.symm
  have removed : block \ (block \ remove) = block ∩ remove := by ext x; simp
  have marginal := ancestral_marginal_eq_hard_kernel actual parents
    (remaining_actual_district_is_ancestral ref finite target equiv adm actualBlock eligible) model.toModel law
  rw [removed] at marginal
  rw [trimFinset]
  exact (congrFun marginal row).symm

#print axioms remaining_actual_district_is_ancestral
#print axioms removable_bucket_kernel_is_product_of_actual_district_marginals

end CtfLean.PAGOrdinaryActualBucketRemoval
