import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGLoyalDistrictExtension
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGLoyalMAGToPc
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelUniformVisibility

/-! Jaber et al. (2019), Proposition 1 for the induced source district
and the original PAG's visibility predicate. The proof uses a loyal
extension as an intermediate MAG while keeping every source spouse. -/

namespace CtfLean.PAGActualDistrictPcCover

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGMarkSchedule LEGMarkEquivalence
open LoyalMAGCompletion LoyalHeadSaturatedPaths AridInducingPaths
open FiniteExogenous PAGLoyalDistrictExtension PAGDistrictToMAGPc PAGLoyalMAGToPc
open PAGParallelPrefixPc PAGParallelBucketPcPaths PAGStandardAugmentation SelectedBucketInvisibleArrow
open PAGParallelUniformVisibility PAGParallelPcBucketTransfer PAGParallelActiveRoutes PAGRootedCompletion

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

theorem actual_districts_in_original_pc (refValid : BaseMAG reference) (finite : Enumerated V)
    (membership : BucketMarks reference bucket) (uniform : UniformPcHead reference bucket) :
    DistrictsInPc reference := by
  classical
  intro source old oldValid equivalent compatible inside s t left right connected
  by_cases equal : s = t
  · exact ⟨left, right, .inl equal⟩
  obtain ⟨loyal, extended, witness, extension, keeps⟩ :=
    actual_diagram_extends_to_loyal_projection oldValid finite compatible
  have sameSpouses : WithinSpouse extended inside = WithinSpouse source inside := by
    funext x y
    unfold WithinSpouse Spouses
    rw [keeps]
  obtain ⟨_, _, _, pcMAG⟩ := actual_district_has_Mag_invisible_collider_path witness.mag extension
    (sameSpouses.symm ▸ connected) equal
  have loyalEquiv := MarkovEquivalent.trans equivalent witness.equivalent
  have heads (p x : V) (spouse : Spouses loyal p x) :
      InvariantHead reference p x ∧ InvariantHead reference x p := by
    constructor
    · intro m valid pair
      exact .inr (witness.invariant p x spouse m valid (MarkovEquivalent.trans (MarkovEquivalent.symm equivalent) pair))
    · intro m valid pair
      have opposite := witness.invariant p x spouse m valid (MarkovEquivalent.trans (MarkovEquivalent.symm equivalent) pair)
      exact .inr (opposite.elim Or.inr Or.inl)
  exact loyal_MAG_invisible_collider_path_transfers_to_original_pc refValid witness.mag loyalEquiv
    membership uniform heads left right equal pcMAG

theorem actual_districts_in_original_pc_of_bucket_marks (refValid : BaseMAG reference) (finite : Enumerated V)
    (membership : BucketMarks reference bucket)
    (incoming : UniformIncoming bucket (possibleParent reference))
    (spouseInvariant : UniformOutsideSpouses bucket (headSaturated reference))
    {circles : Diagram V} (standard : BaseMAG (completeWith reference circles))
    (equiv : MarkovEquivalent reference (completeWith reference circles)) :
    DistrictsInPc reference :=
  actual_districts_in_original_pc refValid finite membership
    (uniform_pc_heads_of_bucket_invariances refValid membership incoming spouseInvariant
      (uniform_visibility_of_standard_completion refValid membership incoming spouseInvariant standard equiv))

#print axioms actual_districts_in_original_pc
#print axioms actual_districts_in_original_pc_of_bucket_marks

end CtfLean.PAGActualDistrictPcCover
