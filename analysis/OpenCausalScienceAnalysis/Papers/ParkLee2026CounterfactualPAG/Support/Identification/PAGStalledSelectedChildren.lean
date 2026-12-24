import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledSelectedInnerPaths

/-! Two ways a blocked selected node retains a child in the
selected MAG, as needed by supplementary Lemma 5. -/

namespace CtfLean.PAGStalledSelectedChildren

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion AridInducingPaths
open LoyalMAGCompletion LoyalHeadSaturatedPaths PAGRootedCompletion PAGStandardAugmentation
open PAGVisibleColliderTransfer PAGParallelSelectedPcSource PAGParallelPcActualPath
open PAGParallelPcBucketTransfer PAGBucketReachability PAGStalledIDPSourceChoice
open SelectedBucketInvisibleArrow InvisibleMAGBow

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

private theorem actual_two_head_path_is_spouse_walk {mag : Diagram V} {inside : V → Prop}
    {start stop : V} {a b : Bool} {middle : List V}
    (path : ActualPcPath mag inside start a stop b middle)
    (firstHead : a = true) (lastHead : b = true)
    (startIn : inside start) (stopIn : inside stop) :
    Ancestor (WithinSpouse mag inside) start stop := by
  induction path with
  | single edge =>
    rcases edge with spouses | ⟨tail, _⟩ | ⟨tail, _⟩
    · exact .tail (.refl _) ⟨startIn, stopIn, spouses⟩
    · exact (Bool.false_ne_true (tail.symm.trans firstHead)).elim
    · exact (Bool.false_ne_true (tail.symm.trans lastHead)).elim
  | prepend edge kept _ ih =>
    rcases edge with spouses | ⟨tail, _⟩ | ⟨tail, _⟩
    · exact ancestor_trans (.tail (.refl _) ⟨startIn, kept, spouses⟩) (ih rfl lastHead kept stopIn)
    · exact (Bool.false_ne_true (tail.symm.trans firstHead)).elim
    · cases tail

/-- A headed path into an actual child either connects it to the
parent's district or begins with another invisible actual child. -/
theorem headed_pc_child_supplies_invisible_or_district_child {mag : Diagram V} {inside : V → Prop}
    {x child : V} {middle : List V} (path : ActualPcPath mag inside x false child true middle)
    (actualChild : mag.directed x child) (inX : inside x) (inChild : inside child) :
    (∃ y, inside y ∧ InvisibleDirectedEdge mag x y) ∨
      (∃ y, inside y ∧ mag.directed x y ∧ Ancestor (WithinSpouse mag inside) x y) := by
  cases path with
  | single edge =>
    rcases edge with pair | ⟨_, invisible⟩ | ⟨tail, _⟩
    · exact .inr ⟨child, inChild, actualChild, .tail (.refl _) ⟨inX, inChild, pair⟩⟩
    · exact .inl ⟨child, inChild, invisible⟩
    · cases tail
  | prepend edge inNext later =>
    rcases edge with pair | ⟨_, invisible⟩ | ⟨tail, _⟩
    · exact .inr ⟨child, inChild, actualChild, ancestor_trans
        (.tail (.refl _) ⟨inX, inNext, pair⟩) (actual_two_head_path_is_spouse_walk later rfl rfl inNext inChild)⟩
    · exact .inl ⟨_, inNext, invisible⟩
    · cases tail

/-- Supplementary Lemma 5's invisible blocked-child case. It
works for the one common orientation of the stalled frame. -/
theorem invisible_blocked_child_survives_source_selection
    {current target : Finset V} {root : V} {selected : V → Prop}
    (choices : SourceChoices reference bucket current target root selected)
    (referenceMAG : BaseMAG reference) (membership : BucketMarks reference bucket)
    (spouses : UniformOutsideSpouses bucket (headSaturated reference))
    (visibility : UniformIncomingVisibility reference bucket)
    {circles : Diagram V} (standard : BaseMAG (completeWith reference circles))
    (equiv : MarkovEquivalent reference (completeWith reference circles))
    (orientation : BucketOrientation bucket (possibleParent reference)
      (completeWith reference circles).directed selected)
    {source child : V} (sourceChosen : selected source)
    (childCurrent : child ∈ current) (outside : bucket source ≠ bucket child)
    (possible : possibleParent reference source child) (invisible : ¬ InvariantVisibility reference source child) :
    ∃ y, selected y ∧ y ∈ current ∧ InvisibleDirectedEdge (completeWith reference circles) source y := by
  obtain ⟨y, chosen, same⟩ := choices.represented child childCurrent
  have arrow := orientation.outside source child y outside same.symm possible
  have stillInvisible : ¬ InvariantVisibility reference source y :=
    fun visible => invisible ((visibility source child y outside same.symm possible).mpr visible)
  exact ⟨y, chosen, choices.active y chosen,
    selected_pc_arrow_preserves_invisibility referenceMAG membership spouses standard equiv orientation
      sourceChosen arrow stillInvisible⟩

#print axioms headed_pc_child_supplies_invisible_or_district_child
#print axioms invisible_blocked_child_survives_source_selection

end CtfLean.PAGStalledSelectedChildren
