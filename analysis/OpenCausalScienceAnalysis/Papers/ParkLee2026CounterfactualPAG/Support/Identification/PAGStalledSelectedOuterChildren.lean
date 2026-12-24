import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledVisibleChildShortcut

/-! Supplementary Lemma 5's child property in the unchanged
standard MAG of the stalled frame. -/

namespace CtfLean.PAGStalledSelectedOuterChildren

open BowDownward LatentProjection MSeparation LoyalMAGCompletion LoyalHeadSaturatedPaths AridInducingPaths
open PAGRootedCompletion PAGStandardAugmentation PAGParallelPrefixPc PAGVisibleColliderTransfer
open PAGParallelBucketPcPaths PAGParallelSelectedPcSource PAGParallelPcActualPath
open PAGParallelPcBucketTransfer PAGBucketReachability PAGParallelActiveRoutes
open PAGStalledIDPSourceChoice PAGStalledSelectedChildren PAGStalledVisibleChildShortcut
open SelectedBucketInvisibleArrow InvisibleMAGBow

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

private theorem pc_path_final_incidence
    (membership : BucketMarks reference bucket)
    {inside : V → Prop} {s t : V} {a : Bool} {middle : List V}
    (startIn : inside s)
    (path : BucketPcPath reference bucket inside s a t false middle) :
    BucketPcPath reference bucket inside s a t true middle ∨
      ∃ p, inside p ∧ bucket t ≠ bucket p ∧ PcIncidence reference t false p true ∧
        ¬ InvariantHead reference p t ∧
        (p = s ∨ ∃ earlier, (∀ v ∈ earlier, v ∈ middle) ∧ p ∈ middle ∧
          bucket s ≠ bucket p ∧ BucketPcPath reference bucket inside s a p true earlier) := by
  classical
  cases path with
  | single apart edge =>
    by_cases intoChild : InvariantHead reference s t
    · exact .inl (.single apart ⟨edge.1,edge.2.1,edge.2.2.1,edge.2.2.2.1,fun _ => intoChild⟩)
    have intoPrevious : InvariantHead reference t s := Classical.byContradiction
      (fun absent => apart ((membership s t edge.1).mpr ⟨intoChild, absent⟩))
    have returns : PcIncidence reference t false s true :=
      PcIncidence.reverse ⟨edge.1,edge.2.1,edge.2.2.1,fun _ => intoPrevious,nofun⟩
    exact .inr ⟨s,startIn,apart.symm,returns,intoChild,.inl rfl⟩
  | @prepend s next t middle a _ separate different noRepeat edge nextIn tail =>
    rcases pc_path_final_incidence membership nextIn tail with stays |
      ⟨p,inP,outside,returns,headGone,equal | ⟨before,within,lastMem,lastDiff,earlierPath⟩⟩
    · exact .inl (.prepend separate different noRepeat edge nextIn stays)
    · subst p
      exact .inr ⟨next,nextIn,outside,returns,headGone,.inr
        ⟨[],fun _ impossible => (List.not_mem_nil impossible).elim,List.mem_cons_self,separate,
          .single separate edge⟩⟩
    · have startsApart := noRepeat p lastMem
      exact .inr ⟨p,inP,outside,returns,headGone,.inr
        ⟨next :: before, fun v member => (List.mem_cons.mp member).elim
          (fun same => same ▸ List.mem_cons_self)
          (fun tailMem => List.mem_cons_of_mem _ (within v tailMem)), List.mem_cons_of_mem _ lastMem,
          startsApart, .prepend separate startsApart (fun v member => noRepeat v (within v member)) edge
            nextIn earlierPath⟩⟩
termination_by middle.length
decreasing_by simp_all only [List.length_cons, Nat.lt_succ_self]

private def MoveAllowed (bucket : V → Bucket) (a : Bool) (s s' : V) : Prop :=
  s = s' ∨ (a = true ∧ bucket s = bucket s')

private theorem MoveAllowed.sameBucket {a : Bool} {s s' : V} (move : MoveAllowed bucket a s s') :
    bucket s = bucket s' :=
  move.elim (congrArg bucket) And.right

private theorem move_endpoint (uniform : UniformPcHead reference bucket) {s s' t : V}
    {a b : Bool} (different : bucket s ≠ bucket t)
    (mayMove : MoveAllowed bucket a s s') (edge : PcIncidence reference s a t b) :
    PcIncidence reference s' a t b := by
  rcases mayMove with rfl | ⟨rfl, same⟩
  · exact edge
  · exact PcIncidence.reverse (uniform t s s' b (Ne.symm different) same (PcIncidence.reverse edge))

private theorem move_both_endpoints (uniform : UniformPcHead reference bucket) {s s' t t' : V}
    {a b : Bool} (different : bucket s ≠ bucket t)
    (start : MoveAllowed bucket a s s') (finish : MoveAllowed bucket b t t')
    (edge : PcIncidence reference s a t b) : PcIncidence reference s' a t' b := by
  have moved := move_endpoint uniform different start edge
  have apart : bucket t ≠ bucket s' := fun equal => different (start.sameBucket.trans equal.symm)
  exact PcIncidence.reverse (move_endpoint uniform apart finish (PcIncidence.reverse moved))

private theorem transfer_to_chosen_path
    {current target : Finset V} {root : V} {selected : V → Prop}
    (choices : SourceChoices reference bucket current target root selected)
    (uniform : UniformPcHead reference bucket) {mag : Diagram V}
    (moves : ∀ p x a b, selected p → selected x →
      PcIncidence reference p a x b → ActualPcIncidence mag p a x b)
    {s t : V} {a b : Bool} {middle : List V}
    (path : BucketPcPath reference bucket (· ∈ current) s a t b middle)
    {s' t' : V} (startSelected : selected s') (targetSelected : selected t')
    (moveStart : MoveAllowed bucket a s s') (moveEnd : MoveAllowed bucket b t t') :
    ∃ actualMiddle, ActualPcPath mag (fun x => selected x ∧ x ∈ current) s' a t' b actualMiddle := by
  induction path generalizing s' with
  | single apart edge =>
    exact ⟨[],.single (moves _ _ _ _ startSelected targetSelected
      (move_both_endpoints uniform apart moveStart moveEnd edge))⟩
  | @prepend s next t middle a b apart _ _ edge active _ ih =>
    obtain ⟨chosen, selectedChoice, same⟩ := choices.represented next active
    have moveInner : MoveAllowed bucket true next chosen := .inr ⟨rfl,same.symm⟩
    obtain ⟨rest, later⟩ := ih selectedChoice moveInner moveEnd
    have first := moves _ _ _ _ startSelected selectedChoice
      (move_both_endpoints uniform apart moveStart moveInner edge)
    exact ⟨chosen :: rest,.prepend first ⟨selectedChoice,choices.active chosen selectedChoice⟩ later⟩

set_option maxHeartbeats 2000000 in
theorem every_outer_source_has_invisible_or_district_child
    {current target : Finset V} {root : V} {selected : V → Prop}
    (choices : SourceChoices reference bucket current target root selected)
    (referenceMAG : BaseMAG reference) (membership : BucketMarks reference bucket)
    (spouses : UniformOutsideSpouses bucket (headSaturated reference))
    (visibility : UniformIncomingVisibility reference bucket)
    (incoming : UniformIncoming bucket (possibleParent reference))
    (uniform : UniformPcHead reference bucket)
    {circles : Diagram V} (standard : BaseMAG (completeWith reference circles))
    (equiv : MarkovEquivalent reference (completeWith reference circles))
    (orientation : BucketOrientation bucket (possibleParent reference)
      (completeWith reference circles).directed selected) :
    let mag := completeWith reference circles
    let scope := fun x => selected x ∧ x ∈ current
    ∀ source, selected source → source ∉ target →
      (∃ child, scope child ∧ InvisibleDirectedEdge mag source child) ∨
      (∃ child, scope child ∧ mag.directed source child ∧
         Ancestor (WithinSpouse mag scope) source child) := by
  classical
  dsimp only
  intro source wasChosen outer
  have active := choices.active source wasChosen
  obtain ⟨child, childActive, distinct, possible, related⟩ := choices.outerBlocked source wasChosen outer
  by_cases visible : InvariantVisibility reference source child
  · obtain ⟨_, _, equal | ⟨_, original⟩⟩ := related
    · exact (distinct (congrArg bucket equal.symm)).elim
    obtain ⟨_, shortened⟩ := pc_path_has_distinct_bucket_representatives membership uniform original distinct.symm
    have transfer (p x : V) (a b : Bool) (ps : selected p) (xs : selected x)
        (incidence : PcIncidence reference p a x b) :
        ActualPcIncidence (completeWith reference circles) p a x b :=
      selected_pc_incidence referenceMAG membership spouses standard equiv orientation ps xs incidence
    have chosenPath {v : V} {mid : List V}
        (path : BucketPcPath reference bucket (· ∈ current) source false v true mid)
        {w : V} (chosen : selected w) (sameBucket : bucket v = bucket w)
        (edge : (completeWith reference circles).directed source w) :=
      let ⟨_, route⟩ := transfer_to_chosen_path choices uniform transfer path wasChosen chosen (.inl rfl) (.inr ⟨rfl,sameBucket⟩)
      headed_pc_child_supplies_invisible_or_district_child route edge ⟨wasChosen,active⟩
        ⟨chosen,choices.active w chosen⟩
    rcases pc_path_final_incidence membership active shortened with intoChild |
      ⟨p, pActive, exits, last, noHead, equal | ⟨_, _, _, separates, earlierPath⟩⟩
    · obtain ⟨chosen, use, same⟩ := choices.represented child childActive
      exact chosenPath intoChild use same.symm
        (orientation.outside source child chosen distinct.symm same.symm possible)
    · subst p
      exact (last.2.2.1 visible).elim
    · obtain ⟨chosen, use, same⟩ := choices.represented p pActive
      have moved := uniform child p chosen false exits same.symm last
      have arrow := incoming child p chosen exits same.symm ⟨last.1,noHead⟩
      have first : source ≠ child := fun eq => distinct (congrArg bucket eq.symm)
      have second : source ≠ chosen := fun eq => separates ((congrArg bucket eq).trans same)
      have third : child ≠ chosen := fun eq => exits ((congrArg bucket eq).trans same)
      exact chosenPath earlierPath use same.symm (visible_child_shortcut_is_directed_in_standard_completion
        referenceMAG standard equiv first second third visible moved arrow.2)
  · obtain ⟨child, chosen, present, invisible⟩ := invisible_blocked_child_survives_source_selection
      choices referenceMAG membership spouses visibility standard equiv orientation wasChosen childActive
      distinct.symm possible visible
    exact .inl ⟨child,⟨chosen,present⟩,invisible⟩

#print axioms every_outer_source_has_invisible_or_district_child

end CtfLean.PAGStalledSelectedOuterChildren
