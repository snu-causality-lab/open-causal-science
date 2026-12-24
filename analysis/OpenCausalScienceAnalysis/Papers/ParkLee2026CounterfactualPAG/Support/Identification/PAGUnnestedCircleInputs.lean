import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedCircleStep
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGLoyalDistrictExtension

/-! A directed circle input into an actual district touching the new
prefix bucket lies in the original pairwise pc cover of that bucket. -/
namespace CtfLean.PAGUnnestedCircleInputs

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGMarkEquivalence
open LEGMarkSchedule LEGResponseRepresentation MAGMarkExtension ProjectionMConnection SCMMarkTransfer LEGRanking
open AridInducingPaths ClosestPathActivation
open LoyalMAGCompletion VerifiedLoyalMAGExistence FiniteExogenous
open PAGParallelPrefixPc PAGParallelPrefixCoverPaths PAGParallelPcActualPath
open PAGParallelSelectedPcSource PAGDistrictToMAGPc PAGUnnestedPrefixContexts
open PAGUnnestedCircleStep PAGRootedCompletion PAGSemanticCircleBuckets
open PAGParallelContextRatios (touches)
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation
open InvisibleMAGBow
open private shorten_walk relax_path_marks from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixCoverPaths
open private relax_edge original_spouse_pc from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGLoyalMAGToPc
open private invariant_spouses_cross_circle_walk from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets

variable {V : Type} {reference mag : Diagram V}

private theorem mark_sequence_keeps_arrows_and_spouses {old new source : Diagram V}
    (sequence : MarkSequence old new) (compatible : CompatibleWith old source) :
    ∃ extended, CompatibleWith new extended ∧ extended.bidirected = source.bidirected ∧
      Subrel source.directed extended.directed := by
  induction sequence generalizing source with
  | same _ => exact ⟨source,compatible,rfl,fun {_ _} arrow => arrow⟩
  | @step first next last a b target change equivalent rest ih =>
    obtain ⟨acyclic,induced⟩ := one_mark_extension_direct compatible.acyclic compatible.projects target change equivalent
    have enlarged : CompatibleWith next (addDirected source a b) :=
      ⟨acyclic,compatible.symmetric,compatible.irreflexive,induced⟩
    obtain ⟨extended,valid,spouses,direct⟩ := ih (source := addDirected source a b) enlarged
    exact ⟨extended,valid,spouses,fun {_ _} arrow => direct (.inl arrow)⟩

private theorem loyal_projection_keeps_arrows_and_spouses (valid : BaseMAG mag) (finite : Enumerated V)
    {actual : Diagram V} (compatible : CompatibleWith mag actual) :
    ∃ loyal extended, LoyalEquivalent mag loyal ∧ CompatibleWith loyal extended ∧
      extended.bidirected = actual.bidirected ∧ Subrel actual.directed extended.directed := by
  obtain ⟨loyal,witness⟩ := finite_MAG_has_loyal_equivalent valid finite
  obtain ⟨start,same,sequence⟩ := finite_sequence_to_subsuming_mag finite local_mark_sufficiency witness.mag valid
    (MarkovEquivalent.symm witness.equivalent) witness.loyal
  have started : CompatibleWith start actual :=
    ⟨compatible.acyclic,compatible.symmetric,compatible.irreflexive,
      transfer_projection_across_same_marks compatible.projects same.symm⟩
  obtain ⟨extended,projects,spouses,direct⟩ := mark_sequence_keeps_arrows_and_spouses sequence started
  exact ⟨loyal,extended,witness,projects,spouses,direct⟩

private theorem equivalent_arrow_is_possible (ref : BaseMAG reference) (valid : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) {p z : V} (arrow : mag.directed p z) :
    possibleParent reference p z := by
  refine ⟨(equivalent_same_skeleton ref valid equiv p z).mpr (.inl arrow),?_⟩
  intro invariant
  rcases invariant mag valid equiv with backwards | spouse
  · exact valid.acyclic p z arrow (.tail (.refl z) backwards)
  · exact (valid.ancestral z p spouse).2 (.tail (.refl p) arrow)

private theorem actual_edge_ends_head (ref : BaseMAG reference) (valid : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (rank : BucketRank reference)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    {p x : V} {a b : Bool} (earlier : rank (bucketOf reference p) < rank (bucketOf reference x))
    (edge : ActualPcIncidence mag p a x b) : ActualPcIncidence mag p a x true := by
  rcases edge with pair | forward | ⟨_,backward⟩
  · exact .inl pair
  · exact .inr (.inl forward)
  · have apart : bucketOf reference x ≠ bucketOf reference p :=
      fun equal => (Nat.ne_of_lt earlier) (congrArg rank equal.symm)
    exact (Nat.lt_asymm earlier (order x p (equivalent_arrow_is_possible ref valid equiv backward.1) apart)).elim

private theorem end_at_first_new (ref : BaseMAG reference) (valid : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (rank : BucketRank reference)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    (i : Nat) {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (path : ActualPcPath mag inside s a t b middle)
    (sEarlier : rank (bucketOf reference s) < i) (tNew : rank (bucketOf reference t) = i)
    (tInside : inside t) (bounded : ∀ x, inside x → rank (bucketOf reference x) ≤ i) :
    ∃ close, inside close ∧ rank (bucketOf reference close) = i ∧
      ∃ actualMiddle, ActualPcPath mag inside s a close true actualMiddle := by
  induction path with
  | single edge =>
    exact ⟨_,tInside,tNew,[],.single (actual_edge_ends_head ref valid equiv rank order (tNew ▸ sEarlier) edge)⟩
  | @prepend s a x t b rest edge stays suffix ih =>
    by_cases new : rank (bucketOf reference x) = i
    · exact ⟨x,stays,new,[],.single edge⟩
    · have earlier := lt_of_le_of_ne (bounded x stays) new
      obtain ⟨close,held,timed,interior,restPath⟩ := ih earlier tNew tInside
      exact ⟨close,held,timed,x :: interior,.prepend edge stays restPath⟩

private theorem both_headed_spouse {a b : V} (edge : ActualPcIncidence mag a true b true) :
    Spouses mag a b := by
  rcases edge with pair | ⟨no,_⟩ | ⟨no,_⟩
  · exact pair
  · cases no
  · cases no

private theorem all_heads_walk
    (spousePc : ∀ p x, Spouses mag p x → PcIncidence reference p true x true)
    {inside : V → Prop} {s t : V} {a b : Bool} {middle : List V}
    (path : ActualPcPath mag inside s a t b middle) (left : a = true) (right : b = true) :
    PcWalk reference inside s true t true middle := by
  induction path with
  | single edge =>
    subst left right
    exact .single (spousePc _ _ (both_headed_spouse edge))
  | prepend edge stays _ ih =>
    exact .prepend (spousePc _ _ (both_headed_spouse (left ▸ edge))) stays (ih rfl right)

private theorem circle_source_pc_walk (ref : BaseMAG reference) (finite : Enumerated V)
    (balance : InvariantHeadBalance reference) (valid : BaseMAG mag) (equiv : MarkovEquivalent reference mag)
    (heads : ∀ p x, Spouses mag p x → InvariantHead reference p x ∧ InvariantHead reference x p)
    (rank : BucketRank reference)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    {inside : V → Prop} {p z t : V} {a : Bool} {middle : List V}
    (same : bucketOf reference p = bucketOf reference z) (outside : bucketOf reference p ≠ bucketOf reference t)
    (into : mag.directed p z) (path : ActualPcPath mag inside z a t true middle) :
    ∃ trail, PcWalk reference inside p false t true trail := by
  have spousePc (s x : V) (pair : Spouses mag s x) : PcIncidence reference s true x true :=
    original_spouse_pc ref valid equiv pair (heads s x pair)
  have retarget {start last : V} (equal : bucketOf reference p = bucketOf reference start)
      (pair : Spouses mag start last) : PcIncidence reference p false last true := by
    obtain ⟨forward,backward⟩ := heads start last pair
    obtain ⟨intoP,intoLast⟩ := invariant_spouses_cross_circle_walk ref finite balance (Quotient.exact equal.symm)
      ⟨backward,forward⟩
    have moved := intoLast mag valid equiv
    have pair' : Spouses mag p last := by
      rcases moved with direct | spouse
      · rcases intoP mag valid equiv with reverse | existing
        · exact (valid.acyclic p last direct (.tail (.refl _) reverse)).elim
        · exact (valid.ancestral last p existing).2 (.tail (.refl _) direct) |>.elim
      · exact spouse
    exact relax_edge (original_spouse_pc ref valid equiv pair' ⟨intoLast,intoP⟩) (fun _ => rfl) id
  cases path with
  | single edge =>
    rcases edge with pairs | ⟨_,forward⟩ | ⟨impossible,_⟩
    · exact ⟨[],.single (retarget same pairs)⟩
    · exact ⟨[],.single (invisible_step_after_circle_parent ref finite balance valid equiv rank order same outside into forward)⟩
    · cases impossible
  | @prepend _ _ x _ _ middle edge holds suffix =>
    rcases edge with pairs | ⟨_,forward⟩ | ⟨impossible,_⟩
    · exact ⟨_,.prepend (retarget same pairs) holds (all_heads_walk spousePc suffix rfl rfl)⟩
    · by_cases inner : bucketOf reference p = bucketOf reference x
      · cases suffix with
        | single link => exact ⟨[],.single (retarget inner (both_headed_spouse link))⟩
        | prepend link nextInside rest =>
          exact ⟨_,.prepend (retarget inner (both_headed_spouse link)) nextInside
            (all_heads_walk spousePc rest rfl rfl)⟩
      · exact ⟨_,.prepend
          (invisible_step_after_circle_parent ref finite balance valid equiv rank order same inner into forward)
          holds (all_heads_walk spousePc suffix rfl rfl)⟩
    · cases impossible

set_option maxHeartbeats 1800000 in
theorem circle_inputs_in_cover_of_finite_compatible_diagram
    (ref : BaseMAG reference) (finite : Enumerated V)
    {actual : Diagram V} (selected : BaseMAG mag) (equiv : MarkovEquivalent reference mag)
    (compatible : CompatibleWith mag actual) (scope : Finset V) (rank : BucketRank reference)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x)) (count : Nat) :
    CircleInputsInCover reference actual scope rank count := by
  intro i _ p z insideP circle directed touch
  have same := circle_same_bucket circle
  let inside := (· ∈ Prefix reference scope rank (i + 1))
  let old := (· ∈ Prefix reference scope rank i)
  by_cases earlier : rank (bucketOf reference p) < i
  · have startEarlier : rank (bucketOf reference z) < i := (congrArg rank same) ▸ earlier
    obtain ⟨_,t,inT,newT,connected⟩ := touch
    have latest (x : V) (hx : inside x) (new : ¬ old x) : rank (bucketOf reference x) = i := by
      have pair := Finset.mem_filter.mp hx
      have notEarly : ¬ rank (bucketOf reference x) < i := fun e => new (Finset.mem_filter.mpr ⟨pair.1,e⟩)
      exact Nat.le_antisymm (Nat.le_of_lt_succ pair.2) (Nat.le_of_not_lt notEarly)
    have tNew := latest t inT newT
    have zNeT : z ≠ t := by
      intro e
      subst t
      exact (Nat.ne_of_lt startEarlier) tNew
    have balance := invariant_head_balance_of_orientation_support ref finite
      (exhausted_arrowhead_completeness_supplies_orientation_support ref finite
        (finite_MAG_exhausted_arrowhead_complete ref finite))
    obtain ⟨loyal,extended,witness,extension,spouses,arrows⟩ :=
      loyal_projection_keeps_arrows_and_spouses selected finite compatible
    have sameSpouses : WithinSpouse extended inside = WithinSpouse actual inside := by
      funext x y
      unfold WithinSpouse Spouses
      rw [spouses]
    obtain ⟨_,_,_,path⟩ := actual_district_has_Mag_invisible_collider_path witness.mag extension
      (sameSpouses.symm ▸ connected) zNeT
    have loyalEquiv := MarkovEquivalent.trans equiv witness.equivalent
    obtain ⟨endpoint,insideEnd,newEnd,_,truncated⟩ := end_at_first_new ref witness.mag loyalEquiv rank order i
      path startEarlier tNew inT (fun x hx => Nat.le_of_lt_succ (Finset.mem_filter.mp hx).2)
    have apart : bucketOf reference p ≠ bucketOf reference endpoint :=
      fun e => (Nat.ne_of_lt (newEnd ▸ earlier)) (congrArg rank e)
    have heads (x y : V) (pair : Spouses loyal x y) :
        InvariantHead reference x y ∧ InvariantHead reference y x := by
      have first m valid eq := witness.invariant x y pair m valid (MarkovEquivalent.trans (MarkovEquivalent.symm equiv) eq)
      exact ⟨fun m valid eq => .inr (first m valid eq),
        fun m valid eq => .inr ((first m valid eq).elim Or.inr Or.inl)⟩
    have arrow : loyal.directed p z := by
      have step : extended.directed p z := arrows directed
      have ne : p ≠ z := fun eq => extension.acyclic step (eq ▸ .refl p)
      exact (extension.projects.directed p z).mp
        ⟨⟨false,true,[],.single ne (.inl ⟨rfl,rfl,step⟩)⟩,.tail (.refl p) step⟩
    obtain ⟨_,walk⟩ := circle_source_pc_walk ref finite balance witness.mag loyalEquiv heads
      rank order same apart arrow truncated
    have different : p ≠ endpoint := fun e => apart (congrArg (bucketOf reference) e)
    obtain ⟨short,ready⟩ := shorten_walk walk different
    have plain : PcPath reference inside p false endpoint false short :=
      relax_path_marks ready id (fun _ => rfl)
    have fresh : ¬ old endpoint := fun h => (Nat.ne_of_lt (Finset.mem_filter.mp h).2) newEnd
    exact ⟨endpoint,insideEnd,fresh,insideP,insideEnd,.inr ⟨short,plain⟩⟩
  · have fresh : ¬ old p := fun h => earlier (Finset.mem_filter.mp h).2
    exact ⟨p,insideP,fresh,insideP,insideP,.inl rfl⟩

#print axioms circle_inputs_in_cover_of_finite_compatible_diagram

end CtfLean.PAGUnnestedCircleInputs
